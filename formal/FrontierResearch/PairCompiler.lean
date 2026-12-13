import FrontierResearch.PairArithmetic

/-! Compile a table as a unary shape. Its result then enters a second
mask with a bit supplied as an independent argument. -/
namespace FrontierResearch.PairCompiler
open Lambda Head WeakOpen Heights PairGates PairArithmetic
open GateBits (Gives one bit lower)
open GateCompiler (mass limit ample soFar reserve soFar_bounds)
variable {G z : W} {src u v flag : Shape} {n L a w : Nat} {r : Ref} {b : Bool} {t : Table}

def accumulate (src : Shape) (r : Ref) (u v : Shape) : Nat → Shape
  | 0 => u
  | k+1 => .fork (add src r (accumulate src r u v k) v) (one src)

theorem accumulate_ok (laws : Laws G) (p : Gives z src (g G n)) (e : At G z r L)
    (q : Gives z u (g G a)) (s : Gives z v (g G (w+1))) (k)
    (lo : 1 ≤ a) (h : a + k*w + 15 ≤ L) :
    Gives z (accumulate src r u v k) (g G (a + k*w)) := by
  induction k with
  | zero => simpa only [Nat.zero_mul, Nat.add_zero, accumulate] using q
  | succ k ih =>
    rw [Nat.succ_mul] at h ⊢
    have t' := add_ok laws p e (ih (by omega)) s (by omega) (by omega)
    have result := t'.use (one_ok laws p) (gtPast (by omega))
    rwa [show a + k*w + (w+1) - 1 = a + (k*w + w) by omega] at result

def unitMask (src flag) := Shape.fork (neg src flag) (constG src 2)

theorem unit_ok (laws : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n) (q : Gives z flag (bit b)) :
    Gives z (unitMask src flag) (g G (b.toNat+1)) := by
  have c := constG_ok laws (i := 2) p (by omega) (by decide) (by decide)
  cases b <;> exact down (neg_ok laws p q) c (by decide)

def applyRow (src r u flag) (row : Row) :=
  let mult := accumulate src r u (mask src r flag) row.extra
  let offset := accumulate src r mult (unitMask src flag) row.add
  lower flag offset row.sub

theorem apply_ok (laws : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n) (e : At G z r L) (le : 4*n ≤ L)
    (q : Gives z flag (bit b)) (s : Gives z u (g G a)) (row : Row)
    (lo : (if b then row.sub else 0) < a)
    (hi : a + (if b then row.extra * (n/6) + row.add else 0) + 15 ≤ L) :
    Gives z (applyRow src r u flag row)
      (g G (if b then a + row.extra * (n/6) + row.add - row.sub else a)) := by
  have k := mask_ok laws p h e le q
  rw [show (if b then n/6+1 else 1) = (if b then n/6 else 0) + 1 by cases b <;> rfl] at k
  have bound : a + row.extra * (if b then n/6 else 0) + row.add * b.toNat + 15 ≤ L := by
    cases b <;> simp at hi ⊢ <;> omega
  have m := accumulate_ok laws p e s k row.extra (by omega) (by omega)
  have d := accumulate_ok laws p e m (unit_ok laws p h q) row.add (by omega) bound
  have ans := lower_ok q d row.sub (by omega)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
    Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.sub_zero] at ans ⊢ <;> exact ans

def scan (t : Table) (src : Shape) (r : Ref) : Nat → Shape
  | 0 => quotient src
  | j+1 => applyRow src r (scan t src r j) (matchesAt src t.digits j) (t.row j)

def compile (t : Table) : Shape :=
  scan t .x (large .x (mass t + 4)) (6^t.digits)

theorem scan_ok (laws : Laws G) (p : Gives z src (g G n)) (h : limit t ≤ n)
    (e : At G z r L) (le : (mass t+4)*n ≤ L) (j : Nat) (hj : j ≤ 6^t.digits) :
    Gives z (scan t src r j) (g G (soFar t n j)) := by
  induction j with
  | zero =>
    rw [soFar, if_neg (Nat.not_lt_zero _)]
    exact quotient_ok laws p (ample h)
  | succ j ih =>
    have hj' : j < 6^t.digits := hj
    have test := matchesAt_ok laws p t.digits j (Nat.le_trans (Nat.le_max_left _ _) h)
    rw [Nat.mod_eq_of_lt hj'] at test
    have next := apply_ok laws p (ample h) e (by rw [Nat.add_mul] at le; omega)
      test (ih (by omega)) (t.row j)
    have bounds := soFar_bounds h le j
    by_cases eq : n % 6^t.digits = j
    · have prev : soFar t n j = n/6 := by rw [soFar, eq, if_neg (Nat.lt_irrefl _)]
      have final : soFar t n (j+1) = n/6 + (t.row j).extra * (n/6)
          + (t.row j).add - (t.row j).sub := by
        rw [soFar, if_pos (by omega), Table.step, eq, Row.eval, Nat.succ_mul,
          Nat.add_comm _ (n/6)]
      have room := reserve h le j hj'
      simp only [decide_eq_true eq, ↓reduceIte, prev] at next
      rw [final]
      exact next room.1 (by omega)
    · have keep : soFar t n (j+1) = soFar t n j := by
        unfold soFar; split <;> split <;> first | rfl | omega
      simp only [decide_eq_false eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at next
      rw [keep]
      exact next bounds.1 bounds.2

theorem compile_ok (w : Laws G) (t : Table) (n : Nat) (h : limit t ≤ n) :
    Gives (g G n) (compile t) (g G (t.step n)) := by
  have p : Gives (g G n) .x (g G n) := .refl _
  obtain ⟨L,le,e⟩ := large_ok w p (ample h) (mass t+4)
  have a := scan_ok w p h e le _ (Nat.le_refl _)
  rw [soFar,if_pos (Nat.mod_lt _ (Nat.pow_pos (by decide)))] at a
  exact a

def scale (t : Table) : Shape :=
  let r := large .x (12*(mass t+10))
  let u := accumulate .x r (compile t) (constG .x 2) 184
  accumulate .x r u (inc r u) 5

theorem scale_ok (laws : Laws G) (h : limit t ≤ n) :
    Gives (g G n) (scale t) (g G (6*(t.step n+184))) := by
  have hn := ample h
  have p : Gives (g G n) .x (g G n) := .refl _
  obtain ⟨L,le,e⟩ := large_ok laws p hn (12*(mass t+10))
  have bounds := soFar_bounds h (Nat.le_refl ((mass t+4)*n)) (6^t.digits)
  rw [soFar,if_pos (Nat.mod_lt _ (Nat.pow_pos (by decide)))] at bounds
  rw [Nat.mul_assoc,Nat.add_mul] at le
  rw [Nat.add_mul] at bounds
  have two := constG_ok laws p (i:=2) (by omega) (by decide) (by decide)
  have a := accumulate_ok laws p e (compile_ok laws t n h) (w:=1) two 184
    bounds.1 (by omega)
  rw [Nat.mul_one] at a
  have b := accumulate_ok laws p e a (inc_ok laws e a (by omega)) 5 (by omega) (by omega)
  rwa [show t.step n+184+5*(t.step n+184)=6*(t.step n+184) by omega] at b

def liftShape (s : Shape) : Body := s.fill Body.fork .x

theorem lift_ok (p : Gives z u a') (y : W) : Path (body z y (liftShape u)) a' := by
  suffices e : body z y (liftShape u) = u.fill W.ap z by rw [e]; exact p
  clear p
  induction u with
  | x => rfl
  | fork l r il ir =>
    change (body z y (liftShape l)).ap (body z y (liftShape r)) = _
    rw [il,ir]; rfl

/-- x is the input. The only independent leaf y supplies the bit. -/
def choose (a : Shape) : Body :=
  let r := large a 4
  let v := inc r (rounded a)
  select Body.fork .y (liftShape (constT a 2)) (liftShape (constG a 1))
    (liftShape v) (liftShape (copy r v))

theorem choose_ok (laws : Laws G) {j : Nat} (p : Gives z src (g G (6*j)))
    (hn : 240 ≤ 6*j) (b : Bool) :
    Path (body z (bit b) (choose src)) (g G (if b then j+1 else 1)) := by
  obtain ⟨L,le,e⟩ := large_ok laws p hn 4
  have a := rounded_ok laws p hn
  rw [show 6*j/6 = j by omega] at a
  have v := inc_ok laws e a (by omega)
  have s := copy_ok laws e v (by omega) (by omega)
  rw [show 6*j+1-7 = 6*j-6 by omega] at s
  have two := constT_ok laws p (i:=2) (by decide) (by decide)
  have unit := constG_ok laws p (i:=1) (by omega) (by decide) (by decide)
  exact select_ok laws (.refl (bit b)) (lift_ok two (bit b)) (lift_ok unit (bit b))
    (lift_ok v (bit b)) (lift_ok s (bit b)) (by omega)

def circuit (t : Table) : Body := choose (scale t)

theorem circuit_ok (laws : Laws G) (h : limit t ≤ n) (b : Bool) :
    Path (body (g G n) (bit b) (circuit t))
      (g G (if b then t.step n+185 else 1)) :=
  choose_ok laws (scale_ok laws h) (by omega) b

end FrontierResearch.PairCompiler
