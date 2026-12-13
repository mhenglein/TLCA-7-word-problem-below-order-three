import FrontierResearch.PairGates
import FrontierResearch.Dual
import FrontierResearch.GateCompiler

/-! Adapt the arithmetic to a single positive residue and a shift of
seven. The sole assumption on the stack base is PairGates.Laws. -/
namespace FrontierResearch.PairArithmetic
open Head WeakOpen PairGates
open GateBits (Gives drop dropT top one bit lower)
open TowerProducts (t tt mul)
variable {G z : W} {src u v : Shape} {n i L a b : Nat}

theorem shiftT (w : Laws G) {i j : Nat} (h : i+1 ≤ j) :
    Path (.ap (g G i) (t j)) (t (j-i+7)) :=
  (TowerProducts.cancel _ _ (by omega : i ≤ j)).trans (w.gT_high (by omega))

def digit (src : Shape) (r : Nat) :=
  let i := (r+5)%6+1
  let test := Shape.fork (.fork (constG src i) src) (.fork (constG src (i+6)) src)
  drop (.fork (.fork test (top src)) (constT src 20)) (one src) 3

theorem digit_ok (w : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n)
    (r : Nat) (hr : r < 6) :
    Gives z (digit src r) (bit (decide (n%6 = r))) := by
  let i := (r+5)%6+1
  have hi : 1 ≤ i ∧ i ≤ 6 := by unfold i; omega
  have probe (j : Nat) (lo : 1 ≤ j) (hj : j ≤ 12) :=
    (constG_ok w p (by omega) lo (by omega)).use p (gg (by omega))
  have d := w.f_pair (by omega : 1 ≤ n-(i+6))
  rw [show n-(i+6)+6=n-i by omega] at d
  have flag := (probe i hi.1 (by omega)).use (probe (i+6) (by omega) (by omega)) d
  have ref := constT_ok w p (i:=20) (by decide) (by decide)
  have one' := one_ok w p
  by_cases yes : n%6=r
  · rw [if_pos (by unfold i; omega : (n-(i+6))%6=0)] at flag
    rw [decide_eq_true yes]
    have a := flag.use (top_ok w p) (shiftT w (by decide : 8+1 ≤ 26))
    exact dropT (a.use ref (tt 25 20)) one' 3 (by decide)
  · rw [if_neg (by unfold i; omega : ¬(n-(i+6))%6=0)] at flag
    rw [decide_eq_false yes]
    have a := (flag.use (top_ok w p) (tt 7 26)).use ref (tt 20 20)
    have d := a.use one' (tt 1 1)
    exact (d.use one' (tt 1 1)).use one' (tt 1 1)

def trim (src : Shape) : Nat → Shape
  | 0 => src
  | k+1 => lower (digit src (k+1)) (trim src k) (k+1)

theorem trim_ok (w : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n) (k : Nat) (hk : k < 6) :
    Gives z (trim src k) (g G (n - (if n%6 ≤ k then n%6 else 0))) := by
  induction k with
  | zero => rw [show (if n%6 ≤ 0 then n%6 else 0) = 0 by split <;> omega]; exact p
  | succ k ih =>
    have q := digit_ok w p h (k+1) hk
    have a := lower_ok q (ih (by omega)) (k+1) (by split <;> split <;> omega)
    simp only [decide_eq_true_eq] at a
    rw [show n - (if n%6 ≤ k then n%6 else 0) - (if n%6 = k+1 then k+1 else 0) =
      n - (if n%6 ≤ k+1 then n%6 else 0) by split <;> split <;> split <;> omega] at a
    exact a

def rounded (src) := trim src 5

theorem rounded_ok (w : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n) :
    Gives z (rounded src) (g G (6*(n/6))) := by
  have a := trim_ok w p h 5 (by decide)
  rwa [if_pos (by omega : n%6 ≤ 5), show n-n%6 = 6*(n/6) by omega] at a

structure Ref where
  high : Shape
  low : Shape

structure At (G z : W) (r : Ref) (L : Nat) : Prop where
  high : Gives z r.high (g G L)
  low : Gives z r.low (t (L-7))

def grow (src : Shape) : Ref :=
  ⟨.fork (constG src 6) (rounded src),
   drop (.fork (constG src 4) (rounded src)) (one src) 30⟩

def height (n : Nat) := 7*(n/6)-6

theorem grow_ok (w : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n) :
    At G z (grow src) (height n) := by
  have q := rounded_ok w p h
  have c (i) (lo : 1 ≤ i) (hi : i ≤ 15) := constG_ok w p (by omega) lo hi
  have high := (c 6 (by decide) (by decide)).use q (gg (by omega))
  have low := (c 4 (by decide) (by decide)).use q (gg (by omega))
  rw [show 6*(n/6)-6 = 6*(n/6-1) by omega] at high
  rw [show 6*(n/6)-4 = 6*(n/6-1)+2 by omega] at low
  have a := high.next (w.f_mul_six (by omega))
  have b := dropT (low.next (w.f_mul_six_two _)) (one_ok w p) 30 (by omega)
  rw [show 7*(n/6-1)+1 = height n by unfold height; omega] at a
  rw [show 7*(n/6-1)+24-30 = height n-7 by unfold height; omega] at b
  exact ⟨a,b⟩

def repeatGrow (src : Shape) : Nat → Ref
  | 0 => grow src
  | k+1 => grow (repeatGrow src k).high

theorem repeat_ok (w : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n) (k : Nat) :
    ∃ L, n ≤ L ∧ k*n ≤ 12*L ∧ At G z (repeatGrow src k) L := by
  induction k with
  | zero =>
    refine ⟨height n, ?_, ?_, grow_ok w p h⟩
    · unfold height; omega
    · simp
  | succ k ih =>
    obtain ⟨L, hL, le, q⟩ := ih
    refine ⟨height L, ?_, ?_, grow_ok w q.high (by omega)⟩
    · unfold height; omega
    · rw [Nat.succ_mul]; unfold height; omega

def large (src c) := repeatGrow src (12*c)

theorem large_ok (w : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n) (c : Nat) :
    ∃ L, c*n ≤ L ∧ At G z (large src c) L := by
  obtain ⟨L, _, le, q⟩ := repeat_ok w p h (12*c)
  rw [Nat.mul_assoc] at le
  exact ⟨L, by omega, q⟩

variable {r : Ref}

def complement (r : Ref) (u) := Shape.fork u r.low
def inc (r : Ref) (u) := Shape.fork (complement r u) r.high
def copy (r : Ref) (u) := Shape.fork r.low (complement r u)
def add (src : Shape) (r : Ref) (u v) :=
  let d := drop (.fork v (complement r u)) (one src) 7
  Shape.fork (.fork d r.high) (one src)

theorem complement_ok (w : Laws G) (e : At G z r L) (q : Gives z u (g G a)) (h : a+14 ≤ L) :
    Gives z (complement r u) (t (L-a)) := by
  have s := q.use e.low (shiftT w (by omega))
  rwa [show L-7-a+7 = L-a by omega] at s

theorem inc_ok (w : Laws G) (e : At G z r L) (q : Gives z u (g G a)) (h : a+14 ≤ L) :
    Gives z (inc r u) (g G (a+1)) := by
  have s := (complement_ok w e q h).use e.high (tg (by omega))
  rwa [show L-(L-a)+1 = a+1 by omega] at s

theorem copy_ok (w : Laws G) (e : At G z r L) (q : Gives z u (g G a)) (lo : 8 ≤ a) (h : a+14 ≤ L) :
    Gives z (copy r u) (t (a-7)) := by
  have s := e.low.use (complement_ok w e q h) (tt _ _)
  rwa [show mul (L-7) (L-a) = a-7 by unfold mul; split <;> omega] at s

theorem add_ok (w : Laws G) (p : Gives z src (g G n)) (e : At G z r L)
    (q : Gives z u (g G a)) (f : Gives z v (g G b)) (lo : 1 ≤ a+b) (h : a+b+14 ≤ L) :
    Gives z (add src r u v) (g G (a+b)) := by
  have c := f.use (complement_ok w e q (by omega)) (shiftT w (by omega))
  have d := dropT c (one_ok w p) 7 (by omega)
  have s := d.use e.high (tg (by omega))
  have ans := s.use (one_ok w p) (gtPast (by omega))
  rwa [show L-(L-a-b+7-7)+1-1 = a+b by omega] at ans

def quotient (src : Shape) :=
  let d := copy (large src 4) (rounded src)
  drop (.fork d (grow src).high) (one src) 2

theorem quotient_ok (w : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n) :
    Gives z (quotient src) (g G (n/6)) := by
  obtain ⟨L, le, e⟩ := large_ok w p h 4
  have c := copy_ok w e (rounded_ok w p h) (by omega) (by omega)
  have q := c.use (grow_ok w p h).high (tg (by unfold height; omega))
  have a := dropG q (one_ok w p) 2 (by unfold height; omega)
  rwa [show height n - (6*(n/6)-7)+1-2 = n/6 by unfold height; omega] at a

def both (src u v) := Shape.fork (neg src u) v

theorem both_ok (w : Laws G) {b c : Bool} (p : Gives z src (g G n)) (q : Gives z u (bit b))
    (r : Gives z v (bit c)) : Gives z (both src u v) (bit (b && c)) := by
  have a := neg_ok w p q
  cases b <;> cases c <;> exact a.use r (tt _ _)

def matchesAt (src : Shape) : Nat → Nat → Shape
  | 0, _ => constT src 2
  | k+1, j => both src (digit src (j%6)) (matchesAt (quotient src) k (j/6))

theorem matchesAt_ok (w : Laws G) (p : Gives z src (g G n)) (k j) (h : 240 * 6^k ≤ n) :
    Gives z (matchesAt src k j) (bit (decide (n % 6^k = j % 6^k))) := by
  induction k generalizing src n j with
  | zero =>
    simp only [Nat.pow_zero, Nat.mod_one, decide_true]
    exact constT_ok w (i := 2) p (by decide) (by decide)
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    have pos : 0 < 6^k := Nat.pow_pos (by decide)
    have hn : 240 ≤ n := by omega
    have a := digit_ok w p hn (j%6) (by omega)
    have b := ih (quotient_ok w p hn) (j/6) (by omega)
    have eq : decide (n % 6^(k+1) = j % 6^(k+1)) =
        (decide (n%6 = j%6) && decide (n/6 % 6^k = j/6 % 6^k)) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, GateChoice.splitDigit]
    rw [eq]
    exact both_ok w p a b



/-- The mask is built twice, on unary shapes in each table row and on a
binary body for the outer choice. The word-level calculation is shared. -/
def select {α : Type} (ap : α → α → α) (flag two unit high low : α) :=
  let op := ap (ap flag two) unit
  let y := ap low (ap op high)
  ap flag (ap flag (ap flag (ap flag (ap flag (ap flag (ap flag y))))))

theorem select_ok (w : Laws G) {flag two unit high low : W} {j : Nat} {b : Bool}
    (q : Path flag (bit b)) (c : Path two (t 2)) (f : Path unit (g G 1))
    (p : Path high (g G (6*j+1))) (s : Path low (t (6*j-6))) (h : 40 ≤ j) :
    Path (select W.ap flag two unit high low) (g G (if b then j+1 else 1)) := by
  have k := Dual.pair q c
  cases b with
  | false =>
    have a := Dual.pair (k.trans (tt 1 2)) f
    have op := a.trans ((TowerProducts.past TowerProducts.T G
      (by decide : 1 < 2)).trans w.gT_zero)
    have v := (Dual.pair op p).trans (tg (by omega))
    rw [show 6*j+1-8+1=6*j-6 by omega] at v
    have ans := (Dual.pair s v).trans (tg (Nat.le_refl _))
    rw [Nat.sub_self] at ans
    have step {x : W} (e : Path x (g G 1)) : Path (.ap flag x) (g G 1) :=
      (Dual.pair q e).trans (tg (by decide : 1 ≤ 1))
    exact step (step (step (step (step (step (step ans))))))
  | true =>
    have op := (Dual.pair (k.trans (tt 2 2)) f).trans (tg (by decide : 1 ≤ 1))
    have v := (Dual.pair op p).trans (gg (by omega))
    change Path _ (F G (6*j+1-1)) at v
    rw [Nat.add_sub_cancel] at v
    have ans := (Dual.pair s (v.trans (w.f_mul_six (by omega)))).trans (tg (by omega))
    rw [show 7*j+1-(6*j-6)+1=j+8 by omega] at ans
    have step {x : W} {i : Nat} (e : Path x (g G (i+1))) (hi : 1 ≤ i) :
        Path (.ap flag x) (g G i) := by
      have r := (Dual.pair q e).trans (tg (by omega : 2 ≤ i+1))
      change Path _ (g G (i+1-2+1)) at r
      rwa [show i+1-2+1=i by omega] at r
    have s₁ := step (i:=j+7) ans (by omega)
    have s₂ := step (i:=j+6) s₁ (by omega)
    have s₃ := step (i:=j+5) s₂ (by omega)
    have s₄ := step (i:=j+4) s₃ (by omega)
    have s₅ := step (i:=j+3) s₄ (by omega)
    have s₆ := step (i:=j+2) s₅ (by omega)
    exact step (i:=j+1) s₆ (by omega)

def mask (src : Shape) (r : Ref) (flag : Shape) :=
  let high := inc r (rounded src)
  select Shape.fork flag (constT src 2) (constG src 1) high (copy r high)

theorem mask_ok (w : Laws G) (p : Gives z src (g G n)) (h : 240 ≤ n)
    (e : At G z r L) (le : 4*n ≤ L) {b : Bool} (q : Gives z u (bit b)) :
    Gives z (mask src r u) (g G (if b then n/6+1 else 1)) := by
  have v := inc_ok w e (rounded_ok w p h) (by omega)
  have s := copy_ok w e v (by omega) (by omega)
  rw [show 6*(n/6)+1-7=6*(n/6)-6 by omega] at s
  exact select_ok w q (constT_ok w p (by decide) (by decide))
    (constG_ok w p (by omega) (by decide) (by decide)) v s (by omega)

end FrontierResearch.PairArithmetic
