import FrontierResearch.GateReference

/-! Division, residue tests with arbitrarily many digits, and a conditional
copy of the quotient. No branch inspects a run-time result in Lean. -/
namespace FrontierResearch.GateChoice
open Head WeakOpen TowerProducts GateBits GateDigit GateReference
variable {z : W} {src u : Shape} {n L : Nat} {r : Ref}

def quotient (src : Shape) :=
  let d := copy (large src 4) (rounded src)
  Shape.fork (.fork d (grow src).high) (one src)

theorem quotient_ok (p : Gives z src (g n)) (h : 240 ≤ n) :
    Gives z (quotient src) (g (n/6)) := by
  obtain ⟨L, le, e⟩ := large_ok p h 4
  have c := copy_ok e (rounded_ok p h) (by omega) (by omega)
  have q := c.use (grow_ok p h).high (tg (by unfold height; omega))
  have a := q.use (one_ok p) (gtPast (by unfold height; omega))
  rwa [show height n - (6*(n/6)-6)+1-1 = n/6 by unfold height; omega] at a

def matchesAt (src : Shape) : Nat → Nat → Shape
  | 0, _ => constT src 2
  | k+1, j => both src (digit src (j%6)) (matchesAt (quotient src) k (j/6))

theorem splitDigit (n j k : Nat) :
    n % 6^(k+1) = j % 6^(k+1) ↔ n%6 = j%6 ∧ n/6 % 6^k = j/6 % 6^k := by
  rw [Nat.pow_succ']
  constructor
  · intro h
    exact ⟨by rw [← Nat.mod_mul_right_mod n 6 (6^k), h, Nat.mod_mul_right_mod],
      by rw [← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self]⟩
  · rintro ⟨a,b⟩
    rw [Nat.mod_mul, Nat.mod_mul (x := j), a, b]

theorem matchesAt_ok (p : Gives z src (g n)) (k j) (h : 240 * 6^k ≤ n) :
    Gives z (matchesAt src k j) (bit (decide (n % 6^k = j % 6^k))) := by
  induction k generalizing src n j with
  | zero =>
    simp only [Nat.pow_zero, Nat.mod_one, decide_true]
    exact constT_ok (i := 2) p (by decide) (by decide)
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    have pos : 0 < 6^k := Nat.pow_pos (by decide)
    have hn : 240 ≤ n := by omega
    have a := digit_ok p hn (j%6) (by omega)
    have b := ih (quotient_ok p hn) (j/6) (by omega)
    have eq : decide (n % 6^(k+1) = j % 6^(k+1)) =
        (decide (n%6 = j%6) && decide (n/6 % 6^k = j/6 % 6^k)) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, splitDigit]
    rw [eq]
    exact both_ok p a b

def choose (src u) := Shape.fork (neg src u) (constG src 1)

theorem choose_ok (p : Gives z src (g n)) (h : 240 ≤ n) (q : Gives z u (bit b)) :
    Gives z (choose src u) (if b then g 1 else t 9) := by
  have a := neg_ok p q
  have c := constG_ok (i := 1) p (by omega) (by decide) (by decide)
  cases b
  · exact a.use c (tgPast (by decide : 1 < 2))
  · exact a.use c (tg (by decide : 1 ≤ 1))

def mask (src r u) :=
  let c := Shape.fork (copy r (rounded src)) (one src)
  let v := Shape.fork (choose src u) (inc r (rounded src))
  lower u (.fork c v) 8

theorem mask_ok (p : Gives z src (g n)) (h : 240 ≤ n) (e : At z r L)
    (le : 4*n ≤ L) (q : Gives z u (bit b)) :
    Gives z (mask src r u) (g (if b then n/6+1 else 1)) := by
  have base := rounded_ok p h
  have a := (copy_ok e base (by omega) (by omega)).use (one_ok p) (tt _ _)
  rw [show mul (6*(n/6)-6) 1 = 6*(n/6)-7 by unfold mul; split <;> omega] at a
  have c := choose_ok p h q
  have v := inc_ok e base (by omega)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at c ⊢
    have s := c.use v (tg (by omega))
    rw [show 6*(n/6)+1-9+1 = 6*(n/6)-7 by omega] at s
    have w := a.use s (tg (Nat.le_refl _))
    rw [Nat.sub_self] at w
    exact lower_ok q w 8 (by decide)
  · simp only [↓reduceIte] at c ⊢
    have s := c.use v (gg (by omega))
    rw [Nat.add_sub_cancel] at s
    have w := a.use (s.next (mulSix _ (by omega))) (tg (by omega))
    have ans := lower_ok q w 8 (by simp; omega)
    simp only [↓reduceIte] at ans
    rwa [show 7*(n/6)+1-(6*(n/6)-7)+1-8 = n/6+1 by omega] at ans

end FrontierResearch.GateChoice
