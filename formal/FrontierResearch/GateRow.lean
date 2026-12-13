import FrontierResearch.GateChoice
import FrontierResearch.Heights

/-! A mask supplies one plus a selected value. Subtract the extra one
immediately after adding each copy. This keeps every height positive. -/
namespace FrontierResearch.GateRow
open Head WeakOpen TowerProducts Heights GateBits GateReference GateChoice
variable {z : W} {src u v flag : Shape} {n L a w : Nat} {r : Ref} {b : Bool}

def accumulate (src : Shape) (r : Ref) (u v : Shape) : Nat → Shape
  | 0 => u
  | k+1 => .fork (add src r (accumulate src r u v k) v) (one src)

theorem accumulate_ok (p : Gives z src (g n)) (e : At z r L)
    (q : Gives z u (g a)) (s : Gives z v (g (w+1))) (k)
    (lo : 1 ≤ a) (h : a + k*w + 15 ≤ L) :
    Gives z (accumulate src r u v k) (g (a + k*w)) := by
  induction k with
  | zero => simpa only [Nat.zero_mul, Nat.add_zero, accumulate] using q
  | succ k ih =>
    rw [Nat.succ_mul] at h ⊢
    have t' := add_ok p e (ih (by omega)) s (by omega) (by omega)
    have result := t'.use (one_ok p) (gtPast (by omega))
    rwa [show a + k*w + (w+1) - 1 = a + (k*w + w) by omega] at result

def unitMask (src flag) := Shape.fork (neg src flag) (constG src 2)

theorem unit_ok (p : Gives z src (g n)) (h : 240 ≤ n) (q : Gives z flag (bit b)) :
    Gives z (unitMask src flag) (g (b.toNat+1)) := by
  have c := constG_ok (i := 2) p (by omega) (by decide) (by decide)
  cases b <;> exact down (neg_ok p q) c (by decide)

def applyRow (src r u flag) (row : Row) :=
  let mult := accumulate src r u (mask src r flag) row.extra
  let offset := accumulate src r mult (unitMask src flag) row.add
  lower flag offset row.sub

theorem apply_ok (p : Gives z src (g n)) (h : 240 ≤ n) (e : At z r L) (le : 4*n ≤ L)
    (q : Gives z flag (bit b)) (s : Gives z u (g a)) (row : Row)
    (lo : (if b then row.sub else 0) < a)
    (hi : a + (if b then row.extra * (n/6) + row.add else 0) + 15 ≤ L) :
    Gives z (applyRow src r u flag row)
      (g (if b then a + row.extra * (n/6) + row.add - row.sub else a)) := by
  have k := mask_ok p h e le q
  rw [show (if b then n/6+1 else 1) = (if b then n/6 else 0) + 1 by cases b <;> rfl] at k
  have bound : a + row.extra * (if b then n/6 else 0) + row.add * b.toNat + 15 ≤ L := by
    cases b <;> simp at hi ⊢ <;> omega
  have m := accumulate_ok p e s k row.extra (by omega) (by omega)
  have d := accumulate_ok p e m (unit_ok p h q) row.add (by omega) bound
  have ans := lower_ok q d row.sub (by omega)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
    Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.sub_zero] at ans ⊢ <;> exact ans

end FrontierResearch.GateRow
