/-!
Period and alignment in the y-headed case of terminal-orbit §3.
Use the equality classes of rigid expressions, completing the partial
left step arbitrarily off its domain. All specified steps are defined
in the application. The hypotheses on high observations and on the
y-only prefix of the expression are from the ordinary proof.
-/
namespace SoleUniformTerminal

variable {X : Type} (L : X → X)

def walk (x : X) : Nat → X
  | 0 => x
  | n+1 => L (walk x n)

theorem extend (x : X) (m n : Nat) :
    walk L x (m+n) = walk L (walk L x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg L ih

def On (v x : X) := ∃ n : Nat, walk L v n = x

variable {L} {p q v : X} {s len t : Nat}

theorem period (shift : walk L p s = q)
    (a : walk L p len = v) (b : walk L q len = v) :
    walk L v s = v := by
  calc
    walk L v s = walk L p (len+s) := by rw [extend, a]
    _ = walk L p (s+len) := congrArg _ (Nat.add_comm ..)
    _ = v := by rw [extend, shift, b]

theorem onSegment (shift : walk L p s = q)
    (a : walk L p len = v) (h : t ≤ s) (k : t ≤ len) :
    On L v (walk L q (len-t)) := by
  refine ⟨s-t, ?_⟩
  calc
    walk L v (s-t) = walk L p (len+(s-t)) := by rw [extend, a]
    _ = walk L p (s+(len-t)) := by
      apply congrArg (walk L p)
      apply Nat.add_right_cancel (m := t)
      calc
        len+(s-t)+t = len+((s-t)+t) := Nat.add_assoc ..
        _ = len+s := congrArg (len+·) (Nat.sub_add_cancel h)
        _ = s+len := Nat.add_comm ..
        _ = s+((len-t)+t) := congrArg (s+·) (Nat.sub_add_cancel k).symm
        _ = s+(len-t)+t := (Nat.add_assoc ..).symm
    _ = walk L q (len-t) := by rw [extend, shift]

theorem earlier (shift : walk L p s = q) (h : s < t) (k : t ≤ len) :
    walk L q (len-t) = walk L p (len-(t-s)) := by
  calc
    walk L q (len-t) = walk L p (s+(len-t)) := by rw [extend, shift]
    _ = walk L p (len-(t-s)) := by
      apply congrArg (walk L p)
      apply Nat.add_right_cancel (m := t-s)
      calc
        s+(len-t)+(t-s) = (len-t)+s+(t-s) := congrArg (·+(t-s)) (Nat.add_comm ..)
        _ = (len-t)+(s+(t-s)) := Nat.add_assoc ..
        _ = (len-t)+((t-s)+s) := congrArg ((len-t)+·) (Nat.add_comm ..)
        _ = (len-t)+t := congrArg ((len-t)+·) (Nat.sub_add_cancel (Nat.le_of_lt h))
        _ = len := Nat.sub_add_cancel k
        _ = (len-(t-s))+(t-s) := (Nat.sub_add_cancel
          (Nat.le_trans (Nat.sub_le t s) k)).symm

theorem exclude (pos : 0 < s) (first : 0 < t) (inside : t ≤ len)
    (a : walk L p len = v) (b : walk L q len = v)
    (Q bound : Nat)
    (observe : walk L v s = v → On L v (walk L q (len-1)) → Q ≤ bound)
    (high : walk L v s = v → Q ≤ bound → ¬ On L v (walk L q (len-t)))
    (pure : walk L v s = v → Q ≤ bound →
      ∀ j : Nat, 0 < j → j < t → walk L q (len-t) ≠ walk L p (len-j)) :
    walk L p s ≠ q := by
  intro shift
  have cycle := period shift a b
  have small := observe cycle (onSegment shift a pos (Nat.le_trans first inside))
  cases Nat.lt_or_ge s t with
  | inl h =>
    exact pure cycle small (t-s) (Nat.sub_pos_of_lt h) (Nat.sub_lt first pos)
      (earlier shift h inside)
  | inr h => exact high cycle small (onSegment shift a h inside)

#print axioms extend
#print axioms period
#print axioms onSegment
#print axioms earlier
#print axioms exclude

end SoleUniformTerminal
