/-!
Periodic obstruction at a delayed zero attachment, third-zero §§2–3.
Take X to be rigid classes, completing left and right arbitrarily
outside the stated projections. Seen x n means that the chosen
high observation can be made using exactly n left choices.
-/
namespace SoleUniformThird

def steps {X : Type} (f : X → X) (x : X) : Nat → X
  | 0 => x
  | i+1 => f (steps f x i)

structure Model (X : Type) where
  L : X → X
  F : X → X
  Q : X → X
  f : X → X
  left (x) : L (Q x) = x
  right (x) : F (Q x) = Q (f x)

variable {X : Type} (S : Model X) {u v w : X} {a b m n : Nat}

theorem orbit (x : X) (j : Nat) :
    steps S.F (S.Q x) j = S.Q (steps S.f x j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg S.F ih).trans (S.right _)

theorem forced (first : S.F (S.Q u) = v) (back : S.L v = w)
    (returns : steps S.F v a = w) : w = S.Q (steps S.f w a) := by
  rw [S.right] at first
  rw [← first, S.left] at back
  rw [← first, orbit, back] at returns
  exact returns.symm

structure Observation {X : Type} (S : Model X) (bound : Nat) where
  Seen : X → Nat → Prop
  -- A right-only walk from Q stays at Q. The first left is required.
  first : ∀ {x k}, Seen (S.Q x) k →
    ∃ j h, k = h+1 ∧ Seen (steps S.f x j) h
  -- An observation from one low template has to enter its parameter.
  pull : ∀ {x k}, k ≤ bound → Seen (S.f x) k →
    ∃ h, h ≤ k ∧ Seen x h

variable {S} (O : Observation S b)

theorem embedded (j : Nat) (le : n ≤ b)
    (seen : O.Seen (steps S.f u j) n) : ∃ h, h ≤ n ∧ O.Seen u h := by
  induction j generalizing n with
  | zero => exact ⟨n, Nat.le_refl n, seen⟩
  | succ j ih =>
    obtain ⟨h, lower, rest⟩ := O.pull le seen
    obtain ⟨k, hk, witness⟩ := ih (Nat.le_trans lower le) rest
    exact ⟨k, Nat.le_trans hk lower, witness⟩

theorem shorter (eq : w = S.Q (steps S.f w a)) (le : n ≤ b)
    (seen : O.Seen w n) : ∃ h, h < n ∧ O.Seen w h := by
  rw [eq] at seen
  obtain ⟨j, m, hn, rest⟩ := O.first seen
  subst n
  obtain ⟨i, hi, inner⟩ := embedded O j (Nat.le_of_succ_le le) rest
  obtain ⟨k, hk, outer⟩ := embedded O a (Nat.le_trans hi (Nat.le_of_succ_le le)) inner
  exact ⟨k, Nat.lt_succ_of_le (Nat.le_trans hk hi), outer⟩

theorem noPeriod (le : n ≤ b) (seen : O.Seen w n) :
    w ≠ S.Q (steps S.f w a) := by
  intro eq
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨h, lt, witness⟩ := shorter O eq le seen
    exact ih h lt (Nat.le_trans (Nat.le_of_lt lt) le) witness

theorem separate (first : S.F (S.Q u) = v) (back : S.L v = w)
    (le : n ≤ b) (seen : O.Seen w n) : steps S.F v a ≠ w :=
  fun ret => noPeriod O le seen (forced S first back ret)

#print axioms orbit
#print axioms forced
#print axioms embedded
#print axioms shorter
#print axioms noPeriod
#print axioms separate

end SoleUniformThird
