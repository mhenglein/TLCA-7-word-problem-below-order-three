import FrontierResearch.Balance
import FrontierResearch.Origins

/-! The obstruction already holds when summarizing only the left operand.
The right index is available in full and the final predicate is arbitrary. -/
namespace FrontierResearch.FiniteBalance
open Lambda Mix Origins Balance

theorem collide (c : Nat → Fin n) : ∃ i j, i < j ∧ c i = c j := by
  apply Classical.byContradiction
  intro hn
  have diff {a b : Nat} (ne : a ≠ b) : (c a).val ≠ (c b).val := by
    intro e
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · exact hn ⟨_, _, h, Fin.ext e⟩
    · exact hn ⟨_, _, h, Fin.ext e.symm⟩
  have nd : ((List.range (n+1)).map (fun i => (c i).val)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun h => diff h) List.nodup_range
  have sub : ((List.range (n+1)).map (fun i => (c i).val)) ⊆ List.range n := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (c i).isLt
  have h := nd.length_le_of_subset sub
  simp at h
  omega

theorem no_finite_target (c : Nat → Fin n) (accept : Fin n → Nat → Prop) :
    ¬ ∀ i j, Equal (input i j) (app P P) ↔ accept (c i) j := by
  intro h
  obtain ⟨i, j, lt, e⟩ := collide c
  have a := h i j
  rw [e, ← h j j, target_iff, target_iff] at a
  omega

theorem no_finite_normalizes (c : Nat → Fin n) (accept : Fin n → Nat → Prop) :
    ¬ ∀ i j, Normalizes (input i j) ↔ accept (c i) j := by
  intro h
  obtain ⟨i, j, lt, e⟩ := collide c
  have a := h i j
  rw [e, ← h j j, normalizes_iff, normalizes_iff] at a
  simp only [residual, if_pos (Nat.le_of_lt lt), if_pos (Nat.le_refl j)] at a
  omega

/-- Existence of a normal form under the original saturated weak rules. -/
def WeakNF (s : Mix) := ∃ t, Path s t ∧ ∀ u, ¬ Weak t u

private theorem stack_weak (s : Stack P u) : WeakNF u :=
  ⟨_, .refl _, fun _ => s.normal (.two _)⟩

private theorem stack_tower (s : Stack P u) (i : Nat) : Stack P (tower u i) := by
  induction i with
  | zero => exact s
  | succ _ ih => exact .push _ ih

private theorem turn (a : Stack P u) (b : Stack P v) :
    WeakNF (app (app T u) v) ↔ WeakNF (app v u) := by
  constructor
  · rintro ⟨t, path, norm⟩
    cases path with
    | refl => exact (norm _ (.two _ _ _)).elim
    | step s p =>
      cases s with
      | two => exact ⟨_, p, norm⟩
      | left s => exact ((a.push _).normal (.two _) s).elim
      | right s => exact (b.normal (.two _) s).elim
  · rintro ⟨t, path, norm⟩
    exact ⟨_, .step (.two _ _ _) path, norm⟩

/-- Every product used in the equality comparison has a weak normal form. -/
theorem input_weak (i j : Nat) : WeakNF (input i j) := by
  induction i generalizing j with
  | zero => exact stack_weak (.push _ (stack_tower .base j))
  | succ i ih =>
    apply (turn (stack_tower .base i) (stack_tower .base j)).mpr
    cases j with
    | zero => exact stack_weak (.push _ (stack_tower .base i))
    | succ j => exact (turn (stack_tower .base j) (stack_tower .base i)).mpr (ih j)

private inductive OnlyP : Mix → Prop where
  | atom : OnlyP P
  | fork : OnlyP a → OnlyP b → OnlyP (app a b)

private theorem children (h : OnlyP (app a b)) : OnlyP a ∧ OnlyP b := by
  cases h with
  | fork ha hb => exact ⟨ha, hb⟩

private theorem keep (h : OnlyP s) (m : Weak s t) :
    OnlyP t ∧ ∃ u v, t = app u v := by
  induction m with
  | one =>
    have x := (children h).1
    cases x
  | two =>
    obtain ⟨l, r⟩ := children h
    obtain ⟨f, x⟩ := children l
    cases f
    exact ⟨.fork (.fork x (.fork r r)) x, _, _, rfl⟩
  | left _ ih =>
    obtain ⟨l, r⟩ := children h
    exact ⟨.fork (ih l).1 r, _, _, rfl⟩
  | right _ ih =>
    obtain ⟨l, r⟩ := children h
    exact ⟨.fork l (ih r).1, _, _, rfl⟩

private def Nested (s : Mix) := OnlyP s ∧ ∃ a b c, s = app (app a b) c

private theorem keep_nested (h : Nested s) (m : Weak s t) : Nested t := by
  refine ⟨(keep h.1 m).1, ?_⟩
  obtain ⟨hs, a, b, c, rfl⟩ := h
  cases m with
  | two =>
    have ha := (children (children hs).1).1
    cases ha
    exact ⟨_, _, _, rfl⟩
  | left m =>
    obtain ⟨_, l, r, rfl⟩ := keep (children hs).1 m
    exact ⟨_, _, _, rfl⟩
  | right => exact ⟨_, _, _, rfl⟩

private theorem no_stack (h : Nested s) : ¬ WeakNF s := by
  rintro ⟨t, path, normal⟩
  have ht : Nested t := by
    clear normal
    induction path with
    | refl => exact h
    | step m _ ih => exact ih (keep_nested h m)
  obtain ⟨a, atom, stack⟩ := classify normal
  obtain ⟨_, x, y, z, rfl⟩ := ht
  cases stack with
  | base => cases atom

def tailP := app P (app P P)
def weakInput (i j : Nat) := app (tower tailP i) (tower P j)

private theorem tail_stack : Stack P tailP := .push _ (.push _ .base)

private theorem cancel_weak (i j : Nat) :
    WeakNF (weakInput (i+1) (j+1)) ↔ WeakNF (weakInput i j) :=
  (turn (stack_tower tail_stack i) (stack_tower .base (j+1))).trans
    (turn (stack_tower .base j) (stack_tower tail_stack i))

theorem weak_diagonal (i : Nat) : ¬ WeakNF (weakInput i i) := by
  induction i with
  | zero => exact no_stack ⟨.fork (.fork .atom (.fork .atom .atom)) .atom, _, _, _, rfl⟩
  | succ i ih => rwa [cancel_weak]

theorem weak_above (h : j < i) : WeakNF (weakInput i j) := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      exact (turn (stack_tower tail_stack i) .base).mpr
        (stack_weak (.push _ (stack_tower tail_stack i)))
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i => exact (cancel_weak i j).mpr (ih (by omega))

theorem no_finite_weak (c : Nat → Fin n) (accept : Fin n → Nat → Prop) :
    ¬ ∀ i j, WeakNF (weakInput i j) ↔ accept (c i) j := by
  intro h
  obtain ⟨i, j, lt, e⟩ := collide c
  have yes := (h j i).mp (weak_above lt)
  rw [← e] at yes
  exact weak_diagonal i ((h i i).mpr yes)

end FrontierResearch.FiniteBalance
