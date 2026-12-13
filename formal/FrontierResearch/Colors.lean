import FrontierResearch.Traces

/-! One closed pair defeats every Traces.Blocks relation whose restriction
to variable pairs uses only a fixed finite state for the left index. -/
namespace FrontierResearch.Colors
open Lambda Head Traces

def twice : Body := .fork .x (.fork .x .y)
def left := Mix.app (.binary twice) K
def right := Mix.app K K

private def applyThree (w : W) := W.ap (.ap (.ap w (.var 2)) (.var 1)) (.var 0)

/-- The first word returns the first argument, the second returns the second. -/
theorem unequal : ¬ Equal left right := by
  intro h
  have l : J (applyThree (closed left)) (.var 2) :=
    .first (.left (.left (.two twice _ _)))
      (.first (.left (.two .x _ _)) (.first (.two .x _ _) (.var 2)))
  have r : J (applyThree (closed right)) (.var 1) :=
    .first (.left (.left (.two .x _ _))) (.first (.two .x _ _) (.var 1))
  have e : J (applyThree (closed left)) (applyThree (closed right)) :=
    .split (.split (.split ((mixed_iff _ _).mp h) (.var 2)) (.var 1)) (.var 0)
  have bad : J (.var 2) (.var 1) :=
    complete (.trans (.symm l.sound) (.trans e.sound r.sound))
  cases bad with
  | first m _ => cases m
  | second m _ => cases m
  | test ready _ => cases ready with
    | inl m => cases m
    | inr m => cases m

theorem has_blocker : ∃ F, Blocks F ∧ F (closed left) (closed right) := by
  rw [blocked_iff, closed_term, closed_term]
  exact unequal

variable {F : W → W → Prop}

private def k (t : W) := W.ap (.two .x) t

/-- At a ready pair the two new last arguments cannot provide the failing split. -/
theorem raise_pair (b : Blocks F) (p : F s t) (r : Ready s ∨ Ready t) :
    F (s.up 0) (t.up 0) :=
  (b.split (b.test p r)).resolve_right (b.variableCase 0)

private theorem distance (b : Blocks F) (p : F (closed left) (closed right)) (i : Nat) :
    F (k (k (.var i))) (.two .x) := by
  induction i with
  | zero =>
    have h := b.test p (.inl (.partialTwo twice (.two .x)))
    exact b.second (b.first h (.two twice (.two .x) (.var 0)))
      (.two .x (.two .x) (.var 0))
  | succ i ih => exact raise_pair b ih (.inr (.two _))

private theorem offset (b : Blocks F) (p : F (closed left) (closed right)) (i j : Nat) :
    F (k (.var (i+1+j))) (k (.var j)) := by
  induction j with
  | zero =>
    have h := b.test (distance b p i) (.inr (.two _))
    exact b.first h (.two .x (k (.var (i+1))) (.var 0))
  | succ j ih => exact raise_pair b ih (.inl (.partialTwo .x _))

/-- No hypothesis on the representation of F has been made yet. -/
theorem all_distances (b : Blocks F) (p : F (closed left) (closed right))
    {x y : Nat} (hy : 0 < y) (hxy : y < x) : F (.var x) (.var y) := by
  let i := x - y - 1
  let j := y - 1
  have h := b.test (offset b p i j) (.inl (.partialTwo .x _))
  have u := b.first h (.two .x (.var (i+1+j+1)) (.var 0))
  have v := b.second u (.two .x (.var (j+1)) (.var 0))
  rwa [show i+1+j+1 = x by omega, show j+1 = y by omega] at v

private theorem repeat_value (n : Nat) (c : Nat → Nat) (bound : ∀ i, c i < n) :
    ∃ i j, i < j ∧ c i = c j := by
  induction n generalizing c with
  | zero => exact (Nat.not_lt_zero _ (bound 0)).elim
  | succ n ih =>
    by_cases occurs : ∃ k, c k = n
    · obtain ⟨k, hk⟩ := occurs
      by_cases later : ∃ l, k < l ∧ c l = n
      · obtain ⟨l, hl, e⟩ := later
        exact ⟨k, l, hl, hk.trans e.symm⟩
      · have smaller (i : Nat) : c (k+1+i) < n := by
          have ne : c (k+1+i) ≠ n := fun e => later ⟨_, by omega, e⟩
          have := bound (k+1+i)
          omega
        obtain ⟨i, j, lt, e⟩ := ih (fun i => c (k+1+i)) smaller
        exact ⟨k+1+i, k+1+j, by omega, e⟩
    · apply ih c
      intro i
      have ne : c i ≠ n := fun e => occurs ⟨i, e⟩
      have := bound i
      omega

/-- Even on variable pairs alone, a finite left state and the entire right
index cannot determine failure. No periodicity or application law is assumed. -/
theorem no_finite_colors (b : Blocks F) (p : F (closed left) (closed right))
    (n : Nat) (c : Nat → Fin n) (bad : Fin n → Nat → Prop) :
    ¬ ∀ i j, F (.var i) (.var j) ↔ bad (c i) j := by
  intro reads
  obtain ⟨i, j, lt, same⟩ := repeat_value n (fun k => (c (k+1)).val) (fun k => (c (k+1)).isLt)
  have eq : c (i+1) = c (j+1) := Fin.ext same
  have forced := all_distances b p (Nat.zero_lt_succ i) (Nat.succ_lt_succ lt)
  have hit := (reads _ _).mp forced
  rw [← eq] at hit
  exact b.variableCase _ ((reads _ _).mpr hit)

end FrontierResearch.Colors
