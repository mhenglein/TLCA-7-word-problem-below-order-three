import FrontierResearch.Block

/-! A simulated transition is a nonempty finite path. This suffices even if the
path returns to the same configuration, or passes another designated start. -/
namespace FrontierResearch.Emulate
open Machine ReductionSource Block

variable {p : List Instr} {s u : Config}

theorem back (h : Pos p s u) (e : Terminates p u) : Terminates p s := by
  induction h with
  | single h => exact .more h e
  | trans _ _ a b => exact a (b e)

/-- Height of a derivation ending at the first missing instruction. -/
inductive Stops (p : List Instr) : Config → Nat → Prop where
  | done {s : Config} : step p s = none → Stops p s 0
  | next {s t : Config} {n : Nat} : step p s = some t → Stops p t n → Stops p s (n+1)

theorem count (e : Terminates p s) : ∃ n, Stops p s n := by
  induction e with
  | done h => exact ⟨0, .done h⟩
  | more h _ ih =>
    obtain ⟨n,e⟩ := ih
    exact ⟨n+1, .next h e⟩

theorem terminates {n} (h : Stops p s n) : Terminates p s := by
  induction h with
  | done h => exact .done h
  | next h _ ih => exact .more h ih

theorem decrease (h : Pos p s u) {n} (e : Stops p s n) : ∃ m, m < n ∧ Stops p u m := by
  induction h generalizing n with
  | single h =>
    cases e with
    | done x => rw [x] at h; cases h
    | next x t =>
      cases Option.some.inj (x.symm.trans h)
      exact ⟨_, Nat.lt_succ_self _, t⟩
  | trans _ _ a b =>
    obtain ⟨_,l,t⟩ := a e
    obtain ⟨_,k,v⟩ := b t
    exact ⟨_, Nat.lt_trans k l, v⟩

theorem iff_of_paths (src dst : List Instr) (mark : Config → Config)
    (finish : ∀ s, step src s = none → Terminates dst (mark s))
    (next : ∀ s u, step src s = some u → Pos dst (mark s) (mark u)) (s : Config) :
    Terminates dst (mark s) ↔ Terminates src s := by
  constructor
  · intro h
    obtain ⟨n,e⟩ := count h
    clear h
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      cases v : step src s with
      | none => exact .done v
      | some u =>
        obtain ⟨m,l,t⟩ := decrease (next _ _ v) e
        exact .more v (ih m l u t)
  · intro h
    induction h with
    | done x => exact finish _ x
    | more x _ ih => exact back (next _ _ x) ih

/-- An instruction returning to the same mark on every simulated step cannot
produce a spurious halting derivation. -/
theorem no_cycle (h : Pos p s s) : ¬ Terminates p s := by
  intro t
  obtain ⟨n,e⟩ := count t
  clear t
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,l,v⟩ := decrease h e
    exact ih m l v

end FrontierResearch.Emulate
