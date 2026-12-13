import FrontierResearch.Machine

/-! The partial transition from Dudenhefner, FSCD 2022, Definition 2.
The program counter here is never clipped. A failed lookup stops the run. -/
namespace FrontierResearch.ReductionSource
open Machine

def step (p : List Instr) (s : Config) : Option Config :=
  match p[s.pc]? with
  | none => none
  | some .incA => some ⟨s.pc+1, s.a+1, s.b⟩
  | some .incB => some ⟨s.pc+1, s.a, s.b+1⟩
  | some (.decA q) => match s.a with
    | 0 => some ⟨s.pc+1, 0, s.b⟩
    | a+1 => some ⟨q, a, s.b⟩
  | some (.decB q) => match s.b with
    | 0 => some ⟨s.pc+1, s.a, 0⟩
    | b+1 => some ⟨q, s.a, b⟩

/-- A finite path to a configuration without an instruction, allowing zero steps. -/
inductive Terminates (p : List Instr) : Config → Prop where
  | done : step p s = none → Terminates p s
  | more : step p s = some t → Terminates p t → Terminates p s

variable {p : List Instr} {s u : Config}

theorem missing : step p s = none ↔ (normalize p s).pc = p.length := by
  have h : step p s = none ↔ p[s.pc]? = none := by
    unfold step
    cases p[s.pc]? with
    | none => simp
    | some i => cases i <;> cases s.a <;> cases s.b <;> simp
  rw [h, List.getElem?_eq_none_iff]
  simp [normalize, clip]
  omega

theorem follows (h : step p s = some u) :
    machineStep p (normalize p s) = normalize p u := by
  have valid : s.pc < p.length := by
    by_cases bad : s.pc < p.length
    · exact bad
    simp [step, List.getElem?_eq_none (Nat.le_of_not_gt bad)] at h
  have e : normalize p s = s := by
    simp [normalize, clip, Nat.min_eq_left (Nat.le_of_lt valid)]
  rw [e, machineStep, if_pos valid]
  unfold step at h
  cases hp : p[s.pc]? with
  | none => simp [hp] at h
  | some i =>
    rw [hp] at h
    cases i <;> cases ha : s.a <;> cases hb : s.b <;>
      simp only [ha, hb, Option.some.injEq] at h <;> cases h <;> rfl

theorem skip (h : step p s = some u) (i) : run p s (i+1) = run p u i := by
  induction i with
  | zero => exact follows h
  | succ i ih => exact congrArg (machineStep p) ih

theorem halts_iff (p : List Instr) (s : Config) : Halts p s ↔ Terminates p s := by
  constructor
  · rintro ⟨i,hi⟩
    induction i generalizing s with
    | zero => exact .done (missing.mpr hi)
    | succ i ih =>
      cases h : step p s with
      | none => exact .done h
      | some u =>
        rw [skip h i] at hi
        exact .more h (ih _ hi)
  · intro h
    induction h with
    | done e => exact ⟨0, missing.mp e⟩
    | more e _ ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨i+1, by rw [skip e, hi]⟩

/-- One successful decrement and jump, then fall through on zero. -/
theorem halting_example : Terminates [.decA 0] ⟨0,1,0⟩ :=
  .more (t := ⟨0,0,0⟩) rfl (.more (t := ⟨1,0,0⟩) rfl (.done rfl))

theorem missing_at_start : Terminates [] ⟨7,4,1⟩ := .done rfl

theorem beyond_end : Terminates [.incA, .decB 8] ⟨1,4,1⟩ :=
  .more (t := ⟨8,4,0⟩) rfl (.done rfl)

/-- The two configurations have successors in the same pair. -/
theorem looping_example : ¬ Terminates [.incA, .decA 0] ⟨0,0,0⟩ := by
  have no {v} (h : Terminates [.incA, .decA 0] v) :
      v = ⟨0,0,0⟩ ∨ v = ⟨1,1,0⟩ → False := by
    induction h with
    | done e =>
      rintro (rfl|rfl) <;> cases e
    | more e _ ih =>
      rintro (rfl|rfl)
      · exact ih (.inr (Option.some.inj e.symm))
      · exact ih (.inl (Option.some.inj e.symm))
  exact fun h => no h (.inl rfl)

end FrontierResearch.ReductionSource
