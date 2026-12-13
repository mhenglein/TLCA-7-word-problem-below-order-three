import FrontierResearch.ReductionSource

/-! One final state for every terminating run. Both jumps and the
starting address must be clipped *before* adding the two loops. -/
namespace FrontierResearch.Drain
open Machine ReductionSource

def redirect (p : List Instr) : Instr → Instr
  | .decA q => .decA (clip p q)
  | .decB q => .decB (clip p q)
  | .incA => .incA
  | .incB => .incB

def clean (p : List Instr) : List Instr :=
  p.map (redirect p) ++ [.decA p.length, .decB (p.length + 1)]

def finish (p : List Instr) : Config := ⟨(clean p).length, 0, 0⟩

variable {p : List Instr} {s u : Config}

theorem length (p : List Instr) : (clean p).length = p.length + 2 := by
  simp [clean]

theorem live (e : step p s = some u) :
    step (clean p) (normalize p s) = some (normalize p u) := by
  have h : s.pc < p.length := by
    apply Nat.lt_of_not_ge
    intro bad
    simp [step, List.getElem?_eq_none bad] at e
  have addr : (clean p)[s.pc]? = p[s.pc]?.map (redirect p) := by
    rw [clean, List.getElem?_append_left (by simpa using h), List.getElem?_map]
  have unchanged : normalize p s = s := by
    simp [normalize, clip, Nat.min_eq_left (Nat.le_of_lt h)]
  rw [unchanged]
  unfold step at e ⊢
  rw [addr]
  cases hp : p[s.pc]? with
  | none => simp [hp] at e
  | some i =>
    rw [hp] at e
    have next : clip p (s.pc + 1) = s.pc + 1 := Nat.min_eq_left h
    cases i <;> cases ha : s.a <;> cases hb : s.b <;>
      simp only [ha, hb, Option.some.injEq] at e <;> cases e <;>
      simp only [Option.map, redirect, normalize, next]

theorem reflect (h : Terminates (clean p) (normalize p s)) : Terminates p s := by
  generalize start : normalize p s = v at h
  induction h generalizing s with
  | done miss =>
    cases e : step p s with
    | none => exact .done e
    | some u => rw [← start, live e] at miss; cases miss
  | more move _ ih =>
    cases e : step p s with
    | none => exact .done e
    | some u =>
      rw [← start, live e] at move
      exact .more e (ih (Option.some.inj move))

private theorem drainB (p : List Instr) (b : Nat) :
    ∃ i, run (clean p) ⟨p.length+1, 0, b⟩ i = finish p := by
  have addr : (clean p)[p.length+1]? = some (.decB (p.length+1)) := by
    rw [clean, List.getElem?_append_right (by simp)]
    simp
  induction b with
  | zero =>
    refine ⟨1, ?_⟩
    have e : step (clean p) ⟨p.length+1,0,0⟩ = some (finish p) := by
      simp only [step, addr, finish, length]
    rw [skip e 0, run]
    simp [finish, normalize, clip]
  | succ b ih =>
    obtain ⟨i,hi⟩ := ih
    have e : step (clean p) ⟨p.length+1,0,b+1⟩ = some ⟨p.length+1,0,b⟩ := by
      simp only [step, addr]
    exact ⟨i+1, (skip e i).trans hi⟩

theorem drain (p : List Instr) (a b : Nat) :
    ∃ i, run (clean p) ⟨p.length, a, b⟩ i = finish p := by
  have addr : (clean p)[p.length]? = some (.decA p.length) := by
    rw [clean, List.getElem?_append_right (by simp)]
    simp
  induction a with
  | zero =>
    obtain ⟨i,hi⟩ := drainB p b
    have e : step (clean p) ⟨p.length,0,b⟩ = some ⟨p.length+1,0,b⟩ := by
      simp only [step, addr]
    exact ⟨i+1, (skip e i).trans hi⟩
  | succ a ih =>
    obtain ⟨i,hi⟩ := ih
    have e : step (clean p) ⟨p.length,a+1,b⟩ = some ⟨p.length,a,b⟩ := by
      simp only [step, addr]
    exact ⟨i+1, (skip e i).trans hi⟩

theorem reaches (h : Terminates p s) :
    ∃ i, run (clean p) (normalize p s) i = finish p := by
  induction h with
  | @done v miss =>
    have eq : normalize p v = ⟨p.length,v.a,v.b⟩ := by
      exact congrArg (fun i => Config.mk i v.a v.b) (missing.mp miss)
    rw [eq]
    exact drain p _ _
  | more e _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i+1, (skip (live e) i).trans hi⟩

theorem clean_iff (p : List Instr) (s : Config) :
    Terminates (clean p) (normalize p s) ↔ Terminates p s := by
  refine ⟨reflect, fun h => (halts_iff _ _).mp ?_⟩
  obtain ⟨i,hi⟩ := reaches h
  exact ⟨i, by rw [hi]; rfl⟩

end FrontierResearch.Drain
