import FrontierResearch.Minsky.Words
import FrontierResearch.PairResult

/-! Both tests use exactly the public two-letter sequence, independent
of the tape and the transition table. -/
namespace FrontierResearch.PairTape
open Lambda Minsky PairResult

variable {k : Nat}

theorem tape (T : TM k) (t : Tape) :
    let n := sharedHeight T t
    (Equal (W n) (W H) ↔ T.Halts (T.start t)) ∧
    (Equal (W n) (W (n+1)) ↔ T.Halts (T.start t)) := by
  have machine := (Universal.universal (program T) (input t)).trans (halts T t)
  have code := verified (PairMachine.code Universal.program)
  exact ⟨(PairMachine.target_iff code _).trans machine,
         (PairMachine.adjacent_iff code _).trans machine⟩

theorem numbers (T : TM k) :
    let f := Hardness.index (recognizer T)
    Hardness.Computes f ∧ ∀ n,
      (Equal (W (f n)) (W H) ↔ T.Halts (T.start (unary n))) ∧
      (Equal (W (f n)) (W (f n+1)) ↔ T.Halts (T.start (unary n))) := by
  refine ⟨Hardness.index_computable _,fun n => ?_⟩
  have r := reduction (recognizer T) n
  exact ⟨r.1.trans (unary_iff T n),r.2.trans (unary_iff T n)⟩

/-- Directly exclude recognition of either complement by a binary
table on unary input. No enumeration of Turing machines is needed. -/
theorem complements (T : TM k) :
    (¬ ∀ n, (¬ Equal (W n) (W H)) ↔ T.Halts (T.start (unary n))) ∧
    (¬ ∀ n, (¬ Equal (W n) (W (n+1))) ↔ T.Halts (T.start (unary n))) := by
  obtain ⟨a,b⟩ := PairResult.result.2.2.2
  exact ⟨fun h => a.2 ⟨recognizer T,fun n => (h n).trans (unary_iff T n).symm⟩,
         fun h => b.2 ⟨recognizer T,fun n => (h n).trans (unary_iff T n).symm⟩⟩

/-- The same single-state table stops on ink and moves forever on blanks. -/
def scan : TM 1 := ⟨0,#v[⟨some ⟨0,true,false⟩,none⟩]⟩

theorem yes :
    let n := sharedHeight scan ⟨[],true,[]⟩
    Equal (W n) (W H) ∧ Equal (W n) (W (n+1)) := by
  have p : scan.Halts (scan.start ⟨[],true,[]⟩) := ⟨_,⟨0,.nil⟩,rfl⟩
  have r := tape scan ⟨[],true,[]⟩
  exact ⟨r.1.mpr p,r.2.mpr p⟩

theorem no :
    let n := sharedHeight scan ⟨[],false,[]⟩
    ¬ Equal (W n) (W H) ∧ ¬ Equal (W n) (W (n+1)) := by
  have never {s u i} (run : Run scan.step s i u) :
      s.tape.here = false → s.tape.right = [] → scan.step u ≠ none := by
    induction run with
    | nil =>
      intro l _
      simp [TM.step,scan,TM.row,Row.read,l]
    | @more x y i z e _ ih =>
      intro l r
      have step : scan.step x = some ⟨0,⟨false :: x.tape.left,false,[]⟩⟩ := by
        simp [TM.step,scan,TM.row,Row.read,l,Action.apply,Tape.move,r]
      cases Option.some.inj (e.symm.trans step)
      exact ih rfl rfl
  have bad : ¬ scan.Halts (scan.start ⟨[],false,[]⟩) := by
    rintro ⟨_,⟨_,run⟩,h⟩
    exact never run rfl rfl h
  have r := tape scan ⟨[],false,[]⟩
  exact ⟨fun h => bad (r.1.mp h),fun h => bad (r.2.mp h)⟩

end FrontierResearch.PairTape
