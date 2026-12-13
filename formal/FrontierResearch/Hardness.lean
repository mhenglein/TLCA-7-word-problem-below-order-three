import FrontierResearch.Universal
import FrontierResearch.PreludeCode
import FrontierResearch.Compact

/-! The tests are raw predicates on heights. Use two physical counters for
both the source recognizers and the total height transformations. -/
namespace FrontierResearch.Hardness
open Machine ReductionSource Block Universal Assembler Registers Virtual
open Interpreter PreludeCode

def unary (n : Nat) : Config := ⟨0,2^n,0⟩

def Recognized (P : Nat → Prop) : Prop :=
  ∃ p : List Instr, ∀ n, P n ↔ Terminates p (unary n)

/-- The output uses the same convention as the input and the PC has left
the program. Every input has a concrete, nonempty, terminating execution. -/
def Computes (f : Nat → Nat) : Prop :=
  ∃ p : List Instr, ∀ n, Pos p (unary n) ⟨p.length,2^(f n),0⟩

def Hard (P : Nat → Prop) : Prop :=
  ∀ Q, Recognized Q → ∃ f, Computes f ∧ ∀ n, Q n ↔ P (f n)

theorem packed (n : Nat) : pack (single n) = 2^n := by
  change 2^n * 1 = 2^n
  exact Nat.mul_one _

theorem arithmetic {c : Cmd} {f : Nat → Nat}
    (h : ∀ n, Eval c (single n) (single (f n))) : Computes f := by
  refine ⟨compile c, fun n => ?_⟩
  simpa only [mark, packed, unary] using compiled (h n)

def scaleFor (u : List Instr) := base (Drain.clean u) * padding 240

theorem pack_state (xs : List Instr) (n : Nat) :
    pack (state xs (unary n) 1) = 2^(2^n) * (7^Interpreter.code xs * 11) := by
  change 2^(2^n) * (1 * (1 * (7^Interpreter.code xs * 11))) = _
  rw [Nat.one_mul, Nat.one_mul]

theorem height_eq (u xs : List Instr) (n : Nat) :
    Fixed.input u 240 (startAt 0 xs (unary n)) =
      height (scaleFor u) (Interpreter.code xs) n := by
  simp [Fixed.input, startAt, mark, pack_state, Machine.start, normalize, clip,
    encode, Machine.code, scaleFor, height]

def target (n : Nat) :=
  Lambda.Equal (Fixed.W program n) (Fixed.W program (Fixed.goal program 240))

def forward (n : Nat) :=
  WeakOpen.Path (Head.closed (Fixed.W program n))
    (Head.closed (Fixed.W program (Fixed.goal program 240)))

def adjacent (n : Nat) :=
  Lambda.Equal (Fixed.W program n) (Fixed.W program (n+1))

def index (xs : List Instr) := height (scaleFor program) (Interpreter.code xs)

theorem tests (xs : List Instr) (n : Nat) :
    (target (index xs n) ↔ Terminates xs (unary n)) ∧
    (forward (index xs n) ↔ Terminates xs (unary n)) ∧
    (adjacent (index xs n) ↔ Terminates xs (unary n)) := by
  have h := Compact.fixed program (startAt 0 xs (unary n))
  dsimp only at h
  rw [height_eq] at h
  have u := universal xs (unary n)
  exact ⟨h.1.trans u,h.2.1.trans u,h.2.2.trans u⟩

theorem index_computable (xs : List Instr) : Computes (index xs) :=
  arithmetic (fixed_ok _ _)

/-- A recognizer for the complement would recognize its own failure.
The machine d is constructed before its numerical code is supplied. -/
theorem diagonal {P : Nat → Prop} {g : Cmd} {j : Nat → Nat → Nat}
    (calcDiag : ∀ n, Eval g (single n) (single (j n n)))
    (h : ∀ p n, P (j (Interpreter.code p) n) ↔ Terminates p (unary n)) :
    ¬ Recognized (fun n => ¬ P n) := by
  rintro ⟨q,hq⟩
  let c := Cmd.seq g (PreludeCode.init q)
  let d := prepend c
  let e := Interpreter.code d
  have ev : Eval c (single e) (state q (unary (j e e)) 1) :=
    .seq (calcDiag e) (init_ok q _)
  have run : Terminates d (unary e) ↔ Terminates q (unary (j e e)) := by
    have v := initialized ev
    rw [mark, packed] at v
    exact v
  have bad := ((h d e).trans run).trans (hq (j e e)).symm
  have no : ¬ P (j e e) := fun yes => bad.mp yes yes
  exact no (bad.mpr no)

theorem lower {P : Nat → Prop}
    (h : ∀ p n, P (index p n) ↔ Terminates p (unary n)) :
    Hard P ∧ ¬ Recognized (fun n => ¬ P n) := by
  refine ⟨?_, diagonal (j:=height (scaleFor program)) (diag_ok _) h⟩
  rintro Q ⟨p,hp⟩
  exact ⟨index p, index_computable p, fun n => (hp n).trans (h p n).symm⟩

theorem fixed_target : Hard target ∧ ¬ Recognized (fun n => ¬ target n) :=
  lower (fun p n => (tests p n).1)

theorem adjacent_pair : Hard adjacent ∧ ¬ Recognized (fun n => ¬ adjacent n) :=
  lower (fun p n => (tests p n).2.2)

theorem weak_target : Hard forward ∧ ¬ Recognized (fun n => ¬ forward n) :=
  lower (fun p n => (tests p n).2.1)

end FrontierResearch.Hardness
