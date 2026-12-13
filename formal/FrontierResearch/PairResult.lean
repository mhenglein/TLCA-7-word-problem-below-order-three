import FrontierResearch.PairMachine
import FrontierResearch.PairCompiler

/-! The alphabet is fixed before the source machine and its input are
chosen. Both height reductions use the same effective index map. -/
namespace FrontierResearch.PairResult
open Lambda Head WeakOpen Heights Dual PairStacks PairSwitch PairOrbit PairMachine
open Machine ReductionSource
open Universal (program startAt)
open Hardness (unary index)
open TowerProducts (reverseBody)

theorem laws (m : Body) : PairGates.Laws (G m) where
  gT_zero := gT m 0
  gT_high := by
    intro n h
    have a := gT m n
    rwa [d,Nat.max_eq_right h] at a
  f_zero := zero m
  f_six := six m
  f_twelve := mulSix m 2 (by decide)
  f_mul_six := fun h => mulSix m _ h
  f_mul_six_two := mulSixTwo m
  f_pair := fun h => testPair m h

/-- The circuit can now be chosen. No recursion or fixed point at the
level of syntax is involved. -/
theorem verified (t : Table) : Codes (PairCompiler.circuit t) t where
  off _ h := PairCompiler.circuit_ok (laws _) h false
  on _ h := PairCompiler.circuit_ok (laws _) h true

def witness := PairCompiler.circuit (PairMachine.code program)
def W (n : Nat) := word witness n
def H := finalCode program

theorem reduction (xs : List Instr) (n : Nat) :
    (Equal (W (index xs n)) (W H) ↔ Terminates xs (unary n)) ∧
    (Equal (W (index xs n)) (W (index xs n+1)) ↔ Terminates xs (unary n)) :=
  tests (verified (PairMachine.code program)) xs n

theorem yes : Equal (W (startCode program (startAt 0 [] ⟨0,0,0⟩))) (W H) :=
  (target_iff (verified (PairMachine.code program)) _).mpr Universal.yes

theorem no :
    ¬ Equal (W (startCode program (startAt 0 [.incA,.decA 0] ⟨0,0,0⟩))) (W H) :=
  fun p => Universal.no ((target_iff (verified (PairMachine.code program)) _).mp p)

/-- Two distinct non-erasing binary letters. For both comparisons the
positive instances have finite proof certificates at every height.
Inside the two-counter model both predicates are hard and neither
complement has a recognizer. -/
theorem result :
    reverseBody ≠ letter witness ∧
    (∀ n, alphabet witness (W n)) ∧
    (∀ i j, Equal (W i) (W j) ↔ ∃ k, Enumerate.accepts (W i) (W j) k = true) ∧
    Lower (fun n => Equal (W n) (W H)) ∧
    Lower (fun n => Equal (W n) (W (n+1))) :=
  ⟨different _, letters witness, fun _ _ => Enumerate.equal_iff _ _,
    lower (verified (PairMachine.code program))⟩

end FrontierResearch.PairResult
