import FrontierResearch.PairOrbit
import FrontierResearch.Hardness
import FrontierResearch.Enumerate

/-! The two meeting bounds suffice for both tests. The stationary
target and the final clearing of the bit supply synchronous meetings. -/
namespace FrontierResearch.PairMachine
open Lambda Heights Machine Drain ReductionSource PairOrbit PairSwitch
open Hardness (Recognized Hard index unary)
open Universal (program startAt)

def code (p : List Instr) := table (clean p)
def startCode (p : List Instr) := Fixed.input p 240
def finalCode (p : List Instr) := Fixed.goal p 240

variable {m : Body} {p : List Instr}

theorem inputs (p : List Instr) (s : Config) (b : Bool) :
    High (code p) (startCode p s + b.toNat) :=
  Fixed.enough (Compact.enough (clean p)) s b

theorem stays (p : List Instr) (i : Nat) : (code p).orbit (finalCode p) i = finalCode p := by
  induction i with
  | zero => rfl
  | succ _ ih => rw [Table.orbit,ih]; exact Fixed.stays p 240

theorem target_iff (e : Codes m (code p)) (s : Config) :
    Equal (word m (startCode p s)) (word m (finalCode p)) ↔ Terminates p s := by
  have ha := inputs p s false
  have hb : High (code p) (finalCode p) := by
    intro i
    rw [stays]
    exact Compact.enough (clean p) _
  rw [← Fixed.hit_iff p 240 s]
  constructor
  · intro q
    obtain ⟨i,j,h⟩ := necessary e ha hb q
    exact ⟨i,h.trans (stays p j)⟩
  · rintro ⟨i,h⟩
    exact sufficient e ha hb ⟨i,h.trans (stays p i).symm⟩

theorem synced (p : List Instr) (s : Config) (h : Halts p s) :
    ∃ i, (table p).orbit (start p s 240) i = (table p).orbit (start p s 240 + 1) i := by
  obtain ⟨n,hn⟩ := h
  have meet (b : Bool) : (table p).orbit (start p s 240 + b.toNat) (n+1) =
      encode p 240 ⟨run p s n,false⟩ := by
    rw [orbit_start,eRun]
    simp only [eStep,eRun_cfg,hn,↓reduceIte]
  exact ⟨n+1,(meet false).trans (meet true).symm⟩

theorem adjacent_iff (e : Codes m (code p)) (s : Config) :
    Equal (word m (startCode p s)) (word m (startCode p s + 1)) ↔ Terminates p s := by
  have ha := inputs p s false
  have hb := inputs p s true
  have halt := (halts_iff (clean p) (normalize p s)).trans (clean_iff p s)
  refine Iff.trans ?_ halt
  exact ⟨fun q => (meets_iff _ _ 240).mp (necessary e ha hb q),
    fun h => sufficient e ha hb (synced _ _ h)⟩

def target (m : Body) (n : Nat) := Equal (word m n) (word m (finalCode program))
def adjacent (m : Body) (n : Nat) := Equal (word m n) (word m (n+1))

theorem tests (e : Codes m (code program)) (xs : List Instr) (n : Nat) :
    (target m (index xs n) ↔ Terminates xs (unary n)) ∧
    (adjacent m (index xs n) ↔ Terminates xs (unary n)) := by
  have a := target_iff e (startAt 0 xs (unary n))
  have b := adjacent_iff e (startAt 0 xs (unary n))
  unfold startCode at a b
  rw [Hardness.height_eq] at a b
  have u := Universal.universal xs (unary n)
  exact ⟨a.trans u,b.trans u⟩

/-- Within the two-counter model, reductions are positive total runs
on the encoded inputs and even the complement has no recognizer. -/
def Lower (P : Nat → Prop) : Prop := Hard P ∧ ¬ Recognized (fun n => ¬ P n)

theorem lower (e : Codes m (code program)) :
    Lower (target m) ∧ Lower (adjacent m) :=
  ⟨Hardness.lower (fun p n => (tests e p n).1),
   Hardness.lower (fun p n => (tests e p n).2)⟩

end FrontierResearch.PairMachine
