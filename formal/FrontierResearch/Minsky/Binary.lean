import FrontierResearch.PreludeCode
import FrontierResearch.Decoder

/-! Binary tape operations used by the Minsky bridge.

The tape is represented by two binary stacks.  Register 2 is the stack on the
right of the head and register 1 is the stack on the left.  The low bit of a
stack is the symbol adjacent to the head.  Registers 5 and 7 provide scratch space. Register 8
holds the decoded bit until it moves to register 0.
-/
namespace FrontierResearch.Minsky.Binary

open Frame Virtual Registers PreludeCode Decoder

def move25 : Cmd := move 2 5
def move80 : Cmd := move 8 0
def move15 : Cmd := move 1 5
def move51 : Cmd := move 5 1

def double1 : Cmd := .loop 5 (adds 1 2)
def double2 : Cmd := .loop 5 (adds 2 2)

theorem move25_ok :
    Eval move25 (frame a b i p f w n q r t)
      (frame a b 0 p f (w+i) n q r t) := by
  unfold move25 move
  refine transfer 2 (.add 5)
    (fun l z => frame a b l p f z n q r t) (fun _ _ => rfl) ?_ i w
  intro l z
  rw [write2]
  exact add (by rw [write5]; rfl)

theorem move80_ok :
    Eval move80 (frame a b i p f w n q r t)
      (frame (a+r) b i p f w n q 0 t) := by
  unfold move80 move
  refine transfer 8 (.add 0)
    (fun l z => frame z b i p f w n q l t) (fun _ _ => rfl) ?_ r a
  intro l z
  rw [write8]
  exact add (by rw [write0]; rfl)

theorem move15_ok :
    Eval move15 (frame a b i p f w n q r t)
      (frame a 0 i p f (w+b) n q r t) := by
  unfold move15 move
  refine transfer 1 (.add 5)
    (fun l z => frame a l i p f z n q r t) (fun _ _ => rfl) ?_ b w
  intro l z
  rw [write1]
  exact add (by rw [write5]; rfl)

theorem move51_ok :
    Eval move51 (frame a b i p f w n q r t)
      (frame a (b+w) i p f 0 n q r t) := by
  unfold move51 move
  refine transfer 5 (.add 1)
    (fun l z => frame a z i p f l n q r t) (fun _ _ => rfl) ?_ w b
  intro l z
  rw [write5]
  exact add (by rw [write1]; rfl)

theorem double1_ok :
    Eval double1 (frame a b i p f w n q r t)
      (frame a (b+2*w) i p f 0 n q r t) := by
  unfold double1
  have h := transfer 5 (adds 1 2)
    (fun l z => frame a (b+2*z) i p f l n q r t) (fun _ _ => rfl)
    (by
      intro l z
      rw [write5]
      have h := counted 1 (fun v => frame a v i p f l n q r t)
        (fun _ => add (by rw [write1]; rfl)) (b+2*z) 2
      simpa [Nat.mul_succ, Nat.add_assoc] using h) w 0
  simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] using h

theorem double2_ok :
    Eval double2 (frame a b i p f w n q r t)
      (frame a b (i+2*w) p f 0 n q r t) := by
  unfold double2
  have h := transfer 5 (adds 2 2)
    (fun l z => frame a b (i+2*z) p f l n q r t) (fun _ _ => rfl)
    (by
      intro l z
      rw [write5]
      have h := counted 2 (fun v => frame a b v p f l n q r t)
        (fun _ => add (by rw [write2]; rfl)) (i+2*z) 2
      simpa [Nat.mul_succ, Nat.add_assoc] using h) w 0
  simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] using h

def shift (right write : Bool) : Cmd :=
  if right then
    .seq move25 (.seq half (.seq move80 (.seq (move 5 2)
      (.seq move15 (.seq double1 (if write then .add 1 else .skip))))))
  else
    .seq move15 (.seq half (.seq move80 (.seq move51
      (.seq move25 (.seq double2 (if write then .add 2 else .skip))))))

theorem shift_right (w h : Bool) (m n : Nat) :
    Eval (shift true w)
      (frame 0 m (h.toNat + 2*n) 0 0 0 0 0 0 0)
      (frame h.toNat (w.toNat + 2*m) n 0 0 0 0 0 0 0) := by
  unfold shift
  simp only [↓reduceIte]
  refine .seq move25_ok ?_
  rw [Nat.zero_add, Nat.add_comm h.toNat]
  refine .seq (half_ok (Bool.toNat_le h)) (.seq move80_ok ?_)
  rw [Nat.zero_add]
  refine .seq move52 ?_
  rw [Nat.zero_add]
  refine .seq move15_ok ?_
  rw [Nat.zero_add]
  refine .seq double1_ok ?_
  rw [Nat.zero_add]
  cases w
  · rw [Bool.toNat_false, Nat.zero_add]; exact .skip
  · rw [Bool.toNat_true, Nat.add_comm 1 (2*m)]
    exact add (by rw [write1]; rfl)

theorem shift_left (w h : Bool) (m n : Nat) :
    Eval (shift false w)
      (frame 0 (h.toNat + 2*m) n 0 0 0 0 0 0 0)
      (frame h.toNat m (w.toNat + 2*n) 0 0 0 0 0 0 0) := by
  unfold shift
  simp only [↓reduceIte,Bool.false_eq_true]
  refine .seq move15_ok ?_
  rw [Nat.zero_add, Nat.add_comm h.toNat]
  refine .seq (half_ok (Bool.toNat_le h)) (.seq move80_ok ?_)
  rw [Nat.zero_add]
  refine .seq move51_ok ?_
  rw [Nat.zero_add]
  refine .seq move25_ok ?_
  rw [Nat.zero_add]
  refine .seq double2_ok ?_
  rw [Nat.zero_add]
  cases w
  · rw [Bool.toNat_false, Nat.zero_add]; exact .skip
  · rw [Bool.toNat_true, Nat.add_comm 1 (2*n)]
    exact add (by rw [write2]; rfl)

def loadRight : Cmd := .seq move05 (move 5 2)

theorem loadRight_ok (n : Nat) :
    Eval loadRight (single n) (frame 0 0 n 0 0 0 0 0 0 0) := by
  unfold single
  refine .seq move05_ok ?_
  rw [Nat.zero_add]
  simpa only [Nat.zero_add] using
    (move52 (a:=0) (b:=0) (i:=0) (p:=0) (f:=0) (w:=n) (n:=0) (q:=0) (r:=0) (t:=0))

def prepare : Cmd := .seq pow2 (.seq (.test 0 .skip .skip) loadRight)

theorem prepare_ok (x : Nat) :
    Eval prepare (single x) (frame 0 0 (2^x - 1) 0 0 0 0 0 0 0) := by
  refine .seq pow2_ok (.seq ?_ (loadRight_ok _))
  refine .pos (Nat.pow_pos (by decide)) ?_
  rw [write0]
  exact .skip

def delimiter : Cmd := .seq pow2 loadRight

theorem delimiter_ok (x : Nat) :
    Eval delimiter (single x) (frame 0 0 (2^x) 0 0 0 0 0 0 0) :=
  .seq pow2_ok (loadRight_ok _)

end FrontierResearch.Minsky.Binary
