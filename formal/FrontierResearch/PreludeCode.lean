import FrontierResearch.Interpreter

/-! Both reductions compute the same height from (input, program number).
They differ only in what goes into the second register. -/
namespace FrontierResearch.PreludeCode
open Frame Registers Virtual Machine Interpreter

def single (n : Nat) : Store := frame n 0 0 0 0 0 0 0 0 0

def height (B e n : Nat) : Nat :=
  B * 2 ^ (2 ^ (2 ^ n) * (7 ^ e * 11))

def adds (j : Reg) : Nat → Cmd
  | 0 => .skip
  | k+1 => .seq (.add j) (adds j k)

def move05 : Cmd := move 0 5
def copy01 : Cmd := .seq (.loop 0 (.seq (.add 1) (.add 5))) (move 5 0)
def scale0 (k : Nat) : Cmd := .seq move05 (.loop 5 (adds 0 k))
def pow2 : Cmd := .seq (move 0 6) (.seq (.add 0) (.loop 6 (scale0 2)))

def compute (B : Nat) : Cmd :=
  .seq pow2 (.seq pow2 (.seq (.loop 1 (scale0 7))
    (.seq (scale0 11) (.seq pow2 (scale0 B)))))

def fixed (B e : Nat) : Cmd := .seq (adds 1 e) (compute B)
def diag (B : Nat) : Cmd := .seq copy01 (compute B)
def init (p : List Instr) : Cmd :=
  .seq pow2 (.seq (adds 3 (Interpreter.code p)) (.add 4))

variable {a b i p f w n q r t : Nat}

theorem counted (j : Reg) (s : Nat → Store) (step : ∀ l, Eval (.add j) (s l) (s (l+1)))
    (m k : Nat) : Eval (adds j k) (s m) (s (m+k)) := by
  induction k generalizing m with
  | zero => exact .skip
  | succ k ih =>
    rw [show m+(k+1) = m+1+k by omega]
    exact .seq (step m) (ih (m+1))

theorem move05_ok :
    Eval move05 (frame a b i p f w n q r t)
      (frame 0 b i p f (w+a) n q r t) := by
  unfold move05
  refine transfer 0 (.add 5)
    (fun l z => frame l b i p f z n q r t) (fun _ _ => rfl) ?_ a w
  intro l z
  rw [write0]
  exact add (by rw [write5]; rfl)

theorem move50_ok :
    Eval (.loop 5 (.add 0)) (frame a b i p f w n q r t)
      (frame (a+w) b i p f 0 n q r t) := by
  refine transfer 5 (.add 0)
    (fun l z => frame z b i p f l n q r t) (fun _ _ => rfl) ?_ w a
  intro l z
  rw [write5]
  exact add (by rw [write0]; rfl)

theorem copy01_ok :
    Eval copy01 (frame a 0 i p f 0 n q r t)
      (frame a a i p f 0 n q r t) := by
  have h := transfer 0 (.seq (.add 1) (.add 5))
    (fun l z => frame l z i p f z n q r t) (fun _ _ => rfl)
    (by
      intro l z
      rw [write0]
      refine .seq .add ?_
      rw [write1]
      exact add (by rw [write5]; rfl)) a 0
  rw [Nat.zero_add] at h
  refine .seq h ?_
  simpa only [Nat.zero_add,move] using (move50_ok (a:=0) (b:=a) (i:=i)
    (p:=p) (f:=f) (w:=a) (n:=n) (q:=q) (r:=r) (t:=t))

theorem scale0_ok (k : Nat) :
    Eval (scale0 k) (frame a b 0 p f 0 n q r t)
      (frame (a*k) b 0 p f 0 n q r t) := by
  refine .seq move05_ok ?_
  rw [Nat.zero_add]
  have h := transfer 5 (adds 0 k) (fun l z => frame (z*k) b 0 p f l n q r t)
    (fun _ _ => rfl) (by
      intro l z
      rw [write5, Nat.succ_mul]
      exact counted 0 (fun u => frame u b 0 p f l n q r t)
        (fun _ => add (by rw [write0]; rfl)) _ _) a 0
  simpa only [Nat.zero_add,Nat.zero_mul] using h

theorem loop_scale1 (k x : Nat) :
    Eval (.loop 1 (scale0 k)) (frame a x 0 p f 0 0 q r t)
      (frame (a*k^x) 0 0 p f 0 0 q r t) := by
  have h := transfer 1 (scale0 k) (fun l z => frame (a*k^z) l 0 p f 0 0 q r t)
    (fun _ _ => rfl) (by
      intro l z
      rw [write1, Nat.pow_succ, ← Nat.mul_assoc]
      exact scale0_ok _) x 0
  simpa only [Nat.zero_add,Nat.pow_zero,Nat.mul_one] using h

theorem pow2_ok :
    Eval pow2 (frame a b 0 p f 0 0 q r t)
      (frame (2^a) b 0 p f 0 0 q r t) := by
  have h := transfer 0 (.add 6) (fun l z => frame l b 0 p f 0 z q r t)
    (fun _ _ => rfl) (by
      intro l z
      rw [write0]
      exact add (by rw [write6]; rfl)) a 0
  rw [Nat.zero_add] at h
  refine .seq h (.seq .add ?_)
  rw [write0]
  have u := transfer 6 (scale0 2) (fun l z => frame (2^z) b 0 p f 0 l q r t)
    (fun _ _ => rfl) (by
      intro l z
      rw [write6,Nat.pow_succ]
      exact scale0_ok _) a 0
  rw [Nat.zero_add] at u
  exact u

theorem compute_ok (B e n : Nat) :
    Eval (compute B) (frame n e 0 0 0 0 0 0 0 0) (single (height B e n)) := by
  refine .seq pow2_ok (.seq pow2_ok (.seq (loop_scale1 _ _)
    (.seq (scale0_ok _) (.seq pow2_ok ?_))))
  unfold height single
  rw [← Nat.mul_assoc (2^(2^n)) _ 11, Nat.mul_comm B _]
  exact scale0_ok _

theorem fixed_ok (B e n : Nat) :
    Eval (fixed B e) (single n) (single (height B e n)) := by
  have h := counted 1 (fun l => frame n l 0 0 0 0 0 0 0 0)
    (fun _ => add (by rw [write1]; rfl)) 0 e
  rw [Nat.zero_add] at h
  exact .seq h (compute_ok _ _ _)

theorem diag_ok (B n : Nat) :
    Eval (diag B) (single n) (single (height B n n)) :=
  .seq copy01_ok (compute_ok _ _ _)

theorem init_ok (p : List Instr) (n : Nat) :
    Eval (init p) (single n) (Interpreter.state p ⟨0,2^n,0⟩ 1) := by
  have h := counted 3 (fun l => frame (2^n) 0 0 l 0 0 0 0 0 0)
    (fun _ => add (by rw [write3]; rfl)) 0 (Interpreter.code p)
  rw [Nat.zero_add] at h
  exact .seq pow2_ok (.seq h (add (by rw [write4]; rfl)))

end FrontierResearch.PreludeCode
