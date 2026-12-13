import FrontierResearch.Interpreter

/-! Command-level arithmetic used by the source-to-fixed-height map.

The commands below are deliberately small.  They are evaluations in the
virtual register language, whose later compilation is independent of these
arithmetic identities. -/
namespace FrontierResearch.PreludeCode
open Frame Registers Virtual Machine Interpreter

def single (n : Nat) : Store := frame n 0 0 0 0 0 0 0 0 0

def height (B e n : Nat) : Nat :=
  B * 2 ^ (2 ^ (2 ^ n) * (7 ^ e * 11))

def adds0 : Nat → Cmd
  | 0 => .skip
  | k+1 => .seq (.add 0) (adds0 k)

def adds1 : Nat → Cmd
  | 0 => .skip
  | k+1 => .seq (.add 1) (adds1 k)

def adds3 : Nat → Cmd
  | 0 => .skip
  | k+1 => .seq (.add 3) (adds3 k)

def adds4 : Nat → Cmd
  | 0 => .skip
  | k+1 => .seq (.add 4) (adds4 k)

def move05 : Cmd := .loop 0 (.add 5)
def move06 : Cmd := .loop 0 (.add 6)
def move01 : Cmd := .loop 0 (.add 1)
def copy01 : Cmd :=
  .seq (.loop 0 (.seq (.add 1) (.add 5))) (.loop 5 (.add 0))

def scale0 (k : Nat) : Cmd :=
  .seq move05 (.loop 5 (adds0 k))

def pow2 : Cmd :=
  .seq move06 (.seq (adds0 1) (.loop 6 (scale0 2)))

def mul7 : Nat → Cmd
  | 0 => .skip
  | e+1 => .seq (scale0 7) (mul7 e)

def fixed (B e : Nat) : Cmd :=
  .seq pow2 (.seq pow2
    (.seq (mul7 e) (.seq (scale0 11) (.seq pow2 (scale0 B)))))

def diag (B : Nat) : Cmd :=
  .seq copy01
    (.seq pow2
      (.seq pow2
        (.seq (.loop 1 (scale0 7))
          (.seq (scale0 11)
            (.seq pow2 (scale0 B))))))

def init (p : List Instr) : Cmd :=
  .seq pow2 (.seq (adds3 (code p)) (adds4 1))

private theorem put_same {s : Store} {r : Reg} {x y : Nat} :
    put (put s r x) r y = put s r y := by
  funext i
  by_cases h : i = r <;> simp [put, h]

private theorem adds0_ok (k : Nat) :
    Eval (adds0 k) (frame a b i p f w n q r t)
      (frame (a+k) b i p f w n q r t) := by
  induction k generalizing a with
  | zero => simp [adds0]; exact .skip
  | succ k ih =>
    refine .seq (t := frame (a+1) b i p f w n q r t) ?_ ?_
    · simpa [write0, frame] using
        (Eval.add : Eval (.add 0) (frame a b i p f w n q r t)
          (put (frame a b i p f w n q r t) 0
            ((frame a b i p f w n q r t) 0 + 1)))
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (a := a+1))

private theorem adds1_ok (k : Nat) :
    Eval (adds1 k) (frame a b i p f w n q r t)
      (frame a (b+k) i p f w n q r t) := by
  induction k generalizing b with
  | zero => simp [adds1]; exact .skip
  | succ k ih =>
    refine .seq (t := frame a (b+1) i p f w n q r t) ?_ ?_
    · simpa [write1, frame] using
        (Eval.add : Eval (.add 1) (frame a b i p f w n q r t)
          (put (frame a b i p f w n q r t) 1
            ((frame a b i p f w n q r t) 1 + 1)))
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (b := b+1))

private theorem adds3_ok (k : Nat) :
    Eval (adds3 k) (frame a b i p f w n q r t)
      (frame a b i (p+k) f w n q r t) := by
  induction k generalizing p with
  | zero => simp [adds3]; exact .skip
  | succ k ih =>
    refine .seq (t := frame a b i (p+1) f w n q r t) ?_ ?_
    · have hp : (frame a b i p f w n q r t) (3 : Reg) = p := by rfl
      simpa [write3, hp] using
        (Eval.add : Eval (.add 3) (frame a b i p f w n q r t)
          (put (frame a b i p f w n q r t) 3
            ((frame a b i p f w n q r t) 3 + 1)))
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (p := p+1))

private theorem adds4_ok (k : Nat) :
    Eval (adds4 k) (frame a b i p f w n q r t)
      (frame a b i p (f+k) w n q r t) := by
  induction k generalizing f with
  | zero => simp [adds4]; exact .skip
  | succ k ih =>
    refine .seq (t := frame a b i p (f+1) w n q r t) ?_ ?_
    · have hf : (frame a b i p f w n q r t) (4 : Reg) = f := by rfl
      simpa [write4, hf] using
        (Eval.add : Eval (.add 4) (frame a b i p f w n q r t)
          (put (frame a b i p f w n q r t) 4
            ((frame a b i p f w n q r t) 4 + 1)))
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (f := f+1))

theorem move05_ok :
    Eval move05 (frame a b i p f w n q r t)
      (frame 0 b i p f (w+a) n q r t) := by
  unfold move05
  refine transfer 0 (.add 5)
    (fun l z => frame l b i p f z n q r t) (fun _ _ => rfl) ?_ a w
  intro l z
  rw [write0]
  exact add (by rw [write5]; rfl)

private theorem move06_ok :
    Eval move06 (frame a b i p f w n q r t)
      (frame 0 b i p f w (n+a) q r t) := by
  unfold move06
  refine transfer 0 (.add 6)
    (fun l z => frame l b i p f w z q r t) (fun _ _ => rfl) ?_ a n
  intro l z
  rw [write0]
  exact add (by rw [write6]; rfl)

private theorem move01_ok :
    Eval move01 (frame a b i p f w n q r t)
      (frame 0 (b+a) i p f w n q r t) := by
  unfold move01
  refine transfer 0 (.add 1)
    (fun l z => frame l z i p f w n q r t) (fun _ _ => rfl) ?_ a b
  intro l z
  rw [write0]
  exact add (by rw [write1]; rfl)

private theorem copy01_first (x : Nat) :
    Eval (.loop 0 (.seq (.add 1) (.add 5)))
      (frame (x+1) b i p f w n q r t)
      (frame 0 (b+x+1) i p f (w+x+1) n q r t) := by
  induction x generalizing b w with
  | zero =>
    refine .more (t := frame 0 (b+1) i p f (w+1) n q r t)
      (Nat.zero_lt_succ _) ?_ (.stop rfl)
    refine .seq (t := frame 0 (b+1) i p f w n q r t) ?_ ?_
    · simpa [write1, frame] using
        (Eval.add : Eval (.add 1) (frame 0 b i p f w n q r t)
          (put (frame 0 b i p f w n q r t) 1
            ((frame 0 b i p f w n q r t) 1 + 1)))
    · have hw : (frame 0 (b+1) i p f w n q r t) (5 : Reg) = w := by rfl
      simpa [write5, hw] using
        (Eval.add : Eval (.add 5) (frame 0 (b+1) i p f w n q r t)
          (put (frame 0 (b+1) i p f w n q r t) 5
            ((frame 0 (b+1) i p f w n q r t) 5 + 1)))
  | succ x ih =>
    have hs0 : put (frame (x+1+1) b i p f w n q r t) 0
        ((frame (x+1+1) b i p f w n q r t) 0 - 1) =
        frame (x+1) b i p f w n q r t := by
      rw [write0]
      congr 1
    refine .more (t := frame (x+1) (b+1) i p f (w+1) n q r t)
      (Nat.zero_lt_succ _) ?_ ?_
    · rw [hs0]
      refine .seq (t := frame (x+1) (b+1) i p f w n q r t) ?_ ?_
      · simpa [write1, frame] using
          (Eval.add : Eval (.add 1) (frame (x+1) b i p f w n q r t)
            (put (frame (x+1) b i p f w n q r t) 1
              ((frame (x+1) b i p f w n q r t) 1 + 1)))
      · have hw : (frame (x+1) (b+1) i p f w n q r t) (5 : Reg) = w := by rfl
        simpa [write5, hw] using
          (Eval.add : Eval (.add 5) (frame (x+1) (b+1) i p f w n q r t)
            (put (frame (x+1) (b+1) i p f w n q r t) 5
              ((frame (x+1) (b+1) i p f w n q r t) 5 + 1)))
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (b:=b+1) (w:=w+1))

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
  induction a with
  | zero =>
    unfold copy01
    refine .seq (t := frame 0 0 i p f 0 n q r t) (.stop rfl) (.stop rfl)
  | succ a ih =>
    unfold copy01
    refine .seq (copy01_first (i:=i) (p:=p) (f:=f) (n:=n) (q:=q) (r:=r) (t:=t)
      (b:=0) (w:=0) a) ?_
    simpa [Nat.zero_add] using
      (move50_ok (a:=0) (b:=a+1) (i:=i) (p:=p) (f:=f)
        (w:=a+1) (n:=n) (q:=q) (r:=r) (t:=t))

private theorem loop_add0 (k x : Nat) :
    Eval (.loop 5 (adds0 k)) (frame a b i p f x n q r t)
      (frame (a+k*x) b i p f 0 n q r t) := by
  induction x generalizing a with
  | zero =>
    have h : (frame a b i p f 0 n q r t) (5 : Reg) = 0 := by rfl
    exact .stop h
  | succ x ih =>
    refine .more (t := frame (a+k) b i p f x n q r t)
      (Nat.zero_lt_succ _) ?_ ?_
    · have hx : (frame a b i p f (x+1) n q r t) (5 : Reg) = x+1 := by rfl
      have hs : put (frame a b i p f (x+1) n q r t) 5
          ((frame a b i p f (x+1) n q r t) 5 - 1) =
          frame a b i p f x n q r t := by
        rw [write5, hx]
        congr 1
      rw [hs]
      exact adds0_ok k
    · simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (ih (a := a+k))

theorem scale0_ok (k : Nat) :
    Eval (scale0 k) (frame a b 0 p f 0 n q r t)
      (frame (a*k) b 0 p f 0 n q r t) := by
  unfold scale0
  refine .seq move05_ok ?_
  simpa [Nat.zero_add, Nat.mul_comm] using (loop_add0 (a:=0) (b:=b) (x:=a) (k:=k)
    (i:=0) (p:=p) (f:=f) (n:=n) (q:=q) (r:=r) (t:=t))

private theorem loop_scale0 (k x : Nat) :
    Eval (.loop 6 (scale0 k)) (frame a b 0 p f 0 x q r t)
      (frame (a*k^x) b 0 p f 0 0 q r t) := by
  induction x generalizing a with
  | zero =>
    have h : (frame a b 0 p f 0 0 q r t) (6 : Reg) = 0 := by rfl
    have hs : Eval (.loop 6 (scale0 k))
        (frame a b 0 p f 0 0 q r t)
        (frame a b 0 p f 0 0 q r t) := .stop h
    simpa [Nat.pow_zero] using hs
  | succ x ih =>
    refine .more (t := frame (a*k) b 0 p f 0 x q r t)
      (Nat.zero_lt_succ _) ?_ ?_
    · have hx : (frame a b 0 p f 0 (x+1) q r t) (6 : Reg) = x+1 := by rfl
      have hs : put (frame a b 0 p f 0 (x+1) q r t) 6
          ((frame a b 0 p f 0 (x+1) q r t) 6 - 1) =
          frame a b 0 p f 0 x q r t := by
        rw [write6, hx]
        congr 1
      rw [hs]
      exact scale0_ok k
    · simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        (ih (a := a*k))

theorem loop_scale1 (k x : Nat) :
    Eval (.loop 1 (scale0 k)) (frame a x 0 p f 0 0 q r t)
      (frame (a*k^x) 0 0 p f 0 0 q r t) := by
  induction x generalizing a with
  | zero =>
    have h : (frame a 0 0 p f 0 0 q r t) (1 : Reg) = 0 := by rfl
    have hs : Eval (.loop 1 (scale0 k))
        (frame a 0 0 p f 0 0 q r t)
        (frame a 0 0 p f 0 0 q r t) := .stop h
    simpa [Nat.pow_zero] using hs
  | succ x ih =>
    refine .more (t := frame (a*k) x 0 p f 0 0 q r t)
      (Nat.zero_lt_succ _) ?_ ?_
    · have hx : (frame a (x+1) 0 p f 0 0 q r t) (1 : Reg) = x+1 := by rfl
      have hs : put (frame a (x+1) 0 p f 0 0 q r t) 1
          ((frame a (x+1) 0 p f 0 0 q r t) 1 - 1) =
          frame a x 0 p f 0 0 q r t := by
        rw [write1, hx]
        congr 1
      rw [hs]
      exact scale0_ok k
    · simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        (ih (a := a*k))

theorem pow2_ok :
    Eval pow2 (frame a b 0 p f 0 0 q r t)
      (frame (2^a) b 0 p f 0 0 q r t) := by
  unfold pow2
  refine .seq move06_ok ?_
  refine .seq (adds0_ok 1) ?_
  simpa [Nat.one_mul] using (loop_scale0 (a:=1) (b:=b) (k:=2) (x:=a)
    (p:=p) (f:=f) (q:=q) (r:=r) (t:=t))

private theorem mul7_ok (e : Nat) :
    Eval (mul7 e) (frame a b 0 p f 0 n q r t)
      (frame (a*7^e) b 0 p f 0 n q r t) := by
  induction e generalizing a with
  | zero =>
    simpa [mul7, Nat.pow_zero] using
      (.skip : Eval .skip (frame a b 0 p f 0 n q r t)
        (frame a b 0 p f 0 n q r t))
  | succ e ih =>
    simp only [mul7]
    refine .seq (scale0_ok 7) ?_
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (ih (a := a*7))

theorem fixed_ok (B e n : Nat) :
    Eval (fixed B e) (single n) (single (height B e n)) := by
  unfold fixed single height
  refine .seq (t := frame (2^n) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact pow2_ok (a:=n) (b:=0) (p:=0) (f:=0) (q:=0) (r:=0) (t:=0)
  refine .seq (t := frame (2^(2^n)) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact pow2_ok (a:=2^n) (b:=0) (p:=0) (f:=0) (q:=0) (r:=0) (t:=0)
  refine .seq (t := frame ((2^(2^n))*7^e) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact mul7_ok (a:=2^(2^n)) (b:=0) (p:=0) (f:=0) (n:=0)
      (q:=0) (r:=0) (t:=0) e
  refine .seq (t := frame ((2^(2^n)*7^e)*11) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact scale0_ok (a:=2^(2^n)*7^e) (b:=0) (p:=0) (f:=0) (n:=0)
      (q:=0) (r:=0) (t:=0) 11
  refine .seq (t := frame (2^((2^(2^n)*7^e)*11)) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact pow2_ok (a:=(2^(2^n)*7^e)*11) (b:=0) (p:=0) (f:=0)
      (q:=0) (r:=0) (t:=0)
  · have hs := scale0_ok (a:=2^((2^(2^n)*7^e)*11)) (b:=0) (p:=0) (f:=0)
        (n:=0) (q:=0) (r:=0) (t:=0) B
    have harg : (2^(2^n)*7^e)*11 = 2^(2^n)*(7^e*11) := by
      simp [Nat.mul_assoc]
    have hmul : 2 ^ ((2^(2^n)*7^e)*11) * B =
        B * 2 ^ (2 ^ (2 ^ n) * (7 ^ e * 11)) := by
      calc
        _ = B * 2 ^ ((2^(2^n)*7^e)*11) := Nat.mul_comm _ _
        _ = _ := by rw [harg]
    rw [hmul] at hs
    exact hs

theorem diag_ok (B n : Nat) :
    Eval (diag B) (single n) (single (height B n n)) := by
  unfold diag single height
  refine .seq (t := frame n n 0 0 0 0 0 0 0 0) ?_ ?_
  · exact copy01_ok (a:=n) (i:=0) (p:=0) (f:=0) (n:=0) (q:=0) (r:=0) (t:=0)
  refine .seq (t := frame (2^n) n 0 0 0 0 0 0 0 0) ?_ ?_
  · exact pow2_ok (a:=n) (b:=n) (p:=0) (f:=0) (q:=0) (r:=0) (t:=0)
  refine .seq (t := frame (2^(2^n)) n 0 0 0 0 0 0 0 0) ?_ ?_
  · exact pow2_ok (a:=2^n) (b:=n) (p:=0) (f:=0) (q:=0) (r:=0) (t:=0)
  refine .seq (t := frame (2^(2^n)*7^n) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact loop_scale1 (a:=2^(2^n)) (k:=7) (x:=n)
      (p:=0) (q:=0) (r:=0) (t:=0)
  refine .seq (t := frame ((2^(2^n)*7^n)*11) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact scale0_ok (a:=2^(2^n)*7^n) (b:=0) (p:=0) (f:=0) (n:=0)
      (q:=0) (r:=0) (t:=0) 11
  refine .seq (t := frame (2^((2^(2^n)*7^n)*11)) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact pow2_ok (a:=(2^(2^n)*7^n)*11) (b:=0) (p:=0) (f:=0)
      (q:=0) (r:=0) (t:=0)
  · have hs := scale0_ok (a:=2^((2^(2^n)*7^n)*11)) (b:=0) (p:=0) (f:=0)
        (n:=0) (q:=0) (r:=0) (t:=0) B
    have harg : (2^(2^n)*7^n)*11 = 2^(2^n)*(7^n*11) := by
      simp [Nat.mul_assoc]
    have hmul : 2 ^ ((2^(2^n)*7^n)*11) * B =
        B * 2 ^ (2 ^ (2 ^ n) * (7 ^ n * 11)) := by
      calc
        _ = B * 2 ^ ((2^(2^n)*7^n)*11) := Nat.mul_comm _ _
        _ = _ := by rw [harg]
    rw [hmul] at hs
    exact hs

theorem init_ok (p : List Instr) (n : Nat) :
    Eval (init p) (single n) (Interpreter.state p ⟨0,2^n,0⟩ 1) := by
  unfold init single Interpreter.state
  refine .seq (t := frame (2^n) 0 0 0 0 0 0 0 0 0) ?_ ?_
  · exact pow2_ok (a:=n) (b:=0) (p:=0) (f:=0) (q:=0) (r:=0) (t:=0)
  refine .seq (t := frame (2^n) 0 0 (Interpreter.code p) 0 0 0 0 0 0) ?_ ?_
  · simpa [Nat.zero_add] using
      (adds3_ok (a:=2^n) (b:=0) (i:=0) (p:=0) (f:=0)
        (w:=0) (n:=0) (q:=0) (r:=0) (t:=0) (Interpreter.code p))
  · simpa using (adds4_ok (a:=2^n) (b:=0) (i:=0) (p:=Interpreter.code p)
      (f:=0) (w:=0) (n:=0) (q:=0) (r:=0) (t:=0) 1)

end FrontierResearch.PreludeCode
