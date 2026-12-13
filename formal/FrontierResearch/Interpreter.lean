import FrontierResearch.Decoder
import FrontierResearch.ReductionSource

/-! The source list is data. Neither the decoder nor the command tree changes
with the program, the initial address or the counters. -/
namespace FrontierResearch.Interpreter
open Virtual Registers Frame Decoder Machine ReductionSource

def opcode : Instr → Nat
  | .incA => 0
  | .incB => 1
  | .decA j => 2*(j+1)
  | .decB j => 2*(j+1)+1

def code : List Instr → Nat
  | [] => 0
  | x::xs => cell (opcode x) (code xs)

def readCode : Option Instr → Nat
  | none => 0
  | some x => opcode x + 1

def fetch : Cmd :=
  .seq (.loop 4 (.seq peel (clear 6))) (.seq peel (clear 5))

variable {a b i p n j : Nat}

theorem fetch_ok (xs : List Instr) (k : Nat) :
    Eval fetch (frame a b i p k (code xs) 0 0 0 0)
      (frame a b i p 0 0 (readCode xs[k]?) 0 0 0) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact .seq (.stop rfl) (.seq empty clear5)
    | cons x xs => exact .seq (.stop rfl) (.seq (peel_ok (opcode x)) clear5)
  | succ k ih =>
    cases xs with
    | nil =>
      have h := ih []
      cases h with
      | seq s t =>
        refine .seq (.more (Nat.zero_lt_succ _) ?_ s) t
        rw [write4]
        exact .seq empty clear6
    | cons x xs =>
      have h := ih xs
      cases h with
      | seq s t =>
        refine .seq (.more (Nat.zero_lt_succ _) ?_ s) t
        rw [write4]
        exact .seq (peel_ok (opcode x)) clear6

def act (r : Reg) : Cmd :=
  .test 5 (.seq (.add r) (.add 2))
    (.test r (.seq (clear 5) (.add 2)) (.seq (clear 2) (move 5 2)))

def choose : Cmd := .test 8 (act 0) (act 1)

def dispatch : Cmd :=
  .test 6 .skip (.seq (.add 4) (.seq (move 6 5) (.seq half choose)))

/-- A complete simulated step, invoked after the outer guard has been consumed. -/
def body : Cmd :=
  .seq (copy 3 5) (.seq (copy 2 4) (.seq fetch dispatch))

def state (xs : List Instr) (s : Config) (flag : Nat) : Store :=
  frame s.a s.b s.pc (code xs) flag 0 0 0 0 0

theorem select {r : Nat} {out : Store} (hr : r ≤ 1)
    (h : Eval choose (frame a b i p 1 n 0 0 r 0) out) :
    Eval dispatch (frame a b i p 0 0 (2*n+r+1) 0 0 0) out := by
  refine .pos (Nat.zero_lt_succ _) ?_
  rw [write6]
  refine .seq .add ?_
  rw [write4]
  change Eval _ (frame a b i p 1 0 (2*n+r) 0 0 0) _
  refine .seq move65 ?_
  rw [Nat.zero_add]
  exact .seq (half_ok hr) h

theorem jump :
    Eval (.seq (clear 2) (move 5 2)) (frame a b i p 1 j 0 0 0 0)
      (frame a b j p 1 0 0 0 0 0) := by
  refine .seq clear2 ?_
  simpa only [Nat.zero_add] using
    (move52 (a:=a) (b:=b) (i:=0) (p:=p) (f:=1) (w:=j) (n:=0) (q:=0) (r:=0) (t:=0))

theorem body_ok (xs : List Instr) (s : Config) :
    Eval body (state xs s 0) (match step xs s with
      | none => state xs s 0
      | some u => state xs u 1) := by
  obtain ⟨i,a,b⟩ := s
  refine .seq copy35 (.seq copy24 (.seq (fetch_ok xs i) ?_))
  unfold step
  dsimp only
  cases e : xs[i]? with
  | none => exact .zero rfl .skip
  | some inst =>
    cases inst with
    | incA =>
      refine select (n:=0) (r:=0) (by decide) (.zero rfl (.zero rfl (.seq .add ?_)))
      rw [write0]
      exact add (by rw [write2]; rfl)
    | incB =>
      refine select (n:=0) (r:=1) (by decide) (.pos (Nat.zero_lt_succ _) ?_)
      rw [write8]
      refine .zero rfl (.seq .add ?_)
      rw [write1]
      exact add (by rw [write2]; rfl)
    | decA j =>
      refine select (n:=j+1) (r:=0) (by decide) (.zero rfl (.pos (Nat.zero_lt_succ _) ?_))
      rw [write5]
      cases a with
      | zero =>
        refine .zero rfl (.seq clear5 ?_)
        exact add (by rw [write2]; rfl)
      | succ a =>
        refine .pos (Nat.zero_lt_succ _) ?_
        rw [write0]
        exact jump
    | decB j =>
      refine select (n:=j+1) (r:=1) (by decide) (.pos (Nat.zero_lt_succ _) ?_)
      rw [write8]
      refine .pos (Nat.zero_lt_succ _) ?_
      rw [write5]
      cases b with
      | zero =>
        refine .zero rfl (.seq clear5 ?_)
        exact add (by rw [write2]; rfl)
      | succ b =>
        refine .pos (Nat.zero_lt_succ _) ?_
        rw [write1]
        exact jump


theorem absent :
    Eval body (state [] ⟨100,3,5⟩ 0) (state [] ⟨100,3,5⟩ 0) :=
  body_ok _ _

theorem jump_out :
    Eval body (state [.decA 80] ⟨0,1,0⟩ 0) (state [.decA 80] ⟨80,0,0⟩ 1) :=
  body_ok _ _

theorem stay :
    Eval body (state [.decB 0] ⟨0,0,2⟩ 0) (state [.decB 0] ⟨0,0,1⟩ 1) :=
  body_ok _ _

theorem fall_through :
    Eval body (state [.decB 0] ⟨0,0,0⟩ 0) (state [.decB 0] ⟨1,0,0⟩ 1) :=
  body_ok _ _

end FrontierResearch.Interpreter
