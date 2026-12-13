import FrontierResearch.Ceer

/-! Simulate a fixed source list for at most t lookups. A missing address
consumes the remaining budget and raises flag 7. -/
namespace FrontierResearch.Budget
open Machine ReductionSource Frame Virtual PreludeCode Ceer

variable {x t y k a b i : Nat}

/-- This is the source step after instruction lookup. -/
def effect (pc a b : Nat) : Option Instr → Option Config
  | none => none
  | some .incA => some ⟨pc+1,a+1,b⟩
  | some .incB => some ⟨pc+1,a,b+1⟩
  | some (.decA j) =>
    match a with
    | 0 => some ⟨pc+1,0,b⟩
    | a+1 => some ⟨j,a,b⟩
  | some (.decB j) =>
    match b with
    | 0 => some ⟨pc+1,a,0⟩
    | b+1 => some ⟨j,a,b⟩

def live (x t y k : Nat) (s : Config) :=
  frame s.a s.b s.pc x t 0 0 0 y k

def result (x t y k a b : Nat) : Option Config → Registers.Store
  | none => frame a b 0 x t 0 0 1 y 0
  | some u => live x t y k u

def instr (pc : Nat) : Instr → Cmd
  | .incA => .seq (.add 0) (adds 2 (pc+1))
  | .incB => .seq (.add 1) (adds 2 (pc+1))
  | .decA j => .test 0 (adds 2 (pc+1)) (adds 2 j)
  | .decB j => .test 1 (adds 2 (pc+1)) (adds 2 j)

def lookup : List Instr → Nat → Cmd
  | [], _ => .seq (clear 2) (.seq (clear 9) (.add 7))
  | u :: us, pc => .test 2 (instr pc u) (lookup us (pc+1))

theorem address (j : Nat) : Eval (adds 2 j)
    (frame a b 0 x t 0 0 0 y k) (frame a b j x t 0 0 0 y k) := by
  have h := counted 2 (fun n => frame a b n x t 0 0 0 y k)
    (fun _ => add (by rw [write2]; rfl)) 0 j
  rwa [Nat.zero_add] at h

theorem instr_ok (u : Instr) (pc : Nat) :
    Eval (instr pc u) (frame a b 0 x t 0 0 0 y k)
      (result x t y k a b (effect pc a b (some u))) := by
  cases u with
  | incA =>
    refine .seq .add ?_
    rw [write0]
    exact address _
  | incB =>
    refine .seq .add ?_
    rw [write1]
    exact address _
  | decA j =>
    cases a with
    | zero => exact .zero rfl (address _)
    | succ a =>
      refine .pos (Nat.zero_lt_succ _) ?_
      rw [write0]
      exact address _
  | decB j =>
    cases b with
    | zero => exact .zero rfl (address _)
    | succ b =>
      refine .pos (Nat.zero_lt_succ _) ?_
      rw [write1]
      exact address _

theorem expire :
    Eval (clear 9) (frame a b 0 x t 0 0 0 y k) (frame a b 0 x t 0 0 0 y 0) := by
  refine transfer 9 .skip (fun l _ => frame a b 0 x t 0 0 0 y l)
    (fun _ _ => rfl) ?_ k 0
  intro l z
  rw [write9]
  exact .skip

theorem lookup_ok (p : List Instr) (pc i : Nat) :
    Eval (lookup p pc) (frame a b i x t 0 0 0 y k)
      (result x t y k a b (effect (pc+i) a b p[i]?)) := by
  induction p generalizing pc i with
  | nil =>
    simp only [List.getElem?_nil, effect, result]
    exact .seq clear2 (.seq expire (add (by rw [write7]; rfl)))
  | cons u us ih =>
    cases i with
    | zero => exact .zero rfl (instr_ok u pc)
    | succ i =>
      refine .pos (Nat.zero_lt_succ _) ?_
      rw [write2,show pc+(i+1) = pc+1+i by omega]
      exact ih (pc+1) i

theorem step_ok (p : List Instr) (s : Config) :
    Eval (lookup p 0) (live x t y k s) (result x t y k s.a s.b (step p s)) := by
  have e : step p s = effect s.pc s.a s.b p[s.pc]? := by
    unfold step
    cases p[s.pc]? with
    | none => rfl
    | some u => cases u <;> rfl
  rw [e]
  simpa only [live,Nat.zero_add] using
    (lookup_ok (a:=s.a) (b:=s.b) (x:=x) (t:=t) (y:=y) (k:=k) p 0 s.pc)

def simulate (p : List Instr) : Cmd := .loop 9 (lookup p 0)

theorem simulate_ok (p : List Instr) (k : Nat) (s : Config) :
    ∃ a b i, Eval (simulate p) (live x t y k s)
      (frame a b i x t 0 0 (accepts p k s).toNat y 0) := by
  induction k generalizing s with
  | zero => exact ⟨s.a,s.b,s.pc,.stop rfl⟩
  | succ k ih =>
    have q := step_ok (x:=x) (t:=t) (y:=y) (k:=k) p s
    rw [accepts]
    cases e : step p s with
    | none =>
      rw [e] at q
      refine ⟨s.a,s.b,0,.more (Nat.zero_lt_succ _) ?_ (.stop rfl)⟩
      unfold live
      rw [write9]
      exact q
    | some u =>
      rw [e] at q
      obtain ⟨a,b,i,v⟩ := ih u
      refine ⟨a,b,i,.more (Nat.zero_lt_succ _) ?_ v⟩
      unfold live
      rw [write9]
      exact q

def reset : Cmd := .seq (clear 0) (.seq (clear 1) (clear 2))

theorem reset_ok (f : Nat) : Eval reset (frame a b i x t 0 0 f y 0)
    (frame 0 0 0 x t 0 0 f y 0) := by
  refine .seq (t:=frame 0 b i x t 0 0 f y 0) ?_
    (.seq (t:=frame 0 0 i x t 0 0 f y 0) ?_ clear2)
  · refine transfer 0 .skip (fun l _ => frame l b i x t 0 0 f y 0) (fun _ _ => rfl) ?_ a 0
    intro l z
    rw [write0]
    exact .skip
  · refine transfer 1 .skip (fun l _ => frame 0 l i x t 0 0 f y 0) (fun _ _ => rfl) ?_ b 0
    intro l z
    rw [write1]
    exact .skip

def check (p : List Instr) := Cmd.seq (simulate p) reset

theorem check_ok (p : List Instr) (s : Config) :
    Eval (check p) (live x t y k s)
      (frame 0 0 0 x t 0 0 (accepts p k s).toNat y 0) := by
  obtain ⟨_,_,_,h⟩ := simulate_ok (x:=x) (t:=t) (y:=y) p k s
  exact .seq h (reset_ok _)

end FrontierResearch.Budget
