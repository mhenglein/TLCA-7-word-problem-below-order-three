import FrontierResearch.Hardness
import FrontierResearch.FirstReturn
import FrontierResearch.Checkpoint

/-! One fixed interpreter for orbit meetings of every total CM2 function.
The program for the function is a field of the starting configuration. -/
namespace FrontierResearch.UniversalOrbit
open Machine ReductionSource Block Virtual Registers Frame Interpreter
open Hardness Universal
open Assembler (mark)

/-- It is enough to identify the first return. Internal computations may
take different numbers of instructions on every pass. -/
structure Realizes (p : List Instr) (z : Nat → Config) (f : Nat → Nat) : Prop where
  entry : ∀ x, (z x).pc = 0
  injective : ∀ {x y}, z x = z y → x = y
  first : ∀ x, ∃ k, 0 < k ∧ run p (z x) k = z (f x) ∧
    ∀ j, 0 < j → j < k → (run p (z x) j).pc ≠ 0

variable {p : List Instr} {z : Nat → Config} {f : Nat → Nat}

theorem initial (h : Realizes p z f) (x) : run p (z x) 0 = z x := by
  rw [run, normalize, clip, Nat.min_eq_left (by rw [h.entry]; omega)]

theorem visits (h : Realizes p z f) (x i : Nat) :
    ∃ k, i ≤ k ∧ run p (z x) k = z (Nat.repeat f i x) := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,initial h _⟩
  | succ i ih =>
    obtain ⟨a,ha,u⟩ := ih
    obtain ⟨b,hb,v,_⟩ := h.first (Nat.repeat f i x)
    have e := Checkpoint.later (u.trans (initial h _).symm) b
    rw [Nat.zero_add,v] at e
    exact ⟨a+b, by omega, e⟩

theorem only_visits (h : Realizes p z f) (x k : Nat) (hit : (run p (z x) k).pc = 0) :
    ∃ i, run p (z x) k = z (Nat.repeat f i x) := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    by_cases zero : k = 0
    · subst k
      exact ⟨0,initial h x⟩
    obtain ⟨b,hb,v,away⟩ := h.first x
    have le : b ≤ k := Nat.le_of_not_gt (fun e => away k (by omega) e hit)
    have e := Checkpoint.later (v.trans (initial h _).symm) (k-b)
    rw [Nat.add_sub_of_le le, Nat.zero_add] at e
    rw [e] at hit ⊢
    obtain ⟨i,eq⟩ := ih (k-b) (by omega) (f x) hit
    refine ⟨i+1,eq.trans (congrArg z ?_)⟩
    clear eq
    induction i with
    | zero => rfl
    | succ i g => exact congrArg f g

theorem transfer (h : Realizes p z f) (x y) :
    Lambda.Equal (Meeting.call p (z x)) (Meeting.call p (z y)) ↔
      ∃ i j, Nat.repeat f i x = Nat.repeat f j y := by
  rw [Meeting.meet_iff]
  constructor
  · rintro ⟨a,b,e⟩
    obtain ⟨k,le,u⟩ := visits h x a
    have eq := Checkpoint.later e (k-a)
    rw [Nat.add_sub_of_le le, u] at eq
    obtain ⟨j,v⟩ := only_visits h y (b+(k-a)) (by rw [← eq, h.entry])
    exact ⟨a,j,h.injective (eq.trans v)⟩
  · rintro ⟨i,j,e⟩
    obtain ⟨a,_,u⟩ := visits h x i
    obtain ⟨b,_,v⟩ := visits h y j
    exact ⟨a,b,by rw [u,v,e]⟩

/-- Run the interpreter once. A terminating source list may exit at
an arbitrary missing address. -/
theorem until_missing {s t : Config} (a : Pos p s t) (e : step p t = none) :
    Eval Universal.loop (state p s 1) (state p t 0) := by
  suffices ∀ u, Eval Universal.loop (state p t 1) u →
      Eval Universal.loop (state p s 1) u by
    apply this
    have q := body_ok p t
    rw [e] at q
    exact .more (Nat.zero_lt_succ _) (by rw [consume]; exact q) (.stop rfl)
  clear e
  induction a with
  | @single s t a =>
    intro u k
    have q := body_ok p s
    rw [a] at q
    exact .more (Nat.zero_lt_succ _) (by rw [consume]; exact q) k
  | trans _ _ l r => exact fun u k => l u (r u k)

def cycle : Cmd := .seq Universal.loop (.seq (clear 2) (.add 4))

def ready (p : List Instr) (x : Nat) := state p (unary x) 1

theorem cycle_ok {x y : Nat} (a : Pos p (unary x) ⟨p.length,2^y,0⟩) :
    Eval cycle (ready p x) (ready p y) := by
  refine .seq (until_missing a (by simp [step])) ?_
  unfold ready state unary
  refine .seq clear2 ?_
  exact Frame.add (by rw [write4]; rfl)

def entry (p : List Instr) (x : Nat) := mark 0 (ready p x)

theorem separated {x y : Nat} (e : entry p x = entry p y) : x = y := by
  have h := congrArg Config.a e
  change pack (state p (unary x) 1) = pack (state p (unary y) 1) at h
  rw [pack_state, pack_state] at h
  have pos : 0 < 7 ^ Interpreter.code p * 11 := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have two : 1 < 2 := by decide
  exact (Nat.pow_right_inj two).mp ((Nat.pow_right_inj two).mp (Nat.mul_right_cancel pos h))

/-- The program being interpreted enters only through the height. -/
def scale (u : List Instr) := base u * padding (GateCompiler.limit (table u))

def choose (u p : List Instr) := PreludeCode.height (scale u) (Interpreter.code p)

theorem effective (u p : List Instr) : Computes (choose u p) :=
  arithmetic (PreludeCode.fixed_ok _ _)

theorem choose_eq (u p : List Instr) (x : Nat) :
    start u (entry p x) (GateCompiler.limit (table u)) = choose u p x := by
  simp [entry, ready, mark, pack_state, start, normalize, clip,
    encode, Machine.code, choose, scale, PreludeCode.height]

def sequence (u : List Instr) := ReductionOrbit.word (table u)

theorem letters (u : List Instr) (n : Nat) :
    ReductionOrbit.alphabet (table u) (sequence u n) := ReductionOrbit.word_letters _ _

theorem embed {u : List Instr} (h : Realizes u (entry p) f) (x y : Nat) :
    Lambda.Equal (sequence u (choose u p x)) (sequence u (choose u p y)) ↔
      ∃ i j, Nat.repeat f i x = Nat.repeat f j y := by
  rw [← choose_eq, ← choose_eq]
  exact transfer h _ _

/-- Controls use actual transformations, including a many-to-one map. -/
theorem identity : Computes (fun x => x) :=
  arithmetic (c:=.skip) (fun _ => .skip)

theorem constant : Computes (fun _ => 0) := by
  apply arithmetic (c:=.loop 0 .skip)
  intro x
  induction x with
  | zero => exact .stop rfl
  | succ x ih =>
    refine .more (Nat.zero_lt_succ _) ?_ ih
    unfold PreludeCode.single
    rw [write0]
    exact .skip

def machine := FirstReturn.program cycle

theorem realizes (h : ∀ x, Pos p (unary x) ⟨p.length,2^(f x),0⟩) :
    Realizes machine (entry p) f :=
  ⟨fun _ => rfl, separated, fun x => FirstReturn.first (cycle_ok (h x))⟩

theorem universal (hf : Computes f) :
    ∃ g, Computes g ∧ ∀ x y,
      Lambda.Equal (sequence machine (g x)) (sequence machine (g y)) ↔
      ∃ i j, Nat.repeat f i x = Nat.repeat f j y := by
  obtain ⟨p,h⟩ := hf
  exact ⟨choose machine p, effective _ _, embed (realizes h)⟩

theorem distinct :
    ∃ g, Computes g ∧ ¬ Lambda.Equal (sequence machine (g 0)) (sequence machine (g 1)) := by
  obtain ⟨g,h,e⟩ := universal identity
  have stays (n i : Nat) : Nat.repeat (fun x => x) i n = n := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  refine ⟨g,h,fun q => ?_⟩
  obtain ⟨i,j,b⟩ := (e 0 1).mp q
  rw [stays,stays] at b
  cases b

theorem coalesce :
    ∃ g, Computes g ∧ ∀ x y,
      Lambda.Equal (sequence machine (g x)) (sequence machine (g y)) := by
  obtain ⟨g,h,e⟩ := universal constant
  exact ⟨g,h,fun x y => (e x y).mpr ⟨1,1,rfl⟩⟩

end FrontierResearch.UniversalOrbit
