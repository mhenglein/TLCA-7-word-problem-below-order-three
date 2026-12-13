import FrontierResearch.UniversalOrbit
import FrontierResearch.Raw

/-! Append the halting interpreter after the repeating one. A returning
run cannot see either the appended code or the cleanup loops. -/
namespace FrontierResearch.Combined
open Machine ReductionSource UniversalOrbit Drain Hardness Universal
open Assembler (emit size mark)

variable {u : List Instr} {z : Nat → Config} {f : Nat → Nat}

theorem inside (h : Realizes u z f) (hu : 0 < u.length) (x i : Nat) :
    (run u (z x) i).pc < u.length := by
  by_cases e : (run u (z x) i).pc < u.length
  · exact e
  have miss : (run u (z x) i).pc = u.length :=
    Nat.le_antisymm (Meeting.valid _ _ _) (Nat.le_of_not_gt e)
  have stuck (k : Nat) : (run u (z x) (i+k)).pc = u.length := by
    induction k with
    | zero => exact miss
    | succ k ih =>
      rw [Nat.add_succ,run,machineStep_at_missing _ _ ih,ih]
  obtain ⟨k,le,a⟩ := visits h x i
  have eq := stuck (k-i)
  rw [Nat.add_sub_of_le le,a,h.entry] at eq
  omega

theorem preserve (h : Realizes u z f) (hu : 0 < u.length)
    (tail : List Instr) (x i : Nat) :
    run (clean (u ++ tail)) (z x) i = run u (z x) i := by
  induction i with
  | zero =>
    rw [initial h,run,normalize,clip,Nat.min_eq_left (by rw [h.entry];omega)]
  | succ i ih =>
    let s := run u (z x) i
    let v := run u (z x) (i+1)
    let w := u ++ tail
    have hs : s.pc < u.length := inside h hu _ _
    have hv : v.pc < u.length := inside h hu _ _
    have given : step u s = some v := by
      cases e : step u s with
      | none =>
        have a := missing.mp e
        simp [normalize,clip,Nat.min_eq_left (Nat.le_of_lt hs)] at a
        omega
      | some b =>
        have a := follows e
        rw [show normalize u s = s by simp [normalize,clip,Nat.min_eq_left (Nat.le_of_lt hs)]] at a
        change v = normalize u b at a
        have q : b.pc < u.length := by
          rw [a] at hv
          simp [normalize,clip] at hv
          omega
        simp [normalize,clip,Nat.min_eq_left (Nat.le_of_lt q)] at a
        rw [a]
    have extended : step w s = some v := by
      unfold step w
      rw [List.getElem?_append_left hs]
      exact given
    have e := follows (Drain.live extended)
    have eq (b : Config) (le : b.pc < u.length) :
        normalize (clean w) (normalize w b) = b := by
      have q : b.pc ≤ w.length := by simp [w]; omega
      have r : b.pc ≤ (clean w).length := by rw [Drain.length]; omega
      simp [normalize,clip,Nat.min_eq_left q,Nat.min_eq_left r]
    rw [eq s hs,eq v hv] at e
    rw [run,ih]
    exact e

theorem extends_run (h : Realizes u z f) (hu : 0 < u.length)
    (tail : List Instr) : Realizes (clean (u ++ tail)) z f := by
  refine ⟨h.entry,h.injective,fun x => ?_⟩
  obtain ⟨k,a,b,d⟩ := h.first x
  exact ⟨k,a,(preserve h hu tail x k).trans b,fun j hj lt =>
    by rw [preserve h hu]; exact d j hj lt⟩

def tail (u : List Instr) := emit Universal.loop u.length (u.length + size Universal.loop)
def joint (u : List Instr) := u ++ tail u

theorem interpreter (u xs : List Instr) (n) :
    Terminates (joint u) (startAt u.length xs (unary n)) ↔ Terminates xs (unary n) := by
  apply at_loop
  have e : (joint u).length = u.length + size Universal.loop := by
    rw [joint,List.length_append,tail,Assembler.length]
  rw [e]
  have a := Block.right (a:=u) (b:=tail u) (Block.whole _)
  rw [Nat.zero_add] at a
  exact a

def input (u : List Instr) (e n : Nat) :=
  PreludeCode.height (scaleFor (joint u)) e n + 2*u.length

theorem arithmetic_eq (u xs : List Instr) (n) :
    Fixed.input (joint u) 240 (startAt u.length xs (unary n)) =
      input u (Interpreter.code xs) n := by
  have h : u.length ≤ (joint u).length := by simp [joint]
  have q : u.length ≤ (clean (joint u)).length := by rw [Drain.length]; omega
  simp [Nat.min_eq_left q,Fixed.input,startAt,mark,pack_state,start,normalize,clip,Nat.min_eq_left h,
    encode,Machine.code,scaleFor,input,PreludeCode.height]

def W (u : List Instr) := Fixed.W (joint u)
def H (u : List Instr) := Fixed.goal (joint u) 240
def target (u : List Instr) (n : Nat) := Lambda.Equal (W u n) (W u (H u))
def forward (u : List Instr) (n : Nat) :=
  WeakOpen.Path (Head.closed (W u n)) (Head.closed (W u (H u)))
def adjacent (u : List Instr) (n : Nat) := Lambda.Equal (W u n) (W u (n+1))

theorem tests (u xs : List Instr) (n) :
    let i := input u (Interpreter.code xs) n
    (target u i ↔ Terminates xs (unary n)) ∧
    (forward u i ↔ Terminates xs (unary n)) ∧
    (adjacent u i ↔ Terminates xs (unary n)) := by
  have a := Compact.fixed (joint u) (startAt u.length xs (unary n))
  dsimp only at a
  rw [arithmetic_eq] at a
  have e := interpreter u xs n
  exact ⟨a.1.trans e,a.2.1.trans e,a.2.2.trans e⟩

open Virtual PreludeCode

theorem offset (n k : Nat) : Eval (adds 0 k) (single n) (single (n+k)) :=
  counted 0 single (fun _ => Frame.add (by unfold single; rw [Frame.write0]; rfl)) n k

theorem complete (u : List Instr) {P : Nat → Prop} (r : Recognized P)
    (h : ∀ xs n, P (input u (Interpreter.code xs) n) ↔ Terminates xs (unary n)) :
    Packed.Complete P := by
  let extra := adds 0 (2*u.length)
  have diag : ∀ n, Eval (.seq (PreludeCode.diag (scaleFor (joint u))) extra)
      (single n) (single (input u n n)) :=
    fun n => .seq (diag_ok _ _) (offset _ _)
  refine ⟨r,?_,Hardness.diagonal (j:=input u) diag h⟩
  rintro Q ⟨p,hp⟩
  refine ⟨input u (Interpreter.code p),?_,fun n => (hp n).trans (h p n).symm⟩
  exact arithmetic (c:=.seq (fixed (scaleFor (joint u)) (Interpreter.code p)) extra)
    (fun n => .seq (fixed_ok _ _ n) (offset _ _))

theorem all_tests (u : List Instr) :
    Packed.Complete (target u) ∧ Packed.Complete (forward u) ∧ Packed.Complete (adjacent u) :=
  ⟨complete u (Raw.to_fixed _ _) (fun p n => (tests u p n).1),
   complete u (Raw.to_stationary _) (fun p n => (tests u p n).2.1),
   complete u (Raw.neighbors _) (fun p n => (tests u p n).2.2)⟩

end FrontierResearch.Combined
