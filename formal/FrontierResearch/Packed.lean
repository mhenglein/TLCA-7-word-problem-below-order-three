import FrontierResearch.Hardness
import FrontierResearch.Numbering

/-! All natural inputs occur in the packed problem. The consecutive heights
are h and h+1, where h is computed from a single input number. -/
namespace FrontierResearch.Packed
open Machine ReductionSource Registers Frame Virtual Interpreter Decoder Numbering
open Assembler PreludeCode Hardness

def split : Cmd :=
  .seq (.add 0) (.seq move05 (.seq peel
    (.test 6 .skip (.seq (move 6 1) (move 5 0)))))

def load : Cmd := .seq split (.seq pow2 (.seq (move 1 3) (.add 4)))

def fields (x e : Nat) := frame x e 0 0 0 0 0 0 0 0

theorem move61 (e x : Nat) :
    Eval (move 6 1) (frame 0 0 0 0 0 x e 0 0 0)
      (frame 0 e 0 0 0 x 0 0 0 0) := by
  have h := transfer 6 (.add 1) (fun l z => frame 0 z 0 0 0 x l 0 0 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write6]
      exact add (by rw [write1]; rfl)) e 0
  rwa [Nat.zero_add] at h

theorem split_ok (m : Nat) :
    Eval split (single m) (fields (parts m).2 (parts m).1) := by
  unfold single
  refine .seq .add ?_
  rw [write0]
  change Eval _ (single (m+1)) _
  refine .seq move05_ok ?_
  rw [Nat.zero_add, ← restore m]
  refine .seq (peel_ok _) (.pos (Nat.zero_lt_succ _) ?_)
  rw [write6]
  refine .seq (move61 (parts m).1 (parts m).2) ?_
  simpa only [Nat.zero_add,fields,move] using (move50_ok (a:=0) (b:=(parts m).1)
    (i:=0) (p:=0) (f:=0) (w:=(parts m).2) (n:=0) (q:=0) (r:=0) (t:=0))

theorem load_ok (m : Nat) (p : List Instr) (e : Interpreter.code p = (parts m).1) :
    Eval load (single m) (state p (unary (parts m).2) 1) := by
  refine .seq (split_ok m) (.seq pow2_ok ?_)
  have h := transfer 1 (.add 3) (fun l z => frame (2^(parts m).2) l 0 z 0 0 0 0 0 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write1]
      exact add (by rw [write3]; rfl)) (parts m).1 0
  rw [Nat.zero_add] at h
  refine .seq h (add ?_)
  unfold state
  rw [write4,e]
  rfl

def toHeight (B : Nat) : Cmd :=
  .seq split (.seq pow2 (.seq pow2 (.seq (.loop 1 (scale0 7))
    (.seq (scale0 11) (.seq pow2 (scale0 B))))))

def input (m : Nat) := height (scaleFor Universal.program) (parts m).1 (parts m).2

theorem input_computable : Computes input := by
  apply arithmetic (c:=toHeight (scaleFor Universal.program))
  intro m
  refine .seq (split_ok m) (.seq pow2_ok (.seq pow2_ok (.seq (loop_scale1 _ _)
    (.seq (scale0_ok _) (.seq pow2_ok ?_)))))
  unfold input height single
  rw [← Nat.mul_assoc (2^(2^(parts m).2)) _ 11, Nat.mul_comm (scaleFor _) _]
  exact scale0_ok _

def pred0 : Cmd := .test 0 .skip .skip

theorem pred_ok (e x : Nat) :
    Eval pred0 (single ((x*2+1)*2^e)) (single (pair e x)) := by
  rw [Nat.mul_comm x 2, Nat.mul_comm _ (2^e)]
  change Eval _ (single (cell e x)) _
  refine .pos (Numbering.pos _ _) ?_
  unfold single
  rw [write0]
  exact .skip

def oddCode : Cmd := .seq (scale0 2) (.add 0)

theorem odd_ok (x e : Nat) : Eval oddCode (fields x e) (fields (x*2+1) e) := by
  refine .seq (scale0_ok _) (add ?_)
  rw [write0]
  rfl

theorem pair_computable (e : Nat) : Computes (pair e) := by
  apply arithmetic (c:=.seq oddCode (.seq (scale0 (2^e)) pred0))
  intro x
  exact .seq (odd_ok x 0) (.seq (scale0_ok _) (pred_ok e x))

def duplicate : Cmd := .seq copy01 (.seq oddCode (.seq (.loop 1 (scale0 2)) pred0))

theorem duplicate_ok (n : Nat) : Eval duplicate (single n) (single (pair n n)) :=
  .seq copy01_ok (.seq (odd_ok n n) (.seq (loop_scale1 2 n) (pred_ok n n)))

def Complete (P : Nat → Prop) :=
  Recognized P ∧ Hard P ∧ ¬ Recognized (fun m => ¬ P m)

theorem complete {P : Nat → Prop}
    (h : ∀ p x, P (index p x) ↔ Terminates p (unary x)) :
    Complete (fun m => P (input m)) := by
  have pair_iff (p : List Instr) (x : Nat) :
      P (input (pair (Interpreter.code p) x)) ↔ Terminates p (unary x) := by
    unfold input
    rw [parts_pair]
    exact h p x
  refine ⟨?_,?_,diagonal (j:=pair) duplicate_ok pair_iff⟩
  · refine ⟨Universal.prepend load, fun m => ?_⟩
    obtain ⟨p,e⟩ := surjective (parts m).1
    have run := Universal.initialized (load_ok m p e)
    rw [mark, packed] at run
    dsimp only [input]
    rw [← e]
    exact (h p _).trans run.symm
  · rintro Q ⟨p,hp⟩
    exact ⟨pair (Interpreter.code p), pair_computable _, fun n => (hp n).trans (pair_iff p n).symm⟩

theorem fixed_target : Complete (fun m => target (input m)) :=
  complete (fun p n => (tests p n).1)

theorem adjacent_pair : Complete (fun m => adjacent (input m)) :=
  complete (fun p n => (tests p n).2.2)

theorem weak_target : Complete (fun m => forward (input m)) :=
  complete (fun p n => (tests p n).2.1)


/-- The empty list on datum zero has paired number zero. -/
theorem yes :
    target (input 0) ∧ forward (input 0) ∧ adjacent (input 0) := by
  have h : Terminates [] (unary 0) := .done rfl
  have v := tests [] 0
  have eq : input 0 = index [] 0 := by
    change input (pair 0 0) = _
    unfold input
    rw [parts_pair]
    rfl
  rw [eq]
  exact ⟨v.1.mpr h,v.2.1.mpr h,v.2.2.mpr h⟩

/-- The first counter returns to one every two steps. -/
theorem no :
    let m := pair (Interpreter.code [.incA,.decA 0]) 0
    ¬ target (input m) ∧ ¬ forward (input m) ∧ ¬ adjacent (input m) := by
  let p := [Instr.incA,.decA 0]
  have cycle : Block.Pos p (unary 0) (unary 0) :=
    .trans (t:=⟨1,2,0⟩) (.single rfl) (.single rfl)
  have h := Emulate.no_cycle cycle
  have v := tests p 0
  dsimp only [input]
  rw [parts_pair]
  exact ⟨fun e => h (v.1.mp e),fun e => h (v.2.1.mp e),fun e => h (v.2.2.mp e)⟩

end FrontierResearch.Packed
