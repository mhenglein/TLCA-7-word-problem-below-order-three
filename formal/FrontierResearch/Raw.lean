import FrontierResearch.TotalUpdate
import FrontierResearch.AffineCode
import FrontierResearch.TimePairs

/-! Completeness at all raw heights, using the original pair of counters.
The two iteration counts can differ, including when one of them is zero. -/
namespace FrontierResearch.Raw
open Virtual Frame Hardness PreludeCode Assembler Machine Block ReductionSource
open Registers Heights

def startTest : Cmd := .seq copy01 (.add 4)

def stage (n k b : Nat) := frame n n k 0 b 0 0 0 0 0

theorem begin_ok (n : Nat) : Eval startTest (single n) (stage n 0 1) := by
  refine .seq copy01_ok ?_
  unfold stage
  exact Frame.add (by rw [write4]; rfl)

/-- A trial either clears the flag, or prepares precisely the next index.
A failed trial must perform a positive path, even if the computed
function has fixed points. -/
theorem scan (c : Cmd) (P : Nat → Nat → Prop)
    (yes : ∀ n k, P n k → ∃ z, Eval c (stage n k 0) z ∧ z 4 = 0)
    (no : ∀ n k, ¬ P n k → Eval c (stage n k 0) (stage n (k+1) 1)) :
    Recognized (fun n => ∃ k, P n k) := by
  let loop := Cmd.loop 4 c
  let p := compile (.seq startTest loop)
  let pc := 0 + size startTest
  have all : At p 0 (emit (.seq startTest loop) 0 p.length) := by
    unfold p compile
    rw [Assembler.length]
    exact whole _
  rw [emit] at all
  have chunk : At p pc (emit loop pc p.length) := restCmd (c:=startTest) (i:=0) all
  refine ⟨p,fun n => ?_⟩
  have path : Pos p (unary n) (mark pc (stage n 0 1)) := by
    have e := Assembler.run (begin_ok n) (Block.left all)
    simpa only [mark, packed, unary, pc, Nat.zero_add] using e
  have consume (k) :
      put (stage n k 1) 4 (stage n k 1 4 - 1) = stage n k 0 := by
    unfold stage
    rw [write4]
    rfl
  constructor
  · rintro ⟨i,h⟩
    have stop (k) (hit : P n k) : ∃ z, Eval loop (stage n k 1) z := by
      obtain ⟨z,e,a⟩ := yes n k hit
      exact ⟨z,.more (Nat.zero_lt_succ _) (by rw [consume]; exact e) (.stop a)⟩
    have reach (j k : Nat) (q : P n (k+j)) : ∃ z, Eval loop (stage n k 1) z := by
      induction j generalizing k with
      | zero => exact stop k q
      | succ j ih =>
        by_cases hit : P n k
        · exact stop k hit
        obtain ⟨z,e⟩ := ih (k+1) (by rwa [show k+1+j = k+(j+1) by omega])
        exact ⟨z,.more (Nat.zero_lt_succ _) (by rw [consume]; exact no n k hit) e⟩
    obtain ⟨z,e⟩ := reach i 0 (by rwa [Nat.zero_add])
    apply Emulate.back (path.trans (Assembler.run e chunk))
    exact .done (by simp [mark, step])
  · intro h
    obtain ⟨_,e⟩ := Emulate.count h
    obtain ⟨j,shorter,u⟩ := Emulate.decrease path e
    suffices ∀ k, Emulate.Stops p (mark pc (stage n k 1)) j → ∃ k, P n k from
      this 0 u
    clear u shorter
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro k a
      by_cases hit : P n k
      · exact ⟨k,hit⟩
      have next : Pos p (mark pc (stage n k 1)) (mark pc (stage n (k+1) 1)) := by
        apply again chunk (Nat.zero_lt_succ _)
        rw [consume]
        exact no n k hit
      obtain ⟨l,lt,b⟩ := Emulate.decrease next a
      exact ih l lt (k+1) b

theorem compile_step (t : Table) :
    ∃ c : Cmd, ∀ a b i p d r w,
      Eval c (frame a b i p d 0 0 0 r w)
        (frame (DataOrbit.step t a) b i p d 0 0 0 r w) := by
  obtain ⟨cut,period,slope,pos,h⟩ := TotalUpdate.affine t
  exact AffineCode.realize _ slope cut period pos h

theorem replace {P Q : Nat → Prop} (h : Recognized P) (e : ∀ n, P n ↔ Q n) :
    Recognized Q := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,fun n => (e n).symm.trans (h n)⟩

open TimePairs ReductionOrbit

theorem pair_search (t : Table) {prep a b} (g : Seeds prep a b) :
    Recognized (fun n => Lambda.Equal (word t (a n)) (word t (b n))) := by
  obtain ⟨c,h⟩ := compile_step t
  have u := scan (trial prep c) (TimePairs.hit (DataOrbit.step t) a b)
    (TimePairs.yes g h) (TimePairs.no g h)
  apply replace u
  intro n
  exact (complete _ _ _ _).trans (DataOrbit.word_iff t _ _).symm

theorem to_fixed (t : Table) (H : Nat) :
    Recognized (fun n => Lambda.Equal (word t n) (word t H)) :=
  pair_search t (TimePairs.fixed H)

theorem neighbors (t : Table) :
    Recognized (fun n => Lambda.Equal (word t n) (word t (n+1))) :=
  pair_search t TimePairs.adjacent

theorem paired (t : Table) :
    Recognized (Ceer.graph (fun x y => Lambda.Equal (word t x) (word t y))) := by
  apply replace (pair_search t TimePairs.both)
  intro n
  dsimp only [Ceer.graph]
  rw [Traces.mixed_iff,Traces.mixed_iff]
  exact ⟨Traces.flip,Traces.flip⟩

theorem to_stationary (p : List Instr) :
    Recognized (fun n => WeakOpen.Path (Head.closed (Fixed.W p n))
      (Head.closed (Fixed.W p (Fixed.goal p 240)))) := by
  apply replace (to_fixed (table (Drain.clean p)) (Fixed.goal p 240))
  exact fun n => (DataOrbit.forward _ n _ (Compact.enough _ _) (Fixed.stays p 240)).symm

theorem fixed_target : Packed.Complete target :=
  ⟨to_fixed _ _,Hardness.fixed_target⟩

theorem adjacent_pair : Packed.Complete Hardness.adjacent :=
  ⟨neighbors _,Hardness.adjacent_pair⟩

theorem weak_target : Packed.Complete forward :=
  ⟨to_stationary _,Hardness.weak_target⟩

end FrontierResearch.Raw
