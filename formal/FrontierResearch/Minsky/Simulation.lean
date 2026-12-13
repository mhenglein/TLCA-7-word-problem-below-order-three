import FrontierResearch.Minsky.Layout
import FrontierResearch.Minsky.Book

/-! One live transition or the final lookup, including both physical
branch paths. The same proofs work after any fixed initialization code. -/
namespace FrontierResearch.Minsky
open Machine Assembler Virtual Registers Frame Block ReductionSource

variable {k : Nat}

def consumed (t : Tape) := frame 0 (bits t.left) (bits t.right) 0 0 0 0 0 0 0

def update (t : Tape) : Option (Action k) → Tape
  | none => t
  | some a => t.move a.right a.write

theorem arm_ok (t : Tape) (x : Option (Action k)) :
    Eval (arm t.here x) (consumed t) (bank (update t x)) := by
  rcases t with ⟨l,b,r⟩
  cases x with
  | none =>
    cases b
    · exact .skip
    · exact Frame.add (by unfold consumed update bank; rw [write0]; rfl)
  | some a =>
    rcases a with ⟨q,d,w⟩
    cases d
    · change Eval (Binary.shift false w)
        (frame 0 (bits l) (bits r) 0 0 0 0 0 0 0)
        (frame (l.headD false).toNat (bits l.tail) (w.toNat + 2 * bits r) 0 0 0 0 0 0 0)
      rw [split_bits l]
      exact Binary.shift_left _ _ _ _
    · change Eval (Binary.shift true w)
        (frame 0 (bits l) (bits r) 0 0 0 0 0 0 0)
        (frame (r.headD false).toNat (w.toNat + 2 * bits l) (bits r.tail) 0 0 0 0 0 0 0)
      rw [split_bits r]
      exact Binary.shift_right _ _ _ _

theorem dispatch {p : List Instr} {a : Fin k → Nat} {e i : Nat} {r : Row k}
    (h : At p i (block a e i r)) (t : Tape) :
    let x := r.read t.here
    Pos p (mark i (bank t)) (mark (dest a e x) (bank (update t x))) := by
  unfold block at h
  dsimp only at h
  have test := Block.left h
  have branches := restOp h
  rcases t with ⟨l,b,r'⟩
  cases b
  · exact (Assembler.miss (s:=bank ⟨l,false,r'⟩) test rfl).trans
      (Assembler.run (arm_ok ⟨l,false,r'⟩ r.blank) (Block.left branches))
  · have hit := Assembler.hit (s:=bank ⟨l,true,r'⟩) test (Nat.zero_lt_succ _)
    have reset : put (bank ⟨l,true,r'⟩) 0 (bank ⟨l,true,r'⟩ 0 - 1) =
        consumed ⟨l,true,r'⟩ := by
      unfold bank
      rw [write0]
      rfl
    rw [reset] at hit
    exact hit.trans (Assembler.run (arm_ok ⟨l,true,r'⟩ r.ink) (restCmd branches))

def checkpoint (T : TM k) (c : Cmd) (s : State k) :=
  mark (address T c s.q) (bank s.tape)

def final (p : List Instr) (s : State k) : Config := ⟨p.length,encode s.tape,0⟩

theorem transition (T : TM k) (c : Cmd) (s u : State k) (h : T.step s = some u) :
    Pos (build T c) (checkpoint T c s) (checkpoint T c u) := by
  have path := dispatch (at_state T c s.q) s.tape
  dsimp only at path
  unfold TM.step at h
  cases e : (T.row s.q).read s.tape.here with
  | none => simp [e] at h
  | some a =>
    rw [e] at path h
    cases h
    exact path

theorem complete (T : TM k) (c : Cmd) (s : State k) (h : T.step s = none) :
    Pos (build T c) (checkpoint T c s) (final (build T c) s) := by
  have path := dispatch (at_state T c s.q) s.tape
  dsimp only at path
  unfold TM.step at h
  cases e : (T.row s.q).read s.tape.here with
  | none =>
    rw [e] at path
    unfold final
    rw [← pack_bank]
    exact path
  | some a => simp [e] at h

theorem at_checkpoint (T : TM k) (c : Cmd) (s : State k) (z : Config) :
    StopsAt (step (build T c)) (checkpoint T c s) z ↔
      ∃ u, StopsAt T.step s u ∧ z = final (build T c) u := by
  apply simulate T.step _ (checkpoint T c) (final (build T c))
  · exact fun x y h => physical (transition T c x y h)
  · intro x h
    exact (physical (complete T c x h)).back ⟨⟨0,.nil⟩,by simp [step,final]⟩

theorem initialized (T : TM k) {c : Cmd} {v : Store} {t : Tape}
    (init : Eval c v (bank t)) (z : Config) :
    StopsAt (step (build T c)) (mark 0 v) z ↔
      ∃ u, StopsAt T.step (T.start t) u ∧ z = final (build T c) u := by
  have h : Pos (build T c) (mark 0 v) (checkpoint T c (T.start t)) :=
    Assembler.run init (Block.left (Block.whole (build T c)))
  rw [← at_checkpoint]
  constructor
  · rintro ⟨⟨_,r⟩,e⟩
    obtain ⟨_,a⟩ := physical h
    obtain ⟨i,_,b⟩ := a.strip r e
    exact ⟨⟨i,b⟩,e⟩
  · exact (physical h).back

def program (T : TM k) := build T .skip
def input (t : Tape) : Config := ⟨0,encode t,0⟩

theorem result (T : TM k) (t : Tape) (z : Config) :
    StopsAt (step (program T)) (input t) z ↔
      ∃ u, StopsAt T.step (T.start t) u ∧ z = ⟨(program T).length,encode u.tape,0⟩ := by
  simpa only [program,input,mark,pack_bank,final] using
    initialized T (t:=t) (c:=.skip) (v:=bank t) .skip z

theorem halts (T : TM k) (t : Tape) :
    Terminates (program T) ⟨0,encode t,0⟩ ↔ T.Halts (T.start t) := by
  rw [terminates_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨u,e,_⟩ := (result T t z).mp h
    exact ⟨u,e⟩
  · rintro ⟨u,h⟩
    exact ⟨_,(result T t _).mpr ⟨u,h,rfl⟩⟩

/-- Theorem 14.1-1 with the directed successor of p. 257. Every
terminal register pair is identified, before any TLCA cleanup. -/
theorem minsky (T : TM k) (t : Tape) (z : Config) :
    StopsAt (Book.step (Book.compile (program T))) ⟨1,encode t,0⟩ z ↔
      ∃ u, StopsAt T.step (T.start t) u ∧
        z = ⟨(Book.compile (program T)).length,encode u.tape,0⟩ := by
  have start : Book.place (program T) (input t) = ⟨1,encode t,0⟩ := by
    simp [Book.place,input,clip,Book.loc]
  rw [← start,Book.result,Book.length]
  have last (u : State k) : Book.place (program T) (final (program T) u) =
      ⟨Book.loc (program T).length,encode u.tape,0⟩ := by simp [Book.place,clip,final]
  constructor
  · rintro ⟨v,e,rfl⟩
    obtain ⟨u,d,rfl⟩ := (result T t v).mp e
    exact ⟨u,d,last u⟩
  · rintro ⟨u,e,rfl⟩
    exact ⟨final (program T) u,(result T t _).mpr ⟨u,e,rfl⟩,(last u).symm⟩

end FrontierResearch.Minsky
