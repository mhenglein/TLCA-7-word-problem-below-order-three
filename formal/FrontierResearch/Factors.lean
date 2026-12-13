import FrontierResearch.Block

/-! Small arithmetic fragments for the two-counter source machine.

The multiplication block first transfers the old first counter into the
second.  It then consumes that second counter and adds `k` units to the first
counter for each unit consumed.  The extra increment/decrement pair in each
loop is a cheap unconditional jump, using the counter which is known positive.
-/
namespace FrontierResearch.Factors
open Machine ReductionSource Block

private def incs (n : Nat) : List Instr := List.replicate n Instr.incA

private def mulCode (k : Nat) (i z nz : Nat) : List Instr :=
  [ .decA (i+4), .decB (i+8), .incA, .decA nz,
    .incB, .incB, .decB i, .incA ] ++ incs (k+1) ++ [ .decA (i+1) ]

def mul (k : Nat) : Op where
  size := k + 10
  emit := mulCode k
  length := by simp [mulCode, incs]

private theorem walk_incs {p : List Instr} {i a b n : Nat}
    (h : At p i (incs (n+1))) : Pos p ⟨i,a,b⟩ ⟨i+(n+1),a+(n+1),b⟩ := by
  induction n generalizing i a with
  | zero =>
    have hh : p[i]? = some Instr.incA := by
      exact h 0 _ (by simp [incs])
    exact Pos.single (s := ⟨i,a,b⟩) (t := ⟨i+1,a+1,b⟩) (by simp [step, hh])
  | succ n ih =>
    have hh : p[i]? = some Instr.incA := by
      exact h 0 _ (by simp [incs])
    have ht : At p (i+1) (incs (n+1)) := by
      simpa [incs] using Block.tail h
    apply Pos.trans (Pos.single (s := ⟨i,a,b⟩) (t := ⟨i+1,a+1,b⟩)
      (by simp [step, hh]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i := i+1) (a := a+1) ht

private theorem mulA_loop {p : List Instr} {i b a k nz : Nat}
    (h : At p i (mulCode k i 0 nz)) (hk : 0 < k) :
    Pos p ⟨i,a,b⟩ ⟨i+1,0,b+a⟩ := by
  have hp : At p i
      ([.decA (i+4), .decB (i+8), .incA, .decA nz,
        .incB, .incB, .decB i, .incA]) := by
    simpa [mulCode, incs] using Block.left (p := p) (i := i)
      (a := [.decA (i+4), .decB (i+8), .incA, .decA nz,
        .incB, .incB, .decB i, .incA])
      (b := incs (k+1) ++ [.decA (i+1)]) h
  induction a generalizing b with
  | zero =>
    have hd : p[i]? = some (.decA (i+4)) := Block.head hp
    exact Pos.single (s := ⟨i,0,b⟩) (t := ⟨i+1,0,b⟩) (by simp [step, hd])
  | succ a ih =>
    have h4 : p[i+4]? = some (.incB) := by
      have := Block.head (Block.tail (Block.tail (Block.tail (Block.tail hp))))
      simpa using this
    have h5 : p[i+5]? = some (.incB) := by
      have := Block.head (Block.tail (Block.tail (Block.tail (Block.tail (Block.tail hp)))))
      simpa using this
    have h6 : p[i+6]? = some (.decB i) := by
      have := Block.head (Block.tail (Block.tail (Block.tail (Block.tail (Block.tail (Block.tail hp))))))
      simpa using this
    have h0 : p[i]? = some (.decA (i+4)) := Block.head hp
    have hloop : Pos p ⟨i,a+1,b⟩ ⟨i,a,b+1⟩ := by
      apply Pos.trans (Pos.single (s := ⟨i,a+1,b⟩) (t := ⟨i+4,a,b⟩)
        (by simp [step, h0]))
      apply Pos.trans (Pos.single (s := ⟨i+4,a,b⟩) (t := ⟨i+5,a,b+1⟩)
        (by simp [step, h4]))
      apply Pos.trans (Pos.single (s := ⟨i+5,a,b+1⟩) (t := ⟨i+6,a,b+2⟩)
        (by simp [step, h5]))
      exact Pos.single (s := ⟨i+6,a,b+2⟩) (t := ⟨i,a,b+1⟩)
        (by simp [step, h6])
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hloop.trans (ih (b := b+1))

private theorem mulB_loop {p : List Instr} {i a b k nz : Nat}
    (h : At p i (mulCode k i 0 nz)) (hk : 0 < k) :
    Pos p ⟨i+1,a,b⟩ ⟨nz,a+k*b,0⟩ := by
  have hs : At p (i+1)
      ([.decB (i+8), .incA, .decA nz]) := by
    have hp := Block.left (p := p) (i := i)
      (a := [.decA (i+4), .decB (i+8), .incA, .decA nz,
        .incB, .incB, .decB i, .incA])
      (b := incs (k+1) ++ [.decA (i+1)]) h
    have ht := Block.tail hp
    exact Block.left ht
  have hinc : At p (i+8) (incs (k+1)) := by
    have hr := Block.right (p := p) (i := i)
      (a := [.decA (i+4), .decB (i+8), .incA, .decA nz,
        .incB, .incB, .decB i, .incA])
      (b := incs (k+1) ++ [.decA (i+1)]) h
    have hrl : At p (i+8) (incs (k+1)) := Block.left hr
    simpa using hrl
  have htail : At p (i+8+(k+1)) [.decA (i+1)] := by
    have hr := Block.right (p := p) (i := i)
      (a := [.decA (i+4), .decB (i+8), .incA, .decA nz,
        .incB, .incB, .decB i, .incA] ++ incs (k+1))
      (b := [.decA (i+1)]) h
    simpa [mulCode, incs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr
  have hd : p[i+1]? = some (.decB (i+8)) := Block.head hs
  have he : p[i+2]? = some (.incA) := by simpa using Block.head (Block.tail hs)
  have hf : p[i+3]? = some (.decA nz) := by
    simpa using Block.head (Block.tail (Block.tail hs))
  induction b generalizing a with
  | zero =>
    apply Pos.trans (Pos.single (s := ⟨i+1,a,0⟩) (t := ⟨i+2,a,0⟩)
      (by simp [step, hd]))
    apply Pos.trans (Pos.single (s := ⟨i+2,a,0⟩) (t := ⟨i+3,a+1,0⟩)
      (by simp [step, he]))
    simpa [step, hf, Nat.add_assoc] using (Pos.single (p := p)
      (s := ⟨i+3,a+1,0⟩) (t := ⟨nz,a,0⟩) (by simp [step, hf]))
  | succ b ih =>
    have hd' : p[i+1]? = some (.decB (i+8)) := hd
    have hwalk := walk_incs (p := p) (i := i+8) (a := a)
      (b := b) hinc
    have hlast : p[i+8+(k+1)]? = some (.decA (i+1)) :=
      Block.head htail
    have hpos : a + (k+1) > 0 := by omega
    have hloop : Pos p ⟨i+1,a,b+1⟩ ⟨i+1,a+k,b⟩ := by
      apply Pos.trans (Pos.single (s := ⟨i+1,a,b+1⟩) (t := ⟨i+8,a,b⟩)
        (by simp [step, hd']))
      have hw : Pos p ⟨i+8,a,b⟩ ⟨i+8+(k+1),a+(k+1),b⟩ := hwalk
      apply Pos.trans hw
      simpa [step, hlast, Nat.add_assoc] using
        (Pos.single (p := p) (s := ⟨i+8+(k+1),a+(k+1),b⟩)
          (t := ⟨i+1,a+k,b⟩) (by simp [step, hlast, hpos]))
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hloop.trans (ih (a := a+k))

theorem mul_ok {p : List Instr} {i k z nz a : Nat} (hk : 0 < k)
    (h : At p i ((mul k).emit i z nz)) :
    Pos p ⟨i,a,0⟩ ⟨nz,a*k,0⟩ := by
  have h' : At p i (mulCode k i z nz) := by simpa [mul] using h
  have h1 := mulA_loop (a := a) (b := 0) h' hk
  have h2 := mulB_loop (a := 0) (b := a) h' hk
  have h1' : Pos p ⟨i,a,0⟩ ⟨i+1,0,a⟩ := by simpa using h1
  simpa [Nat.mul_comm] using h1'.trans h2

end FrontierResearch.Factors
