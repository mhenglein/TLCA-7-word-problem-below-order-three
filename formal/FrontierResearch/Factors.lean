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

/-! A division attempt consists of a recursive group of `k` decrements.  A
zero branch restores the units already consumed in the current group and then
uses the multiplication block at its second instruction.  At the first
position this multiplication has factor one and is the successful quotient
case.  Later positions use factor `k` and restore the original input. -/

private def failCode (k r j z nz : Nat) : List Instr :=
  incs (r+1) ++ [.decA (j+r+4)] ++
    mulCode (if r = 0 then 1 else k) (j+r+3) 0 (if r = 0 then nz else z)

private def groupCode (k n r j base z nz : Nat) : List Instr :=
  match n with
  | 0 => [.incB, .incB, .decB base]
  | n+1 =>
      let f := failCode k r j z nz
      let q := j+1+f.length
      .decA q :: f ++ groupCode k n (r+1) q base z nz

private theorem failCode_length (k r j z nz : Nat) :
    (failCode k r j z nz).length = (r+1) + 1 + (if r = 0 then 1 else k) + 10 := by
  simp [failCode, mulCode, incs]
  omega

private def groupLen (k n r : Nat) : Nat :=
  match n with
  | 0 => 3
  | n+1 => 1 + ((r+1) + 1 + (if r = 0 then 1 else k) + 10) +
      groupLen k n (r+1)

private theorem groupCode_length (k n r j base z nz : Nat) :
    (groupCode k n r j base z nz).length = groupLen k n r := by
  induction n generalizing r j base z nz with
  | zero => rfl
  | succ n ih =>
    simp only [groupCode, groupLen, List.length_cons, List.length_append]
    rw [failCode_length]
    have ih' := ih (r := r+1)
      (j := j+1+(failCode k r j z nz).length)
      (base := base) (z := z) (nz := nz)
    simp only [failCode_length] at ih'
    rw [ih']
    omega

private def divideCode (k i z nz : Nat) := groupCode k k 0 i i z nz

def divide (k : Nat) : Op where
  size := groupLen k k 0
  emit := divideCode k
  length := by
    intro i z nz
    simpa [divideCode] using groupCode_length k k 0 i i z nz

private theorem fail_run {p : List Instr} {k r j z nz b : Nat}
    (h : At p (j+1) (failCode k r j z nz)) (hk : 0 < k) :
    Pos p ⟨j+1,0,b⟩
      ⟨if r = 0 then nz else z, if r = 0 then b else r+k*b, 0⟩ := by
  let l := if r = 0 then 1 else k
  let out := if r = 0 then nz else z
  let m := j+r+3
  have h' : At p (j+1)
      (incs (r+1) ++ [.decA (j+r+4)] ++ mulCode l m 0 out) := by
    simpa [failCode, l, out, m] using h
  have h'' : At p (j+1)
      (incs (r+1) ++ ([.decA (j+r+4)] ++ mulCode l m 0 out)) := by
    simpa [List.append_assoc] using h'
  have hi : At p (j+1) (incs (r+1)) := by
    exact Block.left (p := p) (i := j+1) (a := incs (r+1))
      (b := [.decA (j+r+4)] ++ mulCode l m 0 out) h''
  have hm : At p m (mulCode l m 0 out) := by
    have hr := Block.right (p := p) (i := j+1)
      (a := incs (r+1))
      (b := [.decA (j+r+4)] ++ mulCode l m 0 out) h''
    have hr0 : At p (j+1+(r+1))
        ([.decA (j+r+4)] ++ mulCode l m 0 out) := by
      simpa [incs] using hr
    have hr' := Block.right (p := p) (i := j+1+(r+1))
      (a := [.decA (j+r+4)]) (b := mulCode l m 0 out) hr0
    simpa [m, l, out, failCode, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hr'
  have hw := walk_incs (p := p) (i := j+1) (a := 0) (b := b)
    (n := r) hi
  have hd : p[j+r+2]? = some (.decA (j+r+4)) := by
    have hr := Block.right (p := p) (i := j+1)
      (a := incs (r+1))
      (b := [.decA (j+r+4)] ++ mulCode l m 0 out) h''
    have hr0 : At p (j+1+(r+1))
        ([.decA (j+r+4)] ++ mulCode l m 0 out) := by
      simpa [incs] using hr
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Block.head hr0
  have hs : Pos p ⟨j+r+2,r+1,b⟩ ⟨m+1,r,b⟩ := by
    exact Pos.single (s := ⟨j+r+2,r+1,b⟩) (t := ⟨m+1,r,b⟩)
      (by simp [step, hd, m])
  have hm' := mulB_loop (p := p) (i := m) (a := r) (b := b)
    (k := l) (nz := out) hm (by
      dsimp [l]
      split
      · decide
      · exact hk)
  have hw' : Pos p ⟨j+1,0,b⟩ ⟨j+r+2,r+1,b⟩ := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw
  have all := hw'.trans (hs.trans hm')
  by_cases hr : r = 0
  · subst r
    simpa [m, l, out, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using all
  · simpa [m, l, out, hr, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using all

private theorem group_run {p : List Instr} {k n r j base z nz a b : Nat}
    (h : At p j (groupCode k n r j base z nz)) (hk : 0 < k) :
    (n ≤ a → Pos p ⟨j,a,b⟩ ⟨base,a-n,b+1⟩) ∧
    (a < n → Pos p ⟨j,a,b⟩
      ⟨if r+a = 0 then nz else z,
        if r+a = 0 then b else r+a+k*b, 0⟩) := by
  induction n generalizing r j base z nz a b with
  | zero =>
    constructor
    · intro _
      have h1 : p[j]? = some (.incB) := Block.head h
      have h2 : p[j+1]? = some (.incB) := by
        simpa using Block.head (Block.tail h)
      have h3 : p[j+2]? = some (.decB base) := by
        simpa using Block.head (Block.tail (Block.tail h))
      apply Pos.trans (Pos.single (s := ⟨j,a,b⟩) (t := ⟨j+1,a,b+1⟩)
        (by simp [step, h1]))
      apply Pos.trans (Pos.single (s := ⟨j+1,a,b+1⟩) (t := ⟨j+2,a,b+2⟩)
        (by simp [step, h2]))
      simpa [step, h3] using (Pos.single (p := p)
        (s := ⟨j+2,a,b+2⟩) (t := ⟨base,a,b+1⟩) (by simp [step, h3]))
    · intro e
      omega
  | succ n ih =>
    let f := failCode k r j z nz
    let q := j+1+f.length
    have hh : p[j]? = some (.decA q) := by
      exact Block.head h
    have ht : At p (j+1) (f ++ groupCode k n (r+1) q base z nz) := by
      simpa [groupCode, f, q] using Block.tail h
    have hf : At p (j+1) f := Block.left ht
    have hn : At p q (groupCode k n (r+1) q base z nz) := by
      have hr := Block.right (p := p) (i := j+1) (a := f)
        (b := groupCode k n (r+1) q base z nz) ht
      simpa [q, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr
    constructor
    · intro ha
      cases a with
      | zero => omega
      | succ a =>
        have hfirst : Pos p ⟨j,a+1,b⟩ ⟨q,a,b⟩ := by
          exact Pos.single (s := ⟨j,a+1,b⟩) (t := ⟨q,a,b⟩)
            (by simp [step, hh, q, f])
        have hrest := (ih (r := r+1) (j := q) (base := base)
          (z := z) (nz := nz) (a := a) (b := b) hn).1 (by omega)
        simpa [q, f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hfirst.trans hrest
    · intro ha
      cases a with
      | zero =>
        have hfirst : Pos p ⟨j,0,b⟩ ⟨j+1,0,b⟩ := by
          exact Pos.single (s := ⟨j,0,b⟩) (t := ⟨j+1,0,b⟩)
            (by simp [step, hh, q, f])
        have hrest := fail_run (p := p) (k := k) (r := r)
          (j := j) (z := z) (nz := nz) (b := b) hf hk
        simpa [q, f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hfirst.trans hrest
      | succ a =>
        have hfirst : Pos p ⟨j,a+1,b⟩ ⟨q,a,b⟩ := by
          exact Pos.single (s := ⟨j,a+1,b⟩) (t := ⟨q,a,b⟩)
            (by simp [step, hh, q, f])
        have hrest := (ih (r := r+1) (j := q) (base := base)
          (z := z) (nz := nz) (a := a) (b := b) hn).2 (by omega)
        simpa [q, f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hfirst.trans hrest

private theorem divide_yes_aux {p : List Instr} {k i z nz a b : Nat}
    (h : At p i (divideCode k i z nz)) (hk : 0 < k) (e : a % k = 0) :
    Pos p ⟨i,a,b⟩ ⟨nz,a/k+b,0⟩ := by
  refine Nat.strongRecOn (motive := fun a => a % k = 0 → ∀ b,
      Pos p ⟨i,a,b⟩ ⟨nz,a/k+b,0⟩) a ?_ e b
  intro a ih e b
  have hg : At p i (groupCode k k 0 i i z nz) := by
    simpa [divideCode] using h
  by_cases hka : k ≤ a
  · have one := (group_run (p := p) (k := k) (n := k) (r := 0)
      (j := i) (base := i) (z := z) (nz := nz) (a := a) (b := b)
      hg hk).1 hka
    have esub : (a-k) % k = 0 := by
      rw [← Nat.mod_eq_sub_mod hka]
      exact e
    have rest := ih (a-k) (by omega) esub (b+1)
    have all := one.trans rest
    simpa [Nat.div_eq_sub_div hk hka, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using all
  · have hlt : a < k := by omega
    have az : a = 0 := by
      rw [Nat.mod_eq_of_lt hlt] at e
      omega
    subst a
    have last := (group_run (p := p) (k := k) (n := k) (r := 0)
      (j := i) (base := i) (z := z) (nz := nz) (a := 0) (b := b)
      hg hk).2 (by omega)
    simpa using last

private theorem divide_no_aux {p : List Instr} {k i z nz a b : Nat}
    (h : At p i (divideCode k i z nz)) (hk : 0 < k) (e : a % k ≠ 0) :
    Pos p ⟨i,a,b⟩ ⟨z,a+k*b,0⟩ := by
  refine Nat.strongRecOn (motive := fun a => a % k ≠ 0 → ∀ b,
      Pos p ⟨i,a,b⟩ ⟨z,a+k*b,0⟩) a ?_ e b
  intro a ih e b
  have hg : At p i (groupCode k k 0 i i z nz) := by
    simpa [divideCode] using h
  by_cases hka : k ≤ a
  · have one := (group_run (p := p) (k := k) (n := k) (r := 0)
      (j := i) (base := i) (z := z) (nz := nz) (a := a) (b := b)
      hg hk).1 hka
    have esub : (a-k) % k ≠ 0 := by
      rw [← Nat.mod_eq_sub_mod hka]
      exact e
    have rest := ih (a-k) (by omega) esub (b+1)
    have all := one.trans rest
    have hsum : k + (k*b + (a-k)) = a + k*b := by
      have hs := Nat.sub_add_cancel hka
      omega
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, hsum] using all
  · have hlt : a < k := by omega
    have hpos : 0 < a := by
      rw [Nat.mod_eq_of_lt hlt] at e
      omega
    have last := (group_run (p := p) (k := k) (n := k) (r := 0)
      (j := i) (base := i) (z := z) (nz := nz) (a := a) (b := b)
      hg hk).2 (by omega)
    simpa [Nat.mod_eq_of_lt hlt, Nat.ne_of_gt hpos] using last

theorem div_yes {p : List Instr} {i k z nz a : Nat} (hk : 0 < k)
    (h : At p i ((divide k).emit i z nz)) (e : a % k = 0) :
    Pos p ⟨i,a,0⟩ ⟨nz,a/k,0⟩ := by
  have h' : At p i (divideCode k i z nz) := by simpa [divide] using h
  simpa using divide_yes_aux (p := p) (k := k) (i := i) (z := z)
    (nz := nz) (a := a) (b := 0) h' hk e

theorem div_no {p : List Instr} {i k z nz a : Nat} (hk : 0 < k)
    (h : At p i ((divide k).emit i z nz)) (e : a % k ≠ 0) :
    Pos p ⟨i,a,0⟩ ⟨z,a,0⟩ := by
  have h' : At p i (divideCode k i z nz) := by simpa [divide] using h
  simpa using divide_no_aux (p := p) (k := k) (i := i) (z := z)
    (nz := nz) (a := a) (b := 0) h' hk e

end FrontierResearch.Factors
