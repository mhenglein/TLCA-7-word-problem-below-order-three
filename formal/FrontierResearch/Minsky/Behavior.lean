import FrontierResearch.Minsky.Simulation

/-! Preserve every finite prefix, including prefixes of diverging runs.
For numerical output specialize to state 0 as start and state 1 as halt. -/
namespace FrontierResearch.Minsky
open Machine ReductionSource

theorem Run.expand {α β : Type} {f : α → Option α} {g : β → Option β}
    {s u : α} {n : Nat} (r : Run f s n u) (p : α → β)
    (h : ∀ x y, f x = some y → Travels g (p x) (p y)) :
    ∃ m, n ≤ m ∧ Run g (p s) m (p u) := by
  induction r with
  | nil => exact ⟨0,Nat.le_refl _,.nil⟩
  | more e _ ih =>
    obtain ⟨m,l,b⟩ := ih
    obtain ⟨i,a⟩ := h _ _ e
    exact ⟨m+(i+1),by omega,a.append b⟩

variable {k : Nat}

def boundary (T : TM k) (s : State k) :=
  checkpoint T .skip s

theorem prefixes (T : TM k) {t : Tape} {n : Nat} {u : State k}
    (r : Run T.step (T.start t) n u) :
    (∃ m, n < m ∧ Run (step (program T)) (input t) m (boundary T u)) ∧
    (∃ m, n < m ∧ Run (Book.step (Book.compile (program T)))
      ⟨1,encode t,0⟩ m (Book.place (program T) (boundary T u))) := by
  have h : Block.Pos (program T) (Assembler.mark 0 (bank t)) (boundary T (T.start t)) :=
    Assembler.run (c:=.skip) .skip (Block.left (Block.whole (program T)))
  have b : Assembler.mark 0 (bank t) = input t := by rw [Assembler.mark,pack_bank]; rfl
  rw [b] at h
  obtain ⟨i,a⟩ := physical h
  obtain ⟨m,l,d⟩ := r.expand (g:=step (program T)) (boundary T)
    (fun x y e => physical (transition T .skip x y e))
  have v := a.append d
  obtain ⟨j,q,z⟩ := v.expand (Book.place (program T)) (Book.live (program T))
  have start : Book.place (program T) (input t) = ⟨1,encode t,0⟩ := by
    simp [Book.place,input,clip,Book.loc]
  rw [start] at z
  exact ⟨⟨_,by omega,v⟩,⟨_,by omega,z⟩⟩

/-- A binary quintuple table. Stop as soon as state 1 is entered.
Its two table entries are ignored, as in minimization at first entry. -/
abbrev Table (k : Nat) := Vector (Action (k+2) × Action (k+2)) (k+2)

def classic (a : Table k) : TM (k+2) where
  initial := ⟨0,by omega⟩
  rows := Vector.ofFn fun q =>
    if q.val = 1 then ⟨none,none⟩ else ⟨some a[q.val].1,some a[q.val].2⟩

theorem classic_halt (a : Table k) (s : State (k+2)) :
    (classic a).step s = none ↔ s.q.val = 1 := by
  by_cases h : s.q.val = 1 <;> cases b : s.tape.here <;>
    simp [TM.step,TM.row,classic,Row.read,b,h]

/-- §10.4, with no output value assigned to a blank right half. -/
def Value (a : Table k) (x y : Nat) : Prop :=
  ∃ u, StopsAt (classic a).step ((classic a).start (delimited x)) u ∧
    u.q.val = 1 ∧ ∃ l, u.tape.right = List.replicate y false ++ true :: l

theorem numerical (a : Table k) (x y : Nat) :
    (∃ z, StopsAt (Book.step (Book.compile (program (classic a))))
      ⟨1,5^(2^x),0⟩ z ∧ Output z.a y) ↔ Value a x y := by
  have e : encode (delimited x) = 5^(2^x) := by
    rw [encode,bits_delimited]
    simp [delimited,bits]
  rw [← e]
  constructor
  · rintro ⟨z,h,d⟩
    obtain ⟨u,s,rfl⟩ := (minsky (classic a) (delimited x) z).mp h
    exact ⟨u,s,(classic_halt a u).mp s.2,(output_iff u.tape y).mp d⟩
  · rintro ⟨u,s,_,d⟩
    exact ⟨_,(minsky (classic a) (delimited x) _).mpr ⟨u,s,rfl⟩,
      (output_iff u.tape y).mpr d⟩

end FrontierResearch.Minsky
