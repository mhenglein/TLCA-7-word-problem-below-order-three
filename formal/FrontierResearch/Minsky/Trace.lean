import FrontierResearch.Block

/-! Finite, exact runs of a partial function. Reflection uses the length
of the *target* run, so a positive path back to its start is harmless. -/
namespace FrontierResearch.Minsky

variable {α β : Type}

inductive Run (f : α → Option α) : α → Nat → α → Prop where
  | nil : Run f s 0 s
  | more : f s = some u → Run f u i v → Run f s (i+1) v

def StopsAt (f : α → Option α) (s v : α) : Prop :=
  (∃ i, Run f s i v) ∧ f v = none

def Travels (f : α → Option α) (s v : α) : Prop :=
  ∃ i, Run f s (i+1) v

variable {f : α → Option α} {s u v : α} {i j : Nat}

theorem Run.append (a : Run f s i u) (b : Run f u j v) : Run f s (j+i) v := by
  induction a with
  | nil => exact b
  | more h _ ih => exact .more h (ih b)

theorem Run.strip (a : Run f s i u) (b : Run f s j v) (e : f v = none) :
    ∃ l, j = l+i ∧ Run f u l v := by
  induction a generalizing j with
  | nil => exact ⟨j,rfl,b⟩
  | more h _ ih =>
    cases b with
    | nil => rw [e] at h; cases h
    | more k t =>
      cases Option.some.inj (k.symm.trans h)
      obtain ⟨l,rfl,r⟩ := ih t
      exact ⟨l,rfl,r⟩

theorem StopsAt.unique (a : StopsAt f s u) (b : StopsAt f s v) : u = v := by
  obtain ⟨⟨_,r⟩,e⟩ := a
  obtain ⟨⟨_,t⟩,d⟩ := b
  obtain ⟨_,_,h⟩ := r.strip t d
  cases h with
  | nil => rfl
  | more k _ => rw [e] at k; cases k

theorem Travels.one (h : f s = some u) : Travels f s u := ⟨0,.more h .nil⟩

theorem Travels.trans (a : Travels f s u) (b : Travels f u v) : Travels f s v := by
  obtain ⟨i,r⟩ := a
  obtain ⟨j,t⟩ := b
  exact ⟨j+1+i,r.append t⟩

theorem Travels.back (a : Travels f s u) (b : StopsAt f u v) : StopsAt f s v := by
  obtain ⟨_,r⟩ := a
  obtain ⟨⟨_,t⟩,e⟩ := b
  exact ⟨⟨_,r.append t⟩,e⟩

/-- No source termination assumption. The right side identifies the
actual output, even if the target can halt at many different addresses. -/
theorem simulate (f : α → Option α) (g : β → Option β) (mark out : α → β)
    (live : ∀ x y, f x = some y → Travels g (mark x) (mark y))
    (stop : ∀ x, f x = none → StopsAt g (mark x) (out x)) (x : α) (z : β) :
    StopsAt g (mark x) z ↔ ∃ y, StopsAt f x y ∧ z = out y := by
  constructor
  · rintro ⟨⟨n,r⟩,e⟩
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      cases h : f x with
      | none => exact ⟨x,⟨⟨0,.nil⟩,h⟩,StopsAt.unique ⟨⟨n,r⟩,e⟩ (stop x h)⟩
      | some u =>
        obtain ⟨k,a⟩ := live x u h
        obtain ⟨m,l,t⟩ := a.strip r e
        obtain ⟨y,⟨⟨j,b⟩,d⟩,eq⟩ := ih m (by omega) u t
        exact ⟨y,⟨⟨j+1,.more h b⟩,d⟩,eq⟩
  · rintro ⟨y,⟨⟨_,r⟩,e⟩,rfl⟩
    induction r with
    | nil => exact stop _ e
    | more h _ ih => exact (live _ _ h).back (ih e)

open Machine ReductionSource

theorem physical {p : List Instr} {a b : Config} (h : Block.Pos p a b) :
    Travels (step p) a b := by
  induction h with
  | single e => exact .one e
  | trans _ _ l r => exact l.trans r

theorem terminates_iff (p : List Instr) (a : Config) :
    Terminates p a ↔ ∃ b, StopsAt (step p) a b := by
  constructor
  · intro h
    induction h with
    | @done a e => exact ⟨a,⟨0,.nil⟩,e⟩
    | more e _ ih =>
      obtain ⟨b,⟨i,r⟩,d⟩ := ih
      exact ⟨b,⟨i+1,.more e r⟩,d⟩
  · rintro ⟨b,⟨_,r⟩,e⟩
    induction r with
    | nil => exact .done e
    | more h _ ih => exact .more h (ih e)

end FrontierResearch.Minsky
