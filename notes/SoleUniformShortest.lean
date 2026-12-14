/-!
Abstract path argument for 2026-12-14-sole-uniform-shortest.md.
One relation and edge system per finite proof ceiling. Unassigned
roots may be coded by index 0 with stages beginning at 1.
-/
namespace SoleUniformShortest

structure View (α : Type) where
  idx : α → Nat
  inside : Nat → α → Prop
  step : α → α → Prop
  rel : α → α → Prop
  grow : ∀ {i j x}, i < j → inside i x → inside j x
  stable : ∀ {j x z}, inside j x → idx x < j → step x z → inside j z
  flip : ∀ {x y}, rel x y → rel y x
  project : ∀ {x y z}, rel x y → step x z → ∃ w, step y w ∧ rel z w

variable {α : Type} {V : View α} {k e n : Nat} {x y : α}

def Separate (V : View α) (k : Nat) : Prop :=
  ∀ (x y : α), V.idx x = k → V.inside k x → V.inside k y → V.rel x y → V.idx y = k

/-- A walk can revisit any root up to k, including k itself. -/
inductive Path (V : View α) (k e : Nat) : Nat → α → Prop where
  | done {x : α} : V.idx x = e → Path V k e 0 x
  | more {n : Nat} {x z : α} : V.idx x ≤ k → V.step x z → Path V k e n z → Path V k e (n+1) x

theorem transport (higher : ∀ l, k < l → Separate V l) (later : k < e)
    (path : Path V k e n x) (hx : V.inside (k+1) x) (hy : V.inside (k+1) y)
    (eq : V.rel x y) : Path V k e n y := by
  have up : ∀ {v l}, V.inside (k+1) v → k < l → V.inside l v := by
    intro v l mem gt
    rcases Nat.eq_or_lt_of_le gt with h | h
    · exact h ▸ mem
    exact V.grow h mem
  induction path generalizing y with
  | done last =>
    exact .done (higher e later _ _ last (up hx later) (up hy later) eq)
  | more ix step _ ih =>
    have iy : V.idx y ≤ k := by
      apply Nat.le_of_not_lt
      intro gt
      have f := higher _ gt _ _ rfl (up hy gt) (up hx gt) (V.flip eq)
      exact Nat.not_le_of_lt gt (f ▸ ix)
    obtain ⟨w, move, fw⟩ := V.project eq step
    exact .more iy move (ih (V.stable hx (Nat.lt_succ_of_le ix) step)
      (V.stable hy (Nat.lt_succ_of_le iy) move) fw)

/-- first is obtained from the selected occurrence on a formal parameter.
    For uniform, a path either works at every assigned start or enters
    the original parameter, leaving a shorter path from another member. -/
structure Exit (V : View α) (k e : Nat) : Prop where
  later : k < e
  absent : ∀ {x}, V.inside k x → V.idx x ≠ e
  first : ∀ {s}, V.inside k s → V.idx s = k → ∃ n, Path V k e n s
  uniform : ∀ {x n}, V.inside k x → V.idx x = k → Path V k e n x →
    (∀ {s}, V.inside k s → V.idx s = k → Path V k e n s) ∨
    ∃ m z, m < n ∧ V.inside k z ∧ Path V k e m z

theorem shorten (a : Exit V k e) (hx : V.inside k x) (low : V.idx x ≠ k)
    (path : Path V k e n x) : ∃ m z, m < n ∧ V.inside k z ∧ Path V k e m z := by
  cases path with
  | done last => exact (a.absent hx last).elim
  | more ix step rest =>
    exact ⟨_, _, Nat.lt_succ_self _, V.stable hx (Nat.lt_of_le_of_ne ix low) step, rest⟩

theorem lift (a : Exit V k e) (higher : ∀ l, k < l → Separate V l) :
    Separate V k := by
  intro s t tag hs ht eq
  by_cases good : V.idx t = k
  · exact good
  obtain ⟨n,path⟩ := a.first hs tag
  have reduce : ∀ {x n}, V.inside k x → Path V k e n x →
      ∃ m z, m < n ∧ V.inside k z ∧ Path V k e m z := by
    intro x n hx walk
    by_cases same : V.idx x = k
    · rcases a.uniform hx same walk with all | short
      · have p := transport higher a.later (all hs tag)
          (V.grow (Nat.lt_succ_self k) hs) (V.grow (Nat.lt_succ_self k) ht) eq
        exact shorten a ht good p
      exact short
    exact shorten a hx same walk
  have noPath : ∀ n x, V.inside k x → Path V k e n x → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx walk
      obtain ⟨m,z,smaller,mem,next⟩ := reduce hx walk
      exact ih m smaller z mem next
  exact (noPath n s hs path).elim

theorem descent {b c : Nat}
    (inert : ∀ l, c < l → Separate V l)
    (make : ∀ l, b ≤ l → l ≤ c → ∃ e, Exit V l e)
    (start : b ≤ k) : Separate V k := by
  suffices ∀ n l, b ≤ l → c < l+n → Separate V l from
    this (c+1) k start (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _))
  intro n
  induction n with
  | zero => exact fun l _ h => inert l h
  | succ n ih =>
    intro l bl h
    rcases Nat.lt_or_ge c l with gt | le
    · exact inert l gt
    obtain ⟨e,a⟩ := make l bl le
    refine lift a ?_
    intro j lj
    exact ih j (Nat.le_trans bl (Nat.le_of_lt lj))
      (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_of_eq (Nat.succ_add l n).symm)
        (Nat.add_le_add_right lj n)))

/-- Use none for the rigid hole and some for every other context. Ground layers are allowed.
    A projection before reaching the hole has a uniform successor.
    One actual path from the top layer on an inert parameter suffices. -/
structure Templates (V : View α) (k : Nat) where
  Proper : Type
  Param : Type
  inst : Option Proper → Param → α
  top : Proper
  factor : ∀ {x}, V.inside k x → V.idx x = k →
    ∃ p, x = inst (some top) p ∧ V.inside k (inst none p)
  root : ∀ {f} p q, V.idx (inst (some f) p) = V.idx (inst (some f) q)
  move : ∀ {f p y}, V.step (inst (some f) p) y →
    ∃ g, y = inst g p ∧ ∀ q, V.step (inst (some f) q) (inst g q)

variable (A : Templates V k)

/-- Either the same length works for every parameter or the remaining
    path starts at the parameter. Only the bare hole can keep the length. -/
theorem instantiate {f : Option A.Proper} {p : A.Param}
    (path : Path V k e n (A.inst f p)) :
    (∀ q, Path V k e n (A.inst f q)) ∨
    ∃ m, m ≤ n ∧ (f ≠ none → m < n) ∧ Path V k e m (A.inst none p) := by
  induction n generalizing f with
  | zero =>
    cases f with
    | none => exact .inr ⟨0, .refl, fun falsehood => (falsehood rfl).elim, path⟩
    | some g =>
      cases path with
      | done atEnd => exact .inl fun q => .done ((A.root (f := g) q p).trans atEnd)
  | succ n ih =>
    cases f with
    | none => exact .inr ⟨_, .refl, fun falsehood => (falsehood rfl).elim, path⟩
    | some f =>
      cases path with
      | more tag step rest =>
        obtain ⟨g, rfl, movement⟩ := A.move step
        rcases ih rest with all | ⟨m,le,_,tail⟩
        · exact .inl fun q => .more
            (Nat.le_trans (Nat.le_of_eq (A.root (f := f) q p)) tag) (movement q) (all q)
        exact .inr ⟨m, Nat.le_succ_of_le le, fun _ => Nat.lt_succ_of_le le, tail⟩

theorem fromTemplate {p : A.Param} (later : k < e)
    (absent : ∀ {x}, V.inside k x → V.idx x ≠ e)
    (inert : ∀ m, ¬ Path V k e m (A.inst none p))
    (one : Path V k e n (A.inst (some A.top) p)) : Exit V k e := by
  refine ⟨later, absent, ?_, ?_⟩
  · intro s hs tag
    obtain ⟨q,rfl,_⟩ := A.factor hs tag
    rcases instantiate A one with all | ⟨m,_,_,tail⟩
    · exact ⟨n,all q⟩
    exact (inert m tail).elim
  · intro x j hx tag walk
    obtain ⟨q,rfl,small⟩ := A.factor hx tag
    rcases instantiate A walk with all | ⟨m,_,drop,tail⟩
    · left
      intro s hs atK
      obtain ⟨r,rfl,_⟩ := A.factor hs atK
      exact all r
    exact .inr ⟨m, _, drop (fun h => nomatch h), small, tail⟩

#print axioms instantiate
#print axioms fromTemplate

#print axioms transport
#print axioms shorten
#print axioms lift
#print axioms descent

end SoleUniformShortest
