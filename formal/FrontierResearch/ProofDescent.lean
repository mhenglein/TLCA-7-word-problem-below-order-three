/-! Separate an indexed root by descending from a finite proof ceiling.
A walk can return to the starting class, even on a different representative. -/
namespace FrontierResearch.ProofDescent

variable {α : Type}

structure View (α : Type) where
  index : α → Nat
  small : Nat → α → Prop
  grow : ∀ {k l x}, k < l → small k x → small l x
  rel : α → α → Prop
  flip : ∀ {x y}, rel x y → rel y x
  chain : ∀ {x y z}, rel x y → rel y z → rel x z

variable {V : View α} {k c : Nat} {s x y : α}

/-- Only the root index is forced. Small terms may have index above k. -/
def Separate (V : View α) (k : Nat) : Prop :=
  ∀ (s t : α), V.index s = k → V.small k s → V.small k t → V.rel s t → V.index t = k

/-- Every step projects the two sides together. Below k a matching small
    side stays small. A match at k is a return to the starting class.
    The final index is absent from the small set, which can contain larger indices. -/
inductive Walk (V : View α) (k : Nat) (s : α) : α → Prop where
  | stop {x : α} (higher : k < V.index x) (inside : V.small (V.index x) x)
      (outside : ∀ {y}, V.small k y → V.index y ≠ V.index x) : Walk V k s x
  | step {x : α} (bound : V.index x ≤ k) (inside : ∀ {l}, k < l → V.small l x)
      (back : ∀ {y}, V.rel x y → V.index y = k → V.rel x s)
      (next : α → α)
      (project : ∀ {y}, V.rel x y → V.rel (next x) (next y))
      (keep : ∀ {y}, V.rel x y → V.small k y → V.index y < k → V.small k (next y))
      (rest : Walk V k s (next x)) : Walk V k s x

/-- A larger index on the other side would already force that index here. -/
theorem below (higher : ∀ {l}, k < l → Separate V l)
    (bound : V.index x ≤ k) (inside : ∀ {l}, k < l → V.small l x)
    (sy : V.small k y) (e : V.rel x y) : V.index y ≤ k := by
  apply Nat.le_of_not_lt
  intro h
  have f := higher h y x rfl (V.grow h sy) (inside h) (V.flip e)
  exact Nat.not_le_of_lt h (f ▸ bound)

/-- If the start has a lower representative, reuse it at every return.
    A small counterpart would survive the walk, impossible at its end. -/
theorem impossible (higher : ∀ {l}, k < l → Separate V l)
    (low : ∃ t, V.rel s t ∧ V.small k t ∧ V.index t < k)
    (walk : Walk V k s x) (sy : V.small k y) (e : V.rel x y) : False := by
  induction walk generalizing y with
  | stop h inside outside =>
    have f := higher h _ y rfl inside (V.grow h sy) e
    exact outside sy f
  | step bound inside back next project keep _ ih =>
    rcases Nat.lt_or_eq_of_le (below higher bound inside sy e) with lt | eq
    · exact ih (keep e sy lt) (project e)
    · obtain ⟨t, et, st, lt⟩ := low
      have a := V.chain (back e eq) et
      exact ih (keep a st lt) (project a)

theorem lift (higher : ∀ {l}, k < l → Separate V l)
    (make : ∀ {s}, V.index s = k → V.small k s → Walk V k s s) : Separate V k := by
  intro s t hs ss st e
  have b := below higher (Nat.le_of_eq hs) (fun h => V.grow h ss) st e
  rcases Nat.lt_or_eq_of_le b with lt | eq
  · exact (impossible higher ⟨t, e, st, lt⟩ (make hs ss) st e).elim
  · exact eq

/-- c bounds only the active equations of this proof. The starting
    threshold b does not depend on c. -/
theorem descent {b : Nat}
    (inert : ∀ {l}, c < l → Separate V l)
    (make : ∀ {l s}, b ≤ l → l ≤ c → V.index s = l → V.small l s → Walk V l s s)
    (start : b ≤ k) : Separate V k := by
  suffices ∀ n l, b ≤ l → c < l + n → Separate V l from
    this (c+1) k start (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _))
  intro n
  induction n with
  | zero => exact fun _ _ h => inert h
  | succ n ih =>
    intro l bl h
    rcases Nat.lt_or_ge c l with lt | le
    · exact inert lt
    · refine lift (fun {j} lj => ?_) (make bl le)
      apply ih j (Nat.le_trans bl (Nat.le_of_lt lj))
      exact Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_of_eq (Nat.succ_add l n).symm)
        (Nat.add_le_add_right lj n))

namespace Example

/-- A return with a changed bit, then a jump of two. The small set
    includes the intermediate index k+1. -/
def counter : View (Nat × Bool) where
  index := Prod.fst
  small k x := x.1 ≤ k+1
  grow h a := Nat.le_trans a (Nat.succ_le_succ (Nat.le_of_lt h))
  rel x y := x.1 = y.1
  flip := Eq.symm
  chain := Eq.trans

theorem twoSteps (s : Nat × Bool) : Walk counter s.1 s s := by
  let tag : Nat × Bool → Nat × Bool := fun a => (a.1, !a.2)
  let jump : Nat × Bool → Nat × Bool := fun a => (a.1+2, a.2)
  refine .step (Nat.le_refl _) (fun h => Nat.le_succ_of_le (Nat.le_of_lt h))
    (fun _ _ => rfl) tag (fun h => h) (fun _ h _ => h) ?_
  refine .step (Nat.le_refl _) (fun h => Nat.le_succ_of_le (Nat.le_of_lt h))
    (fun _ _ => rfl) jump (fun h => congrArg (· + 2) h)
    (fun _ _ h => Nat.succ_le_succ h) ?_
  exact .stop (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (Nat.le_succ _)
    (fun h => Nat.ne_of_lt (Nat.succ_le_succ h))

theorem useDescent (k c : Nat) : Separate counter k := by
  refine descent (c := c) (b := 0) ?_ ?_ (Nat.zero_le k)
  · intro l _ s t e _ _ h
    exact Eq.trans (Eq.symm h) e
  · intro l s _ _ e _
    subst l
    exact twoSteps s

/-- A real alias to a smaller root is incompatible with such a walk.
    Index 2 has alias 1. Every larger class is a singleton. -/
def collapse : View Nat where
  index n := n
  small k n := n ≤ k
  grow h a := Nat.le_trans a (Nat.le_of_lt h)
  rel a b := ∀ l, 2 < l → (a = l ↔ b = l)
  flip e l h := (e l h).symm
  chain e f l h := (e l h).trans (f l h)

theorem alias : collapse.rel 2 1 ∧ ¬ Walk collapse 2 2 2 := by
  have eq : collapse.rel 2 1 := fun _ h =>
    ⟨fun e => (Nat.ne_of_lt h e).elim,
     fun e => (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self 1) h) e).elim⟩
  have above : ∀ {l}, 2 < l → Separate collapse l :=
    fun {l} h _ _ a _ _ e => (e l h).mp a
  exact ⟨eq, fun w => impossible above ⟨1, eq, Nat.le_succ 1, Nat.lt_succ_self 1⟩
    w (y := 1) (Nat.le_succ 1) eq⟩

/-- The small set at k also admits 4. At k = 2 the walk can end at 3. -/
def gap : View Nat where
  index n := n
  small k n := n ≤ k ∨ n = 4
  grow h a := a.imp_left (fun b => Nat.le_trans b (Nat.le_of_lt h))
  rel := Eq
  flip := Eq.symm
  chain := Eq.trans

theorem skip : Walk gap 2 2 2 ∧ gap.small 2 4 ∧ 3 < gap.index 4 := by
  refine ⟨?_, Or.inr rfl, Nat.lt_succ_self _⟩
  refine .step (Nat.le_refl _) (fun h => Or.inl (Nat.le_of_lt h))
    (fun _ _ => rfl) Nat.succ (fun e => congrArg Nat.succ e)
    (fun _ _ h => Or.inl h) ?_
  refine .stop (Nat.lt_succ_self 2) (Or.inl (Nat.le_refl _)) ?_
  intro y sy e
  change y = 3 at e
  subst y
  exact sy.elim (Nat.not_succ_le_self 2) (Nat.ne_of_lt (Nat.lt_succ_self 3))

/-- An endpoint already admitted at level 3 cannot be used in the same way. -/
theorem present : gap.small 3 4 ∧ ¬ (∀ y, gap.small 3 y → gap.index y ≠ 4) := by
  exact ⟨Or.inr rfl, fun h => h 4 (Or.inr rfl) rfl⟩

end Example
end FrontierResearch.ProofDescent
