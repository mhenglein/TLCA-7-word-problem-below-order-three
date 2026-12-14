import FrontierResearch.SingleExit

/-! Follow one child at a time past a set of boundary markers.
    The bound in the proof comes from a finite comparison, not from the rules. -/
namespace FrontierResearch.ManyExits

open SingleExit SingleExit.Tree

def Inside (S B : Region) : Tree → Prop
  | .mark i => S i ∨ B i
  | .atom _ => True
  | .pair a b => Inside S B a ∧ Inside S B b

/-- A marker at the root, if present, must have a retained rule. -/
def Clear (S : Region) (t : Tree) := ∀ i, t = mark i → S i

def Avoid (R : Rules) (B : Region) (t : Tree) :=
  ∀ i, B i → ¬ Equal R all t (mark i)

/-- At every child choice the selected tree must avoid all exits.
    A root opening by itself is not a child choice. -/
inductive Route (R : Rules) (B : Region) (z : Nat) : Tree → Prop where
  | here : Route R B z (.mark z)
  | follow : Route R B z (R i) → Route R B z (.mark i)
  | left : Avoid R B a → Route R B z a → Route R B z (.pair a b)
  | right : Avoid R B b → Route R B z b → Route R B z (.pair a b)

structure Boundary (R : Rules) (S B : Region) : Prop where
  closed : ∀ i, S i → Inside S B (R i)
  clear : ∀ i, S i → Clear S (R i)
  distinct : ∀ i j, B i → B j → Equal R all (mark i) (mark j) → i = j
  escapes : ∀ i, B i → ∀ m, ∃ z, m < z ∧ ¬ S z ∧ ¬ B z ∧ Route R B z (mark i)

variable {R : Rules} {S B : Region} {s t a b : Tree} {z i : Nat}

theorem Avoid.other (h : Avoid R B s) (p : Compare R all s t)
    (ht : Inside S B t) : Clear S t := by
  rintro j rfl
  exact ht.resolve_right (fun hj => h j hj (compare_iff.mpr p))

theorem confined (h : Boundary R S B) (p : Route R B z s)
    (hs : Inside S B s) (c : Clear S s) : S z ∨ B z := by
  induction p with
  | here => exact hs
  | @follow i _ ih =>
    have g := c i rfl
    exact ih (h.closed i g) (h.clear i g)
  | left a _ ih => exact ih hs.1 (a.other (.refl _) hs.1)
  | right b _ ih => exact ih hs.2 (b.other (.refl _) hs.2)

/-- A comparison with an inside expression, other than a bare exit,
    bounds the external markers that can be reached on the left. -/
theorem bound (h : Boundary R S B) (p : Compare R all s t) :
    ∃ m, ∀ z, m < z → Route R B z s → Inside S B t → Clear S t → S z ∨ B z := by
  induction p with
  | refl => exact ⟨0,fun _ _ r => confined h r⟩
  | @right i _ _ _ f =>
    obtain ⟨m,u⟩ := f
    refine ⟨m, ?_⟩
    intro z hz r _ c
    have g := c i rfl
    exact u z hz r (h.closed i g) (h.clear i g)
  | @left i _ _ _ f =>
    obtain ⟨m,u⟩ := f
    refine ⟨i+m, ?_⟩
    intro z hz r
    cases r with
    | here => exact (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right i m) hz)).elim
    | follow r => exact u _ (Nat.lt_of_le_of_lt (Nat.le_add_left m i) hz) r
  | pair p q f g =>
    obtain ⟨m,u⟩ := f
    obtain ⟨n,v⟩ := g
    refine ⟨m+n, ?_⟩
    intro z hz r ht _
    cases r with
    | left a r => exact u _ (Nat.lt_of_le_of_lt (Nat.le_add_right m n) hz) r ht.1 (a.other p ht.1)
    | right b r => exact v _ (Nat.lt_of_le_of_lt (Nat.le_add_left n m) hz) r ht.2 (b.other q ht.2)

theorem separate (h : Boundary R S B) (hi : B i) (ht : Inside S B t)
    (p : Compare R all (mark i) t) : t = mark i := by
  obtain ⟨m,f⟩ := bound h p
  obtain ⟨z,hz,out,ne,r⟩ := h.escapes i hi m
  have impossible : Clear S t → False := fun c => (f z hz r ht c).elim out ne
  cases t with
  | pair | atom => exact (impossible (by intro _ e; cases e)).elim
  | mark j =>
    rcases ht with g | g
    · exact (impossible (by rintro _ e; cases e; exact g)).elim
    · exact congrArg mark (h.distinct i j hi g (compare_iff.mpr p)).symm

theorem restrict (h : Boundary R S B) (p : Compare R all s t)
    (hs : Inside S B s) (ht : Inside S B t) : Compare R S s t := by
  induction p with
  | refl => exact .refl _
  | pair _ _ f g => exact .pair (f hs.1 ht.1) (g hs.2 ht.2)
  | left a p f =>
    rcases hs with hi | hi
    · exact .left hi (f (h.closed _ hi) ht)
    · cases separate h hi ht (.left a p)
      exact .refl _
  | right a p f =>
    rcases ht with hi | hi
    · exact .right hi (f hs (h.closed _ hi))
    · cases separate h hi hs (.left a p.symm)
      exact .refl _

theorem criterion (h : Boundary R S B) (hs : Inside S B s) (ht : Inside S B t) :
    Equal R all s t ↔ Equal R S s t :=
  ⟨fun p => compare_iff.mpr (restrict h (compare_iff.mp p) hs ht), includeRules⟩

namespace Example

def base : Region := fun i => i = 0
def exits : Region := fun i => i = 1 ∨ i = 2

/-- The two exits start disjoint chains, identified by their right atoms. -/
def fork : Rules
  | 0 => pair (mark 1) (mark 2)
  | i+1 => pair (mark (i+3)) (atom i)

theorem tag {a b : Tree} {i j : Nat}
    (p : Compare fork all (pair a (atom i)) (pair b (atom j))) : i = j := by
  cases p with
  | refl => rfl
  | pair _ q => cases q; rfl

theorem injective {i j : Nat} (p : Equal fork all (mark (i+1)) (mark (j+1))) :
    i = j := by
  have q : Compare fork all (fork (i+1)) (fork (j+1)) :=
    compare_iff.mp (.trans (.symm (.rule trivial)) (.trans p (.rule trivial)))
  exact tag q

theorem safe (i : Nat) : Avoid fork exits (mark (i+3)) := by
  intro j h p
  rcases h with rfl | rfl
  · exact Nat.ne_of_gt (Nat.succ_pos _) (injective p)
  · exact Nat.ne_of_gt (Nat.succ_pos _) (Nat.succ.inj (injective p))

theorem path (i m : Nat) :
    ∃ z, m + (i+3) ≤ z ∧ Route fork exits z (mark (i+1)) := by
  induction m generalizing i with
  | zero =>
    refine ⟨i+3, ?_, .follow (.left (safe i) .here)⟩
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | succ m f =>
    obtain ⟨z,hz,r⟩ := f (i+2)
    rw [Nat.succ_add]
    exact ⟨z,Nat.le_trans (Nat.le_succ _) hz,.follow (.left (safe i) r)⟩

theorem valid : Boundary fork base exits := by
  constructor
  · rintro i rfl
    exact ⟨.inr (.inl rfl),.inr (.inr rfl)⟩
  · rintro i rfl j h
    cases h
  · intro i j a b p
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> exact congrArg Nat.succ (injective p)
  · intro i a m
    have go : ∀ k, ∃ z, m < z ∧ ¬ base z ∧ ¬ exits z ∧ Route fork exits z (mark (k+1)) := by
      intro k
      obtain ⟨z,hz,r⟩ := path k m
      have hm := Nat.lt_of_le_of_lt (Nat.le_add_right m (k+2)) (Nat.lt_succ_self _)
      have ht := Nat.le_trans (Nat.le_add_left 3 k) (Nat.le_add_left (k+3) m)
      have gt : 2 < z := Nat.le_trans ht hz
      refine ⟨z,Nat.lt_of_lt_of_le hm hz,?_,?_,r⟩
      · exact Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 2) gt)
      · intro h
        exact h.elim (Nat.ne_of_gt (Nat.lt_trans (by decide : 1 < 2) gt)) (Nat.ne_of_gt gt)
    rcases a with rfl | rfl
    · exact go 0
    · exact go 1

theorem yes : Equal fork base (mark 0) (pair (mark 1) (mark 2)) :=
  (criterion (s := mark 0) (t := pair (mark 1) (mark 2)) valid (.inl rfl)
    ⟨.inr (.inl rfl),.inr (.inr rfl)⟩).mp (.rule trivial)

theorem no : ¬ Equal fork all (mark 1) (mark 2) := by
  intro h
  have eq := separate valid (i := 1) (.inl rfl) (t := mark 2) (.inr (.inr rfl)) (compare_iff.mp h)
  exact Nat.ne_of_gt (Nat.lt_succ_self 1) (Tree.mark.inj eq)

/-- Both exits can reach arbitrarily high markers, but the first path is
    forced through the other exit. Keeping only the base equation fails. -/
theorem unguarded :
    (∀ i, exits i → ∀ m, ∃ z, m < z ∧ 2 < z ∧ ∃ n, Hit SingleExit.Example.chain z (mark i) n) ∧
    Equal SingleExit.Example.chain all (mark 1) (pair (mark 2) (atom 1)) ∧
    ¬ Equal SingleExit.Example.chain base (mark 1) (pair (mark 2) (atom 1)) := by
  refine ⟨?_, .rule trivial, ?_⟩
  · intro i _ m
    have h := Nat.le_add_left (m+3) i
    exact ⟨i+(m+3), Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self m))) h,
      Nat.le_trans (Nat.le_add_left 3 m) h, m+3, SingleExit.Example.along i (m+3)⟩
  · intro p
    cases compare_iff.mp p with
    | left h _ => cases h

end Example

end FrontierResearch.ManyExits
