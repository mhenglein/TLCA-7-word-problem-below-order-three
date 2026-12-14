import FrontierResearch.ManyExits

/-! Follow the same finite address on both sides of an equality.
    Only a child choice requires avoidance. Opening a marker costs no address bit. -/
namespace FrontierResearch.ExitTrace

open SingleExit SingleExit.Tree
open ManyExits (Avoid Route)

inductive Walk (R : Rules) (B : Region) : Tree → List Bool → Tree → Prop where
  | stop : Walk R B a [] a
  | follow : Walk R B (R i) w u → Walk R B (mark i) w u
  | left : Avoid R B a → Walk R B a w u → Walk R B (pair a b) (false :: w) u
  | right : Avoid R B b → Walk R B b w u → Walk R B (pair a b) (true :: w) u

variable {R : Rules} {B S : Region} {a b s t u : Tree} {w : List Bool} {z : Nat}

theorem avoid (p : Compare R S a b) (h : Avoid R B a) : Avoid R B b :=
  fun i hi e => h i hi (.trans (includeRules (compare_iff.mpr p)) e)

/-- A single bound works for every address. A target marker is preserved literally
    unless its rule is permitted and its index is within the finite comparison. -/
theorem project (p : Compare R S s t) (B : Region) :
    ∃ m, ∀ {w u}, Walk R B s w u →
      ∃ v, Walk R B t w v ∧ Equal R all u v ∧
        ∀ i, u = mark i → (S i ∧ i ≤ m) ∨ v = mark i := by
  induction p with
  | refl => exact ⟨0, fun h => ⟨_, h, .refl _, fun _ e => .inr e⟩⟩
  | @left i t hi p ih =>
    obtain ⟨m,f⟩ := ih
    refine ⟨i+m, ?_⟩
    intro w u h
    cases h with
    | stop =>
      refine ⟨_, .stop, includeRules (compare_iff.mpr (.left hi p)), ?_⟩
      rintro j e
      cases e
      exact .inl ⟨hi, Nat.le_add_right i m⟩
    | follow q =>
      obtain ⟨v,r,e,k⟩ := f q
      refine ⟨v,r,e,fun j hj => ?_⟩
      exact (k j hj).imp_left (fun b => ⟨b.1, Nat.le_trans b.2 (Nat.le_add_left m i)⟩)
  | right _ _ ih =>
    obtain ⟨m,f⟩ := ih
    refine ⟨m, ?_⟩
    intro w u h
    obtain ⟨v,r,e,k⟩ := f h
    exact ⟨v,.follow r,e,k⟩
  | pair p q ih jh =>
    obtain ⟨m,f⟩ := ih
    obtain ⟨n,g⟩ := jh
    refine ⟨m+n, ?_⟩
    intro w u h
    cases h with
    | stop =>
      exact ⟨_,.stop,includeRules (compare_iff.mpr (.pair p q)),fun _ e => by cases e⟩
    | left h r =>
      obtain ⟨v,a,e,k⟩ := f r
      refine ⟨v,.left (avoid p h) a,e,fun j hj => ?_⟩
      exact (k j hj).imp_left (fun b => ⟨b.1, Nat.le_trans b.2 (Nat.le_add_right m n)⟩)
    | right h r =>
      obtain ⟨v,a,e,k⟩ := g r
      refine ⟨v,.right (avoid q h) a,e,fun j hj => ?_⟩
      exact (k j hj).imp_left (fun b => ⟨b.1, Nat.le_trans b.2 (Nat.le_add_left n m)⟩)

/-- In particular a proof using only rules other than z preserves the set
    of addresses reaching z. Take B empty for unrestricted walks. -/
theorem omitted (p : Equal R S s t) (hz : ¬ S z) (h : Walk R B s w (mark z)) :
    Walk R B t w (mark z) := by
  obtain ⟨_,f⟩ := project (compare_iff.mp p) B
  obtain ⟨v,r,_,k⟩ := f h
  have e := (k z rfl).resolve_left (fun g => hz g.1)
  exact e ▸ r

theorem forget (h : Walk R B s w u) (e : u = mark z) : Route R B z s := by
  induction h with
  | stop => rw [e]; exact .here
  | follow _ f => exact .follow (f e)
  | left h _ f => exact .left h (f e)
  | right h _ f => exact .right h (f e)

theorem address (h : Route R B z s) : ∃ w, Walk R B s w (mark z) := by
  induction h with
  | here => exact ⟨[], .stop⟩
  | follow _ f => exact f.elim fun _ r => ⟨_, .follow r⟩
  | left h _ f => exact f.elim fun _ r => ⟨_, .left h r⟩
  | right h _ f => exact f.elim fun _ r => ⟨_, .right h r⟩

def Escapes (R : Rules) (S B : Region) (s : Tree) :=
  ∀ n, ∃ z, n < z ∧ ¬ S z ∧ ¬ B z ∧ Route R B z s

/-- In particular the starting term can be the last visited representative
    of an exit. It does not have to be obtained by opening the exit at its root. -/
theorem transfer (p : Equal R all s t) (h : Escapes R S B s) : Escapes R S B t := by
  obtain ⟨m,f⟩ := project (compare_iff.mp p) B
  intro n
  obtain ⟨z,hz,out,ne,r⟩ := h (m+n)
  obtain ⟨_,a⟩ := address r
  obtain ⟨_,b,_,k⟩ := f a
  have big := Nat.lt_of_le_of_lt (Nat.le_add_right m n) hz
  exact ⟨z,Nat.lt_of_le_of_lt (Nat.le_add_left n m) hz,out,ne,
    forget b ((k z rfl).resolve_left (fun l => (Nat.not_le_of_lt big) l.2))⟩

namespace Example

def none : Region := fun _ => False
def rule : Rules := fun _ => pair (mark 1) (atom 0)

theorem openFirst : Walk rule none (mark 0) [false] (mark 1) :=
  .follow (.left (fun _ h => h.elim) .stop)

theorem same : Walk rule none (rule 0) [false] (mark 1) :=
  omitted (S := fun i => i = 0) (.rule rfl) (by decide) openFirst

/-- If the proof uses the target rule, equality need not preserve a literal hit. -/
theorem changed : Equal rule all (mark 0) (rule 0) ∧ Walk rule none (mark 0) [] (mark 0)
    ∧ ¬ Walk rule none (rule 0) [] (mark 0) := by
  refine ⟨.rule trivial, .stop, ?_⟩
  intro h
  change Walk rule none (.pair _ _) [] (mark 0) at h
  cases h

open ManyExits.Example (base exits fork valid)

/-- The same escape property after two openings, one below the root. -/
theorem deeper : Escapes fork base exits (pair (fork 3) (atom 0)) := by
  have p : Equal fork all (mark 1) (pair (fork 3) (atom 0)) :=
    .trans (.rule trivial) (.pair (.rule trivial) (.refl _))
  exact transfer p (valid.escapes 1 (.inl rfl))

end Example

end FrontierResearch.ExitTrace
