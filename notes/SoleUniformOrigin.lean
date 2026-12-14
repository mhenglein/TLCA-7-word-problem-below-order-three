/-!
High observations are on strictly smaller arguments. Ordinary terms are
encoded as trees. The right count at a fork records the unstripped
positive prefix, with zero in the other cases. The concrete openings
supply the two growth bounds in Rules and the exposure invariance
used in nonreturn.
-/
namespace SoleUniformOrigin

inductive Tree where
  | atom (id : Nat)
  | name (id count : Nat) (arg : Tree)
  | fork (left : Tree) (count : Nat) (right : Tree)

open Tree

def nodes : Tree → Nat
  | atom _ => 1
  | name _ _ x => nodes x + 1
  | fork x _ y => nodes x + nodes y + 1

def Good (b k : Nat) : Tree → Prop
  | atom _ => True
  | name _ p x => (k < p → nodes x < b) ∧ Good b k x
  | fork x p y => Good b k x ∧ (k < p → nodes y < b) ∧ Good b k y

variable {b k j n r a p : Nat} {x y z t : Tree}

theorem init (h : nodes x ≤ b) : Good b k x := by
  induction x with
  | atom => exact True.intro
  | name i p x ih =>
    change nodes x + 1 ≤ b at h
    exact ⟨fun _ => h, ih (Nat.le_of_succ_le h)⟩
  | fork x p y lx ly =>
    change nodes x + nodes y + 1 ≤ b at h
    have sx := Nat.lt_of_le_of_lt (Nat.le_add_right (nodes x) (nodes y)) h
    have sy := Nat.lt_of_le_of_lt (Nat.le_add_left (nodes y) (nodes x)) h
    exact ⟨lx (Nat.le_of_lt sx), fun _ => sy, ly (Nat.le_of_lt sy)⟩

theorem raise (g : Good b k x) (h : k ≤ j) : Good b j x := by
  induction x with
  | atom => exact True.intro
  | name i p x ih =>
    exact ⟨fun l => g.1 (Nat.lt_of_le_of_lt h l), ih g.2⟩
  | fork x p y lx ly =>
    exact ⟨lx g.1, fun l => g.2.1 (Nat.lt_of_le_of_lt h l), ly g.2.2⟩

inductive Spine (x : Tree) : Tree → Prop where
  | here : Spine x x
  | next {l p u} : Spine x l → Spine x (fork l p u)

structure Rules where
  B : Nat
  ground : Nat → Tree → Prop
  body : Nat → Nat → Tree → Tree → Prop
  free : Nat → Nat → Prop
  low : ∀ {a t b}, ground a t → Good b B t
  use : ∀ {a p x t b k}, body a p x t → B ≤ k →
    Good b k (name a p x) → Good b (k+B) t
  path : ∀ {a p x t}, body a p x t → Spine x t

inductive Left (S : Rules) : Tree → Tree → Prop where
  | left {x p y : _} : Left S (fork x p y) x
  | inert {a p x : _} : S.free a p → Left S (name a p x) x
  | ground {a l p u y : _} : S.ground a (fork l p u) →
      Left S (fork l p u) y → Left S (atom a) y
  | expand {a p x l i u y : _} : S.body a p x (fork l i u) →
      Left S (fork l i u) y → Left S (name a p x) y

inductive Run (S : Rules) : Tree → Nat → Tree → Prop where
  | nil {x : _} : Run S x 0 x
  | more {x y n z : _} : Left S x y → Run S y n z → Run S x (n+1) z

variable {S : Rules}

theorem split (s : Spine x t) (g : Good b k t) (w : Run S t n z) :
    Good b k z ∨ ∃ j, j ≤ n ∧ Run S x j z := by
  induction s generalizing n with
  | here => exact Or.inr ⟨n,Nat.le_refl _,w⟩
  | next s ih =>
    cases w with
    | nil => exact Or.inl g
    | more step tail =>
      cases step
      rcases ih g.1 tail with h|⟨j,lt,r⟩
      · exact Or.inl h
      · exact Or.inr ⟨j,Nat.le.step lt,r⟩

theorem run (h : S.B ≤ k) (g : Good b k x) (w : Run S x n z) :
    Good b (k+S.B) z := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases w with
    | nil => exact raise g (Nat.le_add_right _ _)
    | more step tail =>
      cases step with
      | left => exact ih _ (Nat.lt_succ_self _) g.1 tail
      | inert => exact ih _ (Nat.lt_succ_self _) g.2 tail
      | ground m e =>
        cases e
        exact ih _ (Nat.lt_succ_self _) (raise (S.low m).1 h) tail
      | expand m e =>
        cases e
        have gd := S.use m h g
        cases S.path m with
        | here => exact ih _ (Nat.lt_succ_self _) g.2.1 tail
        | next s =>
          rcases split s gd.1 tail with done|⟨j,le,t⟩
          · exact done
          · exact ih j (Nat.lt_succ_of_le le) g.2 t

/-- At a right edge record the count before stripping. -/
inductive Right (S : Rules) : Tree → Nat → Tree → Prop where
  | literal {l p y : _} : Right S (fork l p y) p y
  | base {a l p y : _} : S.ground a (fork l p y) → Right S (atom a) p y
  | body {a i x l p y : _} : S.body a i x (fork l p y) → Right S (name a i x) p y

theorem move (h : S.B ≤ k) (g : Good b k x) (w : Right S x p y) :
    Good b (k+S.B) y ∧ (k+S.B < p → nodes y < b) := by
  cases w with
  | literal =>
    have t := raise g (Nat.le_add_right k S.B)
    exact ⟨t.2.2,t.2.1⟩
  | base m =>
    have t := raise (S.low (b := b) m) (Nat.le_add_left S.B k)
    exact ⟨t.2.2,t.2.1⟩
  | body m =>
    have t := S.use m h g
    exact ⟨t.2.2,t.2.1⟩

/-- A sequence of left runs interspersed with right choices. -/
inductive View (S : Rules) : Tree → Nat → Nat → Tree → Prop where
  | stop {x n a p y : _} : Run S x n (name a p y) → S.free a p → View S x 0 p y
  | read {x n t p y : _} : Run S x n t → Right S t p y → View S x 1 p y
  | more {x n t i u r p y : _} : Run S x n t → Right S t i u →
      View S u r p y → View S x (r+1) p y

theorem small (h : S.B ≤ k) (g : Good b k x) (w : View S x r p y)
    (big : k + S.B * (2*r+1) < p) : nodes y < b := by
  induction w generalizing k with
  | stop a _ =>
    have t := run h g a
    exact t.1 (by rw [Nat.mul_one] at big; exact big)
  | read a e =>
    have t := move (Nat.le_add_left S.B k) (run h g a) e
    apply t.2
    rw [Nat.mul_succ S.B 2, Nat.mul_two, ← Nat.add_assoc, ← Nat.add_assoc] at big
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) big
  | more a e _ ih =>
    have t := move (Nat.le_add_left S.B k) (run h g a) e
    apply ih (Nat.le_add_left _ _) t.1
    rw [Nat.mul_succ 2, Nat.add_right_comm _ 2 1, Nat.mul_add, Nat.mul_two,
        ← Nat.add_assoc, Nat.add_right_comm k, ← Nat.add_assoc k S.B] at big
    exact big

theorem origin (w : View S x r p y) (big : S.B * (2*r+2) < p) :
    nodes y < nodes x := by
  apply small (Nat.le_refl _) (init (Nat.le_refl _)) w
  rw [Nat.mul_succ S.B (2*r+1)] at big
  exact Nat.add_comm _ _ ▸ big

/-- Project the same observation from a minimum-size representative.
    Transport only needs to recover some member of the initial class. -/
theorem nonreturn (C : Tree → Prop) (m : C t)
    (least : ∀ v, C v → nodes t ≤ nodes v)
    (back : ∀ v, C v → ∃ y, View S v r p y ∧ C y)
    (big : S.B * (2*r+2) < p) : False := by
  obtain ⟨u,path,mem⟩ := back t m
  exact (Nat.not_lt_of_ge (least _ mem)) (origin path big)

#print axioms split
#print axioms run
#print axioms move
#print axioms small
#print axioms origin
#print axioms nonreturn

end SoleUniformOrigin
