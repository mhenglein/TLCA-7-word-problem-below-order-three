/-!
The abstract equations of §§3,5 of 2026-12-14-sole-uniform-difference.md.
For any successor function and Boolean tests, conversion is the least
congruence containing the two ground equations. The selected query is
equivalent to the existence of a finite successful test on the orbit.
-/
namespace SoleUniformDifference

inductive Term
  | d
  | A : Nat → Term
  | B : Nat → Term
  | J : Term → Term → Term

open Term

structure Data where
  next : Nat → Nat
  test : Nat → Bool

variable (D : Data)

def branch (k : Nat) : Term :=
  if D.test k then B (D.next k) else J (A (D.next k)) d

def lhs (k : Nat) : Term :=
  J (A (D.next k)) (J (B (D.next k)) (B (D.next k)))

def rhs (k : Nat) : Term :=
  J (J (A (D.next k)) (J (B (D.next k)) (branch D k))) d

inductive Conv : Term → Term → Prop
  | same (t) : Conv t t
  | flip {x y} : Conv x y → Conv y x
  | chain {x y z} : Conv x y → Conv y z → Conv x z
  | pair {x y z w} : Conv x z → Conv y w → Conv (J x y) (J z w)
  | atA (k) : Conv (A k) (lhs D k)
  | atB (k) : Conv (B k) (rhs D k)

inductive Red : Term → Term → Prop
  | same (t) : Red t t
  | pair {x y z w} : Red x z → Red y w → Red (J x y) (J z w)
  | atA {k z} : Red (lhs D k) z → Red (A k) z
  | atB {k z} : Red (rhs D k) z → Red (B k) z

variable {D} {x y z : Term}

theorem Red.trans (h : Red D x y) (g : Red D y z) : Red D x z := by
  induction h generalizing z with
  | same => exact g
  | pair a b ia ib =>
    cases g with
    | same => exact .pair a b
    | pair m n => exact .pair (ia m) (ib n)
  | atA _ ih => exact .atA (ih g)
  | atB _ ih => exact .atB (ih g)

def Join (D : Data) (x y : Term) : Prop := ∃ v, Red D x v ∧ Red D y v

theorem diamond (h : Red D x y) (g : Red D x z) : Join D y z := by
  induction h generalizing z with
  | same => exact ⟨_, g, .same _⟩
  | pair a b ia ib =>
    cases g with
    | same => exact ⟨_, .same _, .pair a b⟩
    | pair m n =>
      obtain ⟨u,h₁,h₂⟩ := ia m
      obtain ⟨v,g₁,g₂⟩ := ib n
      exact ⟨J u v, .pair h₁ g₁, .pair h₂ g₂⟩
  | atA h ih =>
    cases g with
    | same => exact ⟨_, .same _, .atA h⟩
    | atA a => exact ih a
  | atB h ih =>
    cases g with
    | same => exact ⟨_, .same _, .atB h⟩
    | atB a => exact ih a

theorem toJoin (h : Conv D x y) : Join D x y := by
  induction h with
  | same => exact ⟨_, .same _, .same _⟩
  | flip _ ih =>
    obtain ⟨w,a,b⟩ := ih
    exact ⟨w,b,a⟩
  | chain _ _ ih ig =>
    obtain ⟨_,a,b⟩ := ih
    obtain ⟨_,c,e⟩ := ig
    obtain ⟨v,p,q⟩ := diamond b c
    exact ⟨v, a.trans p, e.trans q⟩
  | pair _ _ ih ig =>
    obtain ⟨u,a,b⟩ := ih
    obtain ⟨v,c,e⟩ := ig
    exact ⟨J u v, .pair a c, .pair b e⟩
  | atA => exact ⟨_, .atA (.same _), .same _⟩
  | atB => exact ⟨_, .atB (.same _), .same _⟩

theorem redJ {x y v} (h : Red D (J x y) v) :
    ∃ p q, v = J p q ∧ Red D x p ∧ Red D y q := by
  cases h with
  | same => exact ⟨_,_,rfl,.same _,.same _⟩
  | pair a b => exact ⟨_,_,rfl,a,b⟩

def nodes : Term → Nat
  | J x y => nodes x + nodes y + 1
  | _ => 1

def walk (D : Data) : Nat → Nat → Nat
  | 0, k => k
  | n+1, k => walk D n (D.next k)

theorem splitJ {x y p q} (h : Red D (J x y) (J p q)) :
    Red D x p ∧ Red D y q := by
  cases h with
  | same => exact ⟨.same _, .same _⟩
  | pair a b => exact ⟨a,b⟩

theorem drop {k v} (fail : D.test k = false)
    (a : Red D (B k) v) (b : Red D (J (A k) d) v) :
    ∃ w, nodes w < nodes v ∧ Red D (B (D.next k)) w ∧
      Red D (J (A (D.next k)) d) w := by
  obtain ⟨p,q,rfl,u,_⟩ := redJ b
  have c : Red D (rhs D k) (J p q) := by cases a with | atB h => exact h
  obtain ⟨l,r,rfl,_,g⟩ := redJ (splitJ c).1
  have m : Red D (lhs D k) (J l r) := by cases u with | atA h => exact h
  obtain ⟨s,t,rfl,_,e⟩ := redJ g
  have i := (splitJ (splitJ m).2).2
  refine ⟨t, ?_, i, ?_⟩
  · have h₁ : nodes t < nodes (J s t) := Nat.lt_succ_of_le (Nat.le_add_left _ _)
    have h₂ : nodes (J l (J s t)) < nodes (J (J l (J s t)) q) :=
      Nat.lt_succ_of_le (Nat.le_add_right _ _)
    exact Nat.lt_trans h₁ (Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_add_left _ _)) h₂)
  · unfold branch at e
    rw [fail] at e
    exact e

theorem finiteHit {k} (h : Conv D (B k) (J (A k) d)) :
    ∃ n, D.test (walk D n k) = true := by
  obtain ⟨v,a,b⟩ := toJoin h
  clear h
  suffices ∀ n w j, nodes w = n → Red D (B j) w → Red D (J (A j) d) w →
      ∃ m, D.test (walk D m j) = true from this _ v k rfl a b
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w j size left right
    cases ok : D.test j with
    | true => exact ⟨0,ok⟩
    | false =>
      obtain ⟨r,smaller,h₁,h₂⟩ := drop ok left right
      obtain ⟨m,h⟩ := ih (nodes r) (Nat.lt_of_lt_of_eq smaller size) r _ rfl h₁ h₂
      exact ⟨m+1,h⟩

theorem ofHit {n k} (h : D.test (walk D n k) = true) :
    Conv D (B k) (J (A k) d) := by
  induction n generalizing k with
  | zero =>
    change D.test k = true at h
    refine .chain (.atB k) (.pair ?_ (.same _))
    unfold branch
    rw [h]
    exact .flip (.atA k)
  | succ n ih =>
    have aux : Conv D (branch D k) (B (D.next k)) := by
      cases ok : D.test k with
      | true =>
        unfold branch
        rw [ok]
        exact .same _
      | false =>
        unfold branch
        rw [ok]
        exact .flip (ih (k := D.next k) h)
    exact .chain (.atB k)
      (.pair (.chain (.pair (.same _) (.pair (.same _) aux)) (.flip (.atA k))) (.same _))

theorem query (D : Data) (k : Nat) :
    Conv D (B k) (J (A k) d) ↔ ∃ n, D.test (walk D n k) = true := by
  exact ⟨finiteHit, fun ⟨_,h⟩ => ofHit h⟩

#print axioms Red.trans
#print axioms diamond
#print axioms toJoin
#print axioms redJ
#print axioms splitJ
#print axioms drop
#print axioms finiteHit
#print axioms ofHit
#print axioms query

end SoleUniformDifference
