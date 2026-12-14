/-!
Rank transfer for the unary ceiling. The objects of type α are
comparisons (the pair of classes, with the system included).
Using one universe allows the comparison after a change of
ceiling to be in a different system. The hypotheses refer to
ordinary proof certificates of rank *at most* the given bound.
The concrete syntax, path classification and small-presentation
argument are separate.
-/
namespace SoleUniformUnaryPump

structure Proofs (α : Type) where
  same : α → Prop
  cert : α → Nat → Prop
  increase : ∀ {x i j}, cert x i → i ≤ j → cert x j
  trivial : ∀ {x n}, same x → cert x n

variable {α : Type} {D : Proofs α} {x y a b c : α} {n m k : Nat}

/-- A frame can be a node child repeated, an ordinary name or a
    prefix segment. It adds at most q, preserving old equalities. -/
structure Frame (D : Proofs α) (q : Nat) (a x : α) : Prop where
  keep : D.same a → D.same x
  use : ∀ {n}, D.cert a n → D.cert x (n+q)

/-- At an exposed node the two children have cheaper proofs. On the
    right delay a nonempty left walk either gives an old equality
    or decreases the rank again. -/
def Inside (D : Proofs α) (n : Nat) (a : α) :=
  D.same a ∨ ∃ m, m < n ∧ D.cert a m

def Pair (D : Proofs α) (a b x : α) :=
  ∀ {i j t}, i < t → j < t → D.cert a i → D.cert b j → D.cert x t

def Prior (D : Proofs α) (R : α → α → Prop) (n : Nat) :=
  ∀ {a b k}, R a b → k < n → D.cert a k → D.cert b k

/-- R connects an actual comparison to its symbolic comparison
    at the new separate ceiling. A compressed delay restores
    all its prefixes in at most one step and the raw root in one. -/
inductive Case (D : Proofs α) (R : α → α → Prop) (n : Nat) (x y : α) : Prop where
  | old : D.same y → Case D R n x y
  | fork {a b u v : α} {i j : Nat} :
      R a u → R b v → D.cert a i → D.cert b j → i < n → j < n →
      Pair D u v y → Case D R n x y
  | path {a u : α} {i q : Nat} :
      R a u → D.cert a i → i < n → i + q ≤ n → Frame D q u y →
      Case D R n x y
  | delay {a u v : α} {i : Nat} :
      R a u → Inside D i a → i < n → Frame D 1 u v → Frame D 1 v y →
      Case D R n x y

structure Lift (D : Proofs α) where
  R : α → α → Prop
  old : ∀ {x y}, R x y → D.same x → D.same y
  split : ∀ {x y n}, R x y → D.cert x n → Case D R n x y

variable (F : Lift D)

theorem rankStep (prior : Prior D F.R n) (z : Case D F.R n x y) :
    D.cert y n := by
  cases z with
  | old h => exact D.trivial h
  | fork p q h g l r join => exact join l r (prior p l h) (prior q r g)
  | path p h l e op => exact D.increase (op.use (prior p l h)) e
  | delay p h l inner outer =>
    rcases h with eq | ⟨j,r,t⟩
    · exact D.trivial (outer.keep (inner.keep (F.old p eq)))
    have u := prior p (Nat.lt_trans r l) t
    exact D.increase (outer.use (inner.use u)) (Nat.le_trans (Nat.succ_le_succ r) l)

theorem ranked (h : F.R x y) (t : D.cert x n) : D.cert y n := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    apply rankStep F _ (F.split h t)
    intro a b j r l p
    exact ih j l r p

/-- At a common surviving unary name, the left comparison alone
    suffices. On two marks one may use their argument comparison.
    A raw node or a prefix needs just one child as well. -/
inductive Need (D : Proofs α) (small : α → Prop) (n : Nat) (x : α) : Prop where
  | old : D.same x → Need D small n x
  | one {a : α} : small a → Inside D n a →
      (D.same a → D.same x) → Need D small n x
  | two {a b : α} : small a → small b → Inside D n a → Inside D n b →
      (D.same a → D.same b → D.same x) → Need D small n x

def Retain (D : Proofs α) (small : α → Prop) (n : Nat) :=
  ∀ {x}, D.cert x n → small x → D.same x

def Below (P : Nat → Prop) (n : Nat) := ∀ j, j < n → P j

theorem earlier {s : α → Prop} (h : Below (Retain D s) n)
    (low : s x) (p : Inside D n x) : D.same x := by
  rcases p with e | ⟨i,l,q⟩
  · exact e
  exact h i l q low

theorem finish {s : α → Prop} (h : Below (Retain D s) n)
    (p : Need D s n x) : D.same x := by
  cases p with
  | old e => exact e
  | one l t f => exact f (earlier h l t)
  | two l r u v f => exact f (earlier h l u) (earlier h r v)

structure Band (F : Lift D) where
  small : α → Prop
  bounded : α → α → Prop
  incl : ∀ {x y}, bounded x y → F.R x y
  /-- Symbolic endpoints of a bounded test are already unmarked. -/
  clear : ∀ {x y n}, bounded x y → D.cert y n → Need D small n y
  move : Nat → Prop
  advance : ∀ n, Below (Retain D small) n → Below move n →
    (∀ {x y k}, bounded x y → k ≤ n → D.cert x k → D.same y) → move n
  /-- Use the inclusion of success sets in the ordinary system
      and the change of representative to supply a small J. -/
  cover : ∀ {x n}, D.cert x n → small x → move n → Need D small n x

variable {F : Lift D} (B : Band F)

theorem unmarked (p : B.bounded x y) (t : D.cert x n)
    (ih : Below (Retain D B.small) n) : D.same y :=
  finish ih (B.clear p (ranked F (B.incl p) t))

theorem simultaneous (n : Nat) : B.move n ∧ Retain D B.small n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have prev : Below (Retain D B.small) n := fun i l => (ih i l).2
    have m := B.advance n prev (fun i l => (ih i l).1) (by
      intro x y k h le p
      exact unmarked B h p (fun i l => prev i (Nat.lt_of_lt_of_le l le)))
    refine ⟨m,?_⟩
    intro x t s
    exact finish prev (B.cover t s m)

#print axioms rankStep
#print axioms ranked
#print axioms earlier
#print axioms finish
#print axioms unmarked
#print axioms simultaneous

end SoleUniformUnaryPump
