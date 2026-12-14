/-!
Unboundedly many singletons in one unary opening.
A local interface for literal occurrence in two-nonstack layers.
R is rigid syntax, V is value syntax. The interface is instantiated
in the ordinary argument, not by a formalization of all products.
-/
namespace SoleUniformCancel

structure Layers (R V : Type) where
  z : R
  D : R
  base : R
  pre : Nat → R → V
  node : R → V → R
  root : Nat → R
  layer : Nat → V → R
  mul : Nat → V → R
  inside : R → R → Prop
  chain : ∀ {a b c}, inside a b → inside b c → inside a c
  -- V₄ of the body on a_(p+2) and zero.
  core : ∀ p, inside (root (p+2)) (mul (p+2) (pre 1 D))
  -- The designated square of σD in V₃ is base.
  start : ∀ p, inside (layer p (pre 1 D)) (mul p (pre 0 base))
  -- Shift a positively prefixed operator and retain the inserted layer.
  down : ∀ p k r, inside (mul (p+1) (pre k r)) (layer p (pre k r))
  -- V₃ and V₄ with rigid second input, V₅ with arbitrary nonstack second input.
  grow : ∀ p r, inside (layer p (pre 0 r)) (mul p (pre 0 (node r (pre 0 r))))
  triple : ∀ p r, inside (layer p (pre 0 r))
    (mul p (pre 0 (node (node r (pre 0 r)) (pre 0 r))))
  xy : ∀ p k r, inside (layer p (pre k r)) (mul p (pre k r))
  xx : ∀ p k r, inside (layer p (pre k r)) (mul p (pre p z))
  head : ∀ p r, inside (layer p (pre 0 r)) (node r (pre p z))
  zero : ∀ k r, mul 0 (pre k r) = node z (pre k r)
  rel : R → R → Prop
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  flip : ∀ {a b}, rel a b → rel b a
  right : ∀ {a b c d}, rel (node a (pre 0 b)) (node c (pre 0 d)) → rel b d
  left : ∀ {a b c d}, rel (node a b) (node c d) → rel a c
  cong : ∀ {a b v}, rel a b → rel (node a v) (node b v)
  split : ∀ a, ¬rel base (node a (pre 0 a))
  apart : ∀ a, ¬rel base (node (node a (pre 0 a)) (pre 0 a))
  fresh : ∀ a b, ¬rel (node a b) z
  inert : ¬rel base z

variable {R V : Type} (L : Layers R V)

def g : List Bool → R
  | [] => L.base
  | false :: t => L.node (g t) (L.pre 0 (g t))
  | true :: t => L.node (L.node (g t) (L.pre 0 (g t))) (L.pre 0 (g t))

theorem seed (p : Nat) :
    L.inside (L.root (p+2)) (L.layer p (L.pre 0 (g L []))) :=
  L.chain (L.core p) (L.chain (L.down (p+1) 1 L.D)
    (L.chain (L.start (p+1)) (L.down p 0 L.base)))

theorem descend (p k q : Nat) (h : k ≤ q)
    (hit : L.inside (L.root (p+2)) (L.layer q (L.pre 0 (g L [])))) :
    L.inside (L.root (p+2)) (L.layer k (L.pre 0 (g L []))) := by
  induction h with
  | refl => exact hit
  | @step q _ ih =>
    exact ih (L.chain hit (L.chain (L.xy (q+1) 0 (g L [])) (L.down q 0 (g L []))))

theorem layers (p k : Nat) (t : List Bool) (h : k+t.length ≤ p) :
    L.inside (L.root (p+2)) (L.layer k (L.pre 0 (g L t))) := by
  induction t generalizing k with
  | nil => exact descend L p k p h (seed L p)
  | cons b t ih =>
    have hk : k+1+t.length ≤ p := by rw [Nat.succ_add]; exact h
    refine L.chain (ih (k+1) hk) (L.chain ?_ (L.down k 0 (g L (b::t))))
    cases b
    · exact L.grow (k+1) (g L t)
    · exact L.triple (k+1) (g L t)

theorem lower (k p : Nat) :
    L.mul p (L.pre k L.z) = L.node L.z (L.pre k L.z) ∨
    L.inside (L.mul p (L.pre k L.z)) (L.node L.z (L.pre k L.z)) := by
  induction p with
  | zero => exact .inl (L.zero k L.z)
  | succ p ih =>
    have h := L.chain (L.down p k L.z) (L.xy p k L.z)
    cases ih with
    | inl eq => rw [eq] at h; exact .inr h
    | inr hit => exact .inr (L.chain h hit)

theorem both (p k : Nat) (t : List Bool) (h : k+t.length ≤ p) :
    L.inside (L.root (p+2)) (L.node (g L t) (L.pre k L.z)) ∧
    L.inside (L.root (p+2)) (L.node L.z (L.pre k L.z)) := by
  have l := layers L p k t h
  refine ⟨L.chain l (L.head k (g L t)), ?_⟩
  have m := L.chain l (L.xx k 0 (g L t))
  cases lower L k k with
  | inl eq => rw [eq] at m; exact m
  | inr hit => exact L.chain m hit

theorem noSquare (s : List Bool) :
    ¬ L.rel (g L s) (L.node (g L s) (L.pre 0 (g L s))) := by
  induction s with
  | nil => exact L.split L.base
  | cons b s ih =>
    intro eq
    cases b
    · exact ih (L.right eq)
    · have same : L.rel (g L s) (g L (true::s)) := L.right eq
      exact ih (L.trans same (L.flip (L.left eq)))

theorem injective (s t : List Bool) (h : L.rel (g L s) (g L t)) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t =>
      cases b
      · exact (L.split (g L t) h).elim
      · exact (L.apart (g L t) h).elim
  | cons a s ih =>
    cases t with
    | nil =>
      cases a
      · exact (L.split (g L s) (L.flip h)).elim
      · exact (L.apart (g L s) (L.flip h)).elim
    | cons b t =>
      have pred : L.rel (g L s) (g L t) := by cases a <;> cases b <;> exact L.right h
      have st := ih t pred
      subst t
      cases a <;> cases b
      · rfl
      · exact (noSquare L s (L.left h)).elim
      · exact (noSquare L s (L.left (L.flip h))).elim
      · rfl

theorem singleton (t : List Bool) (k : Nat) (r : R) :
    L.rel (L.node (g L t) (L.pre k r)) (L.node r (L.pre k r)) ↔
    L.rel (g L t) r :=
  ⟨fun eq => L.left eq, fun eq => L.cong eq⟩

theorem fails (t : List Bool) (k : Nat) :
    ¬ L.rel (L.node (g L t) (L.pre k L.z)) (L.node L.z (L.pre k L.z)) := by
  intro eq
  have hit := (singleton L t k L.z).mp eq
  cases t with
  | nil => exact L.inert hit
  | cons b t => cases b <;> exact L.fresh _ _ hit

#print axioms seed
#print axioms descend
#print axioms layers
#print axioms lower
#print axioms both
#print axioms noSquare
#print axioms injective
#print axioms singleton
#print axioms fails

end SoleUniformCancel
