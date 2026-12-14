/-!
The collision of part 2, in any product presentation with the stated
rigidity and projection laws. The two slot functions are arbitrary.
The hypotheses apply to unrestricted left and right exposures as
used in the exclusion test. No equivalence decision is assumed.
-/
namespace SoleUniformWrap

structure Products (X : Type) where
  app : X → X → X
  square : X → X
  rigid : X → Prop
  L : X → X
  F : X → X
  third : ∀ b u v, rigid (app (app (square b) u) v)
  next : ∀ {u}, rigid u → ∀ v, rigid (app u v)
  sq : ∀ {u}, rigid u → square u = app u u
  left : ∀ {u}, rigid u → ∀ v, L (app u v) = u
  right : ∀ {u}, rigid u → ∀ v, F (app u v) = v

variable {X : Type} (p : Products X) (u v : X → X → X)

def core (x y : X) : X :=
  p.app (p.app (p.app (p.square y) (u x y)) (v x y)) y

def layer (x y : X) : X :=
  p.app (core p u v x y) (core p u v x y)

theorem coreRigid (x y : X) : p.rigid (core p u v x y) :=
  p.next (p.third _ _ _) _

theorem layerRigid (x y : X) : p.rigid (layer p u v x y) :=
  p.next (coreRigid p u v x y) _

theorem twoRights (x y : X) : p.F (p.F (layer p u v x y)) = y := by
  unfold layer
  rw [p.right (coreRigid p u v x y)]
  unfold core
  rw [p.right (p.third _ _ _)]

def walk (f : X → X) : Nat → X → X
  | 0, t => t
  | n+1, t => walk f n (f t)

theorem four (x y : X) (hy : p.rigid y) :
    walk p.L 4 (layer p u v x y) = p.app y y := by
  change p.L (p.L (p.L (p.L (layer p u v x y)))) = _
  unfold layer
  rw [p.left (coreRigid p u v x y)]
  unfold core
  rw [p.left (p.third _ _ _), p.sq hy, p.left (p.next (p.next hy _) _),
      p.left (p.next hy _)]

def layers (f : X → X → X) : List X → X → X
  | [], y => y
  | a :: l, y => f a (layers f l y)

theorem rigidList (l : List X) (y : X) (hy : p.rigid y) :
    p.rigid (layers (layer p u v) l y) := by
  cases l with
  | nil => exact hy
  | cons => exact layerRigid p u v _ _

theorem collision (l : List X) (a x y : X) :
    walk p.L (5*l.length+4)
      (layers (layer p u v) (l ++ [a]) (core p u v x y)) =
    layer p u v x y := by
  induction l with
  | nil => exact four p u v a _ (coreRigid p u v x y)
  | cons b l ih =>
    let t := layers (layer p u v) (l ++ [a]) (core p u v x y)
    have h : p.rigid t := rigidList p u v _ _ (coreRigid p u v x y)
    rw [List.length_cons, Nat.mul_succ, show 5*l.length+5+4 = 5*l.length+4+5 by omega]
    change walk p.L (5*l.length+4) (p.L (walk p.L 4 (layer p u v b t))) = _
    rw [four p u v b t h, p.left h]
    exact ih

#print axioms coreRigid
#print axioms layerRigid
#print axioms twoRights
#print axioms four
#print axioms rigidList
#print axioms collision

end SoleUniformWrap
