/-!
Paired propagation for a surviving unary rule with a longer parameter path.
Assume one-step transport on the prescribed steps. No common-reduct
hypothesis is made about the intermediate projected pairs.
-/
namespace SoleUniformRetain

structure Exposure (α : Type) where
  full : α → α → Prop
  kept : α → α → Prop
  rep : α → Prop
  left : α → α → Prop
  pushFull : ∀ {x y a b}, full x y → left x a → left y b → full a b
  pushKept : ∀ {x y a b}, kept x y → left x a → left y b → kept a b
  transport : ∀ {x y a b}, full x y → rep x → rep y → left x a → left y b →
    kept x y ∨ (rep a ∧ rep b)

variable {α : Type} {V : Exposure α} {x y a b : α}

inductive Spine (V : Exposure α) : α → α → α → α → Prop where
  | nil (x y : α) : Spine V x y x y
  | step {x y p q a b : α} : V.left x p → V.left y q → Spine V p q a b →
      Spine V x y a b

theorem project (path : Spine V x y a b) (eq : V.kept x y) : V.kept a b := by
  induction path with
  | nil => exact eq
  | step l r _ ih => exact ih (V.pushKept eq l r)

theorem endpoints (path : Spine V x y a b)
    (eq : V.full x y) (hx : V.rep x) (hy : V.rep y) :
    V.kept a b ∨ (V.rep a ∧ V.rep b) := by
  induction path with
  | nil => exact .inr ⟨hx, hy⟩
  | step l r rest ih =>
    rcases V.transport eq hx hy l r with same | ⟨h₁,h₂⟩
    · exact .inl (project rest (V.pushKept same l r))
    exact ih (V.pushFull eq l r) h₁ h₂

/-- The induction hypothesis only needs the parameters at the endpoint. -/
theorem survive (path : Spine V x y a b) (eq : V.full x y)
    (fold : V.kept a b → V.kept x y)
    (ih : V.rep a → V.rep b → V.kept a b)
    (hx : V.rep x) (hy : V.rep y) : V.kept x y := by
  rcases endpoints path eq hx hy with same | ⟨h₁,h₂⟩
  · exact fold same
  exact fold (ih h₁ h₂)

#print axioms project
#print axioms endpoints
#print axioms survive

end SoleUniformRetain
