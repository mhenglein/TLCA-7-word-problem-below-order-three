/-!
The deterministic choice in §2 of 2026-12-14-sole-uniform-unary-return.md.
α represents rigid equality classes. The projection is proof-only.
The ordinary level bounds, boundary tests and concrete openings
justify the local hypotheses of these two inductive descriptions.
-/
namespace SoleUniformUnary

structure Graph (α : Type) where
  small : α → Prop       -- has a representative in E_M
  base : α → Prop        -- has a representative in E_B
  left : α → α
  right : α → α          -- stripped when this choice is available
  canRight : α → Prop    -- nonstack
  guard : α → Prop       -- high Z or S with base parameter

variable {α : Type} {G : Graph α} {x r : α}

def Turn (G : Graph α) (x : α) :=
  G.base (G.left x) ∧ G.canRight x ∧ ¬ G.guard x

/-- Every literal representative gives one finite derivation.
    A right deviation at a name may lead to a small class
    even though its ordinary syntax does not decrease. -/
inductive Ordinary (G : Graph α) : α → Prop where
  | stop {x : α} : G.small x → Ordinary G x
  | node {x : α} : Ordinary G (G.left x) →
      (G.canRight x → Ordinary G (G.right x)) → Ordinary G x
  | name {x : α} : Ordinary G (G.left x) →
      (Turn G x → G.small (G.right x)) → Ordinary G x

/-- A marked path returns to the parameter. Each internal position
    has a nonpure presentation. At a pure left child, the test on
    the high levels rules out the guard under the indicated premise. -/
inductive Marked (G : Graph α) (r : α) : α → Prop where
  | last : Marked G r r
  | left {x : α} : (¬ G.small x) → Marked G r (G.left x) → Marked G r x
  | right {x : α} : (¬ G.small x) → G.base (G.left x) → G.canRight x →
      ((¬ G.small r) → ¬ G.guard x) → Marked G r (G.right x) → Marked G r x

theorem outside (a : Marked G r x) (h : ¬ G.small r) : ¬ G.small x := by
  cases a with
  | last => exact h
  | left e _ => exact e
  | right e _ _ _ _ => exact e

/-- We ask for a positive return by giving its first step separately. -/
inductive Positive (G : Graph α) (r : α) : Prop where
  | left : (¬ G.small r) → Marked G r (G.left r) → Positive G r
  | right : (¬ G.small r) → Turn G r → Marked G r (G.right r) → Positive G r

theorem start (h : Positive G r) : ¬ G.small r := by
  cases h with
  | left e _ => exact e
  | right e _ _ => exact e

theorem next (p : Positive G r) (m : Marked G r x) :
    Marked G r (G.left x) ∨ (Turn G x ∧ Marked G r (G.right x)) := by
  cases m with
  | last =>
    cases p with
    | left _ t => exact .inl t
    | right _ h t => exact .inr ⟨h,t⟩
  | left _ t => exact .inl t
  | right _ b c e t => exact .inr ⟨⟨b,c,e (start p)⟩,t⟩

theorem incompatible (p : Positive G r) (t : Ordinary G x) (m : Marked G r x) : False := by
  induction t with
  | stop h => exact outside m (start p) h
  | node _ _ ihL ihR =>
    rcases next p m with l | ⟨h,q⟩
    · exact ihL l
    exact ihR h.2.1 q
  | name _ escape ih =>
    rcases next p m with l | ⟨h,q⟩
    · exact ih l
    exact outside q (start p) (escape h)

theorem noReturn (t : Ordinary G r) : ¬ Positive G r :=
  fun p => incompatible p t .last

/-- For the guard test, a secondary test at a raw image supplies
    a count strictly beyond the four-turn bound. Here n is N−2. -/
theorem guardBound (b g n p : Nat)
    (large : b + g*6 + g*3 + 5 + g*20 + 8 ≤ n)
    (outer : p ≤ b + g*(2*4+1)) (inner : n ≤ p) : False := by
  have sum (k : Nat) : g*(6+k) = g*6 + g*k := by
    induction k with
    | zero => rfl
    | succ i ih =>
      change g*(6+i) + g = g*6 + (g*i + g)
      rw [ih, Nat.add_assoc]
  have eq : b + g*(2*4+1) = b + g*6 + g*3 := by
    rw [Nat.add_assoc, ← sum]
  rw [eq] at outer
  have lt : p+1 ≤ n := by
    apply Nat.le_trans _ large
    exact Nat.le_trans (Nat.add_le_add_right outer 1)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 5) _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  exact Nat.not_succ_le_self p (Nat.le_trans lt inner)

#print axioms outside
#print axioms next
#print axioms incompatible
#print axioms noReturn
#print axioms guardBound

end SoleUniformUnary
