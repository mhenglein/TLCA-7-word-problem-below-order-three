/-!
Two opposing observations in part 7 §1. Work on rigid classes.
L is a partial left step. High is a right observation *above* the
threshold with its count stripped. The strict bound on any such
observation after a left walk is supplied by the origin argument
applied to a minimum representative. No monotonicity of size
under L is required.
-/
namespace SoleUniformSpaced

variable {X : Type}

inductive Walk (L : X → X → Prop) : X → Nat → X → Prop where
  | nil {x} : Walk L x 0 x
  | more {x y z n} : L x y → Walk L y n z → Walk L x (n+1) z

variable {L : X → X → Prop} {x y z v s r : X} {m n : Nat}

theorem append (p : Walk L x m y) (q : Walk L y n z) :
    Walk L x (n+m) z := by
  induction p with
  | nil => exact q
  | more h _ ih => exact .more h (ih q)

theorem drop (det : ∀ {a b c}, L a b → L a c → b = c)
    (p : Walk L x m y) (q : Walk L x n z) (le : m ≤ n) :
    ∃ j, Walk L y j z := by
  induction p generalizing n with
  | nil => exact ⟨_, q⟩
  | more h _ ih =>
    cases q with
    | nil => exact False.elim (Nat.not_succ_le_zero _ le)
    | more h' q =>
      cases det h h'
      exact ih q (Nat.le_of_succ_le_succ le)

structure System (X : Type) where
  left : X → X → Prop
  det : ∀ {a b c}, left a b → left a c → b = c
  high : X → X → Prop
  size : X → Nat
  origin : ∀ {a b c n}, Walk left a n b → high b c → size c < size a

variable {D : System X}

theorem after (p : Walk D.left x m y) (q : Walk D.left x n z)
    (le : m ≤ n) (h : D.high z r) : D.size r < D.size y := by
  obtain ⟨_, u⟩ := drop (L := D.left) D.det p q le
  exact D.origin u h

/-- At a proposed raw match its left child is r. The original delay
has a later high observation of s, and also leads to the stripped
inner operand v. In the common right child y a short walk reaches
either s or v, while a later high observation gives r. -/
theorem opposing {a b i j : Nat} {t u : X}
    (inner : Walk D.left r a v)
    (spare : Walk D.left r b t) (later : D.high t s)
    (slot : Walk D.left y i s ∨ Walk D.left y i v)
    (test : Walk D.left y j u) (large : D.high u r) (le : i ≤ j) :
    False := by
  cases slot with
  | inl p =>
    exact Nat.lt_asymm (D.origin spare later) (after p test le large)
  | inr p =>
    obtain ⟨_, rest⟩ := drop (L := D.left) D.det p test le
    exact Nat.lt_irrefl _ (D.origin (append inner rest) large)

/-- A test whose count is strictly in the missing interval must
meet a raw if it is supplied by a symbolic right child. -/
theorem exclude {k low floor : Nat}
    (gap : low < k) (short : k < floor)
    (candidate : Prop)
    (readTest : candidate → k ≤ low ∨ floor ≤ k ∨
      ∃ (r v y t u : X) (a b i j : Nat),
        Walk D.left r a v ∧ Walk D.left r b t ∧ D.high t s ∧
        (Walk D.left y i s ∨ Walk D.left y i v) ∧
        Walk D.left y j u ∧ D.high u r ∧ i ≤ j) :
    ¬candidate := by
  intro h
  rcases readTest h with small | big | ⟨_, _, _, _, _, _, _, _, _, p, q, l, f, t, g, le⟩
  · exact Nat.not_le_of_gt gap small
  · exact Nat.not_le_of_gt short big
  · exact opposing p q l f t g le

#print axioms append
#print axioms drop
#print axioms after
#print axioms opposing
#print axioms exclude

end SoleUniformSpaced
