/-!
Unary retention in §2 of 2026-12-14-sole-uniform-per-letter.md.
Work on classes for the retained equality. A live class exposes a J,
or is a positive prefix (repeat its child). The left/right functions
are arbitrary off live classes. The predicate full is the larger
equality. The ordinary proof verifies the presentation hypotheses.
-/
namespace SoleUniformPerLetter

structure Classes (α : Type) where
  full : α → α → Prop
  live : α → Prop
  left : α → α
  right : α → α
  small : α → Prop
  marked : α → Prop
  swap : ∀ {x y}, full x y → full y x
  project : ∀ {x y}, full x y → live x → live y →
      full (left x) (left y) ∧ full (right x) (right y)
  rebuild : ∀ {x y}, full x y → live x → live y →
      left x = left y → right x = right y → x = y

variable {α : Type} {V : Classes α} {x y u v : α}

def Ready (V : Classes α) (x : α) :=
  V.live x ∧ V.small (V.left x) ∧ V.small (V.right x)

/-- A paired left path with a converse at its endpoint.
    It represents equal boundary symbols or two corresponding
    intermediate positions on their parameter paths. -/
inductive Along (V : Classes α) : α → α → Prop where
  | done {x y : α} : V.small x → V.small y → Along V x y
  | via {x y : α} : V.live x → V.live y →
      (V.left x = V.left y → x = y) → Along V (V.left x) (V.left y) →
      Along V x y

structure Boundary (V : Classes α) : Prop where
  classify : ∀ {x y}, V.full x y → V.small x → V.small y →
      x = y ∨ Ready V x ∨ V.marked x
  saved : ∀ {x y}, V.full x y → V.marked x → Ready V y → Ready V x
  aligned : ∀ {x y}, V.full x y → V.marked x → V.marked y →
      V.live x ∧ V.live y ∧ (V.left x = V.left y → x = y) ∧
      Along V (V.left x) (V.left y)

/-- Each nontrivial step keeps the left pair. In the first
    alternative the right pair is not needed for restoration. -/
def Step (V : Classes α) (x y : α) :=
  V.live x ∧ V.live y ∧ Along V (V.left x) (V.left y) ∧
    ((V.left x = V.left y → x = y) ∨ Along V (V.right x) (V.right y))

theorem ordinary (a : Ready V x) (b : Ready V y) : Step V x y :=
  ⟨a.1, b.1, .done a.2.1 b.2.1, .inr (.done a.2.2 b.2.2)⟩

theorem step (B : Boundary V) (e : V.full x y) (a : Along V x y) :
    x = y ∨ Step V x y := by
  cases a with
  | via l r back tail => exact .inr ⟨l,r,tail,.inl back⟩
  | done sx sy =>
    rcases B.classify e sx sy with eq | lx | mx
    · exact .inl eq
    · rcases B.classify (V.swap e) sy sx with eq | ly | my
      · exact .inl eq.symm
      · exact .inr (ordinary lx ly)
      exact .inr (ordinary lx (B.saved (V.swap e) my lx))
    rcases B.classify (V.swap e) sy sx with eq | ly | my
    · exact .inl eq.symm
    · exact .inr (ordinary (B.saved e mx ly) ly)
    obtain ⟨l,r,back,tail⟩ := B.aligned e mx my
    exact .inr ⟨l,r,tail,.inl back⟩

inductive Spine (V : Classes α) : α → α → α → α → Prop where
  | nil {x y : α} : Spine V x y x y
  | cons {x y a b : α} : V.live x → V.live y →
      Spine V (V.left x) (V.left y) a b → Spine V x y a b

theorem agree (path : Spine V x y u v) (eq : x = y) : u = v := by
  induction path with
  | nil => exact eq
  | cons _ _ _ ih => exact ih (congrArg V.left eq)

theorem endpoints (B : Boundary V) (path : Spine V x y u v)
    (e : V.full x y) (a : Along V x y) : u = v ∨ (V.full u v ∧ Along V u v) := by
  induction path with
  | nil => exact .inr ⟨e,a⟩
  | cons l r rest ih =>
    rcases step B e a with eq | act
    · exact .inl (agree rest (congrArg V.left eq))
    exact ih (V.project e l r).1 act.2.2.1

/-- The shape of a common-reduct induction. At a surviving
    unary symbol its parameter proof is a proper subproof.
    If the actual name became free, it cannot be live. -/
inductive Witness (V : Classes α) : α → α → Prop where
  | same (x : α) : Witness V x x
  | node {x y : α} : Witness V (V.left x) (V.left y) →
      Witness V (V.right x) (V.right y) → Witness V x y
  | survivor {x y a b : α} :
      (V.live x → V.live y → Spine V x y a b) →
      (a = b → x = y) → Witness V a b → Witness V x y

theorem retention (B : Boundary V) (p : Witness V x y)
    (e : V.full x y) (a : Along V x y) : x = y := by
  induction p with
  | same => rfl
  | node _ _ ihL ihR =>
    rcases step B e a with eq | ⟨l,r,tail,h⟩
    · exact eq
    obtain ⟨fl,fr⟩ := V.project e l r
    have leftEq := ihL fl tail
    rcases h with back | right
    · exact back leftEq
    exact V.rebuild e l r leftEq (ihR fr right)
  | survivor path back _ ih =>
    rcases step B e a with eq | act
    · exact eq
    rcases endpoints B (path act.1 act.2.1) e a with eq | ⟨f,h⟩
    · exact back eq
    exact back (ih f h)

theorem small (B : Boundary V) (p : Witness V x y)
    (e : V.full x y) (sx : V.small x) (sy : V.small y) : x = y :=
  retention B p e (.done sx sy)

#print axioms step
#print axioms agree
#print axioms endpoints
#print axioms retention
#print axioms small

end SoleUniformPerLetter
