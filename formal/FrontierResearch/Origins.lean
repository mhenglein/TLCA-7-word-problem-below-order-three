import FrontierResearch.Lambda

namespace FrontierResearch.Origins
open Lambda Mix

def BodySub (s t : Mix) : Body → Mix
  | .x => s
  | .y => t
  | .fork l r => app (BodySub s t l) (BodySub s t r)

inductive Weak : Mix → Mix → Prop where
  | one (a : Shape) (s) : Weak (app (unary a) s) (a.fill app s)
  | two (b s t) : Weak (app (app (binary b) s) t) (BodySub s t b)
  | left : Weak s t → Weak (app s u) (app t u)
  | right : Weak s t → Weak (app u s) (app u t)

inductive Path : Mix → Mix → Prop where
  | refl (s) : Path s s
  | step : Weak s t → Path t u → Path s u

inductive Atom : Mix → Prop where
  | one (a) : Atom (unary a)
  | two (b) : Atom (binary b)

/-- Right-associated applications of bare binary atoms to a terminal a. -/
inductive Stack (a : Mix) : Mix → Prop where
  | base : Stack a a
  | push (b) : Stack a s → Stack a (app (binary b) s)

inductive Built (P : Mix → Prop) : Mix → Prop where
  | leaf : P s → Built P s
  | fork : Built P s → Built P t → Built P (app s t)

def Ends (a s : Mix) := ∃ t, Path s t ∧ Stack a t

theorem Path.right (h : Path s t) (u : Mix) : Path (app u s) (app u t) := by
  induction h with
  | refl => exact .refl _
  | step p _ ih => exact .step (.right p) ih

theorem Stack.normal (h : Stack a s) (ha : Atom a) (w : Weak s t) : False := by
  induction h generalizing t with
  | base => cases ha <;> cases w
  | push _ _ ih =>
    cases w with
    | left h => cases h
    | right h => exact ih h

theorem Built.one (h : Built P s) (a : Shape) : Built P (a.fill app s) := by
  induction a with
  | x => exact h
  | fork _ _ l r => exact .fork l r

theorem Built.two (hs : Built P s) (ht : Built P t) (b : Body) :
    Built P (BodySub s t b) := by
  induction b with
  | x => exact hs
  | y => exact ht
  | fork _ _ l r => exact .fork l r

abbrev Avoid (a : Mix) := Built (fun s => ¬ Ends a s)

theorem pop (h : Avoid a (app (binary b) s)) : Avoid a s := by
  cases h with
  | fork _ ht => exact ht
  | leaf hn =>
    apply Built.leaf
    intro e
    obtain ⟨_, p, r⟩ := e
    exact hn ⟨_, p.right _, r.push b⟩

theorem closed (h : Avoid a s) (w : Weak s u) : Avoid a u := by
  induction h generalizing u with
  | leaf hn =>
    apply Built.leaf
    intro e
    obtain ⟨_, p, r⟩ := e
    exact hn ⟨_, .step w p, r⟩
  | fork l r il ir =>
    cases w with
    | one => exact r.one _
    | two => exact (pop l).two r _
    | left h => exact .fork (il h) r
    | right h => exact .fork l (ir h)

theorem excludes (ha : Atom a) (stack : Stack a t) (h : Avoid a t) : False := by
  induction stack with
  | base =>
    cases ha <;> cases h with
    | leaf hn => exact hn ⟨_, .refl _, .base⟩
  | push _ _ ih => exact ih (pop h)

/-- The final label of a weak normal stack comes from a generator with
a weak normal form of its own, even if other inputs diverge. -/
theorem origin (ha : Atom a) (tree : Built P w) (endw : Ends a w) :
    ∃ s, P s ∧ Ends a s := by
  apply Classical.byContradiction
  intro hn
  have avoid : Avoid a w := by
    clear endw
    induction tree with
    | leaf h => exact .leaf fun e => hn ⟨_, h, e⟩
    | fork _ _ l r => exact .fork l r
  obtain ⟨t, p, stack⟩ := endw
  apply excludes ha stack
  clear tree stack
  induction p with
  | refl => exact avoid
  | step w _ ih => exact ih (closed avoid w)

theorem single (ha : Atom a) (tree : Built (· = g) w) (p : Path w a) : Ends a g := by
  obtain ⟨_, rfl, e⟩ := origin ha tree ⟨_, p, .base⟩
  exact e

theorem weak_separation (tree : Built (· = A) w) : ¬ Path w I := by
  intro p
  obtain ⟨_, path, stack⟩ := single (.one _) tree p
  cases path with
  | refl => cases stack
  | step h _ => cases h

/-- All closed weak normal forms really are stacks. -/
theorem classify (h : ∀ t, ¬ Weak w t) : ∃ a, Atom a ∧ Stack a w := by
  induction w with
  | unary => exact ⟨_, .one _, .base⟩
  | binary => exact ⟨_, .two _, .base⟩
  | app l r il ir =>
    obtain ⟨a, ha, sa⟩ := il (fun _ s => h _ (.left s))
    obtain ⟨b, hb, sb⟩ := ir (fun _ s => h _ (.right s))
    cases sa with
    | push => exact (h _ (.two _ _ _)).elim
    | base =>
      cases ha with
      | one => exact (h _ (.one _ _)).elim
      | two => exact ⟨_, hb, .push _ sb⟩

inductive Parallel : Mix → Mix → Prop where
  | one (a) : Parallel (unary a) (unary a)
  | two (b) : Parallel (binary b) (binary b)
  | fork : Parallel s t → Parallel u v → Parallel (app s u) (app t v)
  | fire₁ (a : Shape) : Parallel u v → Parallel (app (unary a) u) (a.fill app v)
  | fire₂ (b : Body) : Parallel s t → Parallel u v →
      Parallel (app (app (binary b) s) u) (BodySub t v b)

theorem Parallel.id (s) : Parallel s s := by
  induction s with
  | unary => exact .one _
  | binary => exact .two _
  | app _ _ l r => exact .fork l r

theorem Weak.par (h : Weak s t) : Parallel s t := by
  induction h with
  | one => exact .fire₁ _ (.id _)
  | two => exact .fire₂ _ (.id _) (.id _)
  | left _ ih => exact .fork ih (.id _)
  | right _ ih => exact .fork (.id _) ih

theorem Parallel.copy₁ (h : Parallel s t) (a : Shape) :
    Parallel (a.fill app s) (a.fill app t) := by
  induction a with
  | x => exact h
  | fork _ _ il ir => exact .fork il ir

theorem Parallel.copy₂ (l : Parallel s t) (r : Parallel u v) (b : Body) :
    Parallel (BodySub s u b) (BodySub t v b) := by
  induction b with
  | x => exact l
  | y => exact r
  | fork _ _ il ir => exact .fork il ir

def develop : Mix → Mix
  | unary a => unary a
  | binary b => binary b
  | app (unary a) s => a.fill app (develop s)
  | app (app (binary b) s) t => BodySub (develop s) (develop t) b
  | app l r => app (develop l) (develop r)

theorem triangle (h : Parallel s t) : Parallel t (develop s) := by
  induction h with
  | one | two => exact .id _
  | fire₁ a _ ih => exact ih.copy₁ a
  | fire₂ b _ _ il ir => exact il.copy₂ ir b
  | @fork s t u v l r il ir =>
    cases s with
    | unary => cases l; exact .fire₁ _ ir
    | binary => exact .fork il ir
    | app f x =>
      cases f with
      | unary | app => exact .fork il ir
      | binary b =>
        cases l with
        | fork f' x' =>
          cases f'
          cases il with
          | fork _ hx => exact .fire₂ b hx ir


inductive Many : Mix → Mix → Prop where
  | refl (u) : Many u u
  | more : Parallel s t → Many t u → Many s u

theorem Path.many (p : Path s t) : Many s t := by
  induction p with
  | refl => exact .refl _
  | step h _ ih => exact .more h.par ih

theorem strip (p : Many s t) (h : Parallel s u) : ∃ v, Parallel t v ∧ Many u v := by
  induction p generalizing u with
  | refl => exact ⟨_, h, .refl _⟩
  | more g _ ih =>
    obtain ⟨_, l, r⟩ := ih (triangle g)
    exact ⟨_, l, .more (triangle h) r⟩

theorem stable (ha : Atom a) (sa : Stack a s) (p : Parallel s t) : s = t := by
  induction sa generalizing t with
  | base => cases ha <;> cases p <;> rfl
  | push _ _ ih =>
    cases p with
    | fork l r => cases l; rw [ih r]

theorem unique_nf (ha : Atom a) (sa : Stack a s) (hb : Atom b) (sb : Stack b t)
    (p : Many w s) (q : Many w t) : s = t := by
  induction q generalizing s with
  | refl =>
    clear sa ha
    induction p with
    | refl => rfl
    | more h _ ih => cases stable hb sb h; exact ih sb
  | more h _ ih =>
    obtain ⟨_, e, f⟩ := strip p h
    cases stable ha sa e
    exact ih sa sb f

theorem terminal (ha : Atom a) (sa : Stack a s) (hb : Atom b) (sb : Stack b s) : a = b := by
  induction sa with
  | base => cases ha <;> cases sb <;> rfl
  | push _ _ ih =>
    cases sb with
    | base => cases hb
    | push _ t => exact ih t

theorem one_label (ha : Atom a) (hb : Atom b)
    (l : Built (· = g) s) (r : Built (· = g) t)
    (es : Ends a s) (et : Ends b t) : a = b := by
  obtain ⟨_, rfl, x, px, sx⟩ := origin ha l es
  obtain ⟨_, rfl, y, py, sy⟩ := origin hb r et
  cases unique_nf ha sx hb sy px.many py.many
  exact terminal ha sx hb sy

end FrontierResearch.Origins
