import FrontierResearch.WeakOpen

/-! Ready words from closed inputs can reduce to use at most one name.
The restriction applies to all branches of the head rules, even after taking
a child of an unreduced application or probing the side that is not ready. -/
namespace FrontierResearch.ReadyBound
open Head WeakOpen

def Uses (P : Nat → Prop) : W → Prop
  | .var i => P i
  | .one _ | .two _ => True
  | .ap s t => Uses P s ∧ Uses P t

/-- The allowed name may be absent, even when the original word has many names. -/
def Single (i : Nat) (s : W) := ∃ t, Path s t ∧ Uses (· = i) t
def Small (s : W) := ∃ i, Single i s

theorem Uses.step (p : Uses P s) (m : Weak s t) : Uses P t := by
  induction m with
  | one a =>
    induction a with
    | x => exact p.2
    | fork _ _ l r => exact ⟨l p, r p⟩
  | two b =>
    induction b with
    | x => exact p.1.2
    | y => exact p.2
    | fork _ _ l r => exact ⟨l p, r p⟩
  | left _ ih => exact ⟨ih p.1, p.2⟩
  | right _ ih => exact ⟨p.1, ih p.2⟩

theorem Uses.path (p : Uses P s) (m : Path s t) : Uses P t := by
  induction m with
  | refl => exact p
  | step h _ ih => exact ih (p.step h)

theorem Single.ap (l : Single i x) (r : Single i y) : Single i (.ap x y) := by
  obtain ⟨_, p, a⟩ := l
  obtain ⟨_, q, b⟩ := r
  exact ⟨_, (p.left _).trans (q.right _), a, b⟩

theorem Small.after (h : Small s) (m : Weak s t) : Small t := by
  obtain ⟨i, _, p, a⟩ := h
  obtain ⟨_, q, r⟩ := confluence (.step m (.refl _)) p
  exact ⟨i, _, q, a.path r⟩

/-- A partial binary application can only reduce inside its argument. -/
theorem partial_path (p : Path s t) (e : s = .ap (.two b) x) :
    ∃ y, t = .ap (.two b) y ∧ Path x y := by
  induction p generalizing x with
  | refl => exact ⟨_, e, .refl _⟩
  | step m _ ih =>
    subst_vars
    cases m with
    | left h => cases h
    | right h =>
      obtain ⟨_, a, q⟩ := ih rfl
      exact ⟨_, a, .step h q⟩

theorem Small.pop (h : Small (.ap (.two b) x)) : Small x := by
  obtain ⟨i, _, p, a⟩ := h
  obtain ⟨y, rfl, q⟩ := partial_path p rfl
  exact ⟨i, y, q, a.2⟩

/-- A nonempty right-associated stack, including a bare binary at its end. -/
inductive Stack : W → Prop where
  | base (b) : Stack (.two b)
  | push (b) : Stack x → Stack (.ap (.two b) x)

def Terminal (s : W) := ∃ t, Path s t ∧ Stack t

theorem Terminal.before (h : Terminal t) (m : Weak s t) : Terminal s := by
  obtain ⟨_, p, k⟩ := h
  exact ⟨_, .step m p, k⟩

theorem Terminal.push (h : Terminal x) (b) : Terminal (.ap (.two b) x) := by
  obtain ⟨_, p, k⟩ := h
  exact ⟨_, p.right _, .push _ k⟩

theorem Terminal.single (h : Terminal x) (i) : Single i x := by
  obtain ⟨_, p, k⟩ := h
  refine ⟨_, p, ?_⟩
  clear p
  induction k with
  | base => trivial
  | push _ _ ih => exact ⟨trivial, ih⟩

theorem var_avoids (i) : ¬ Terminal (.var i) := by
  rintro ⟨_, p, k⟩
  cases p with
  | refl => cases k
  | step m => cases m

/- Application trees over words with no terminal stack are closed under
weak reduction. At a crossing redex, the left child may itself be a leaf. -/
inductive Tree (P : W → Prop) : W → Prop where
  | leaf : P s → Tree P s
  | fork : Tree P s → Tree P t → Tree P (.ap s t)

theorem Tree.copy (p : Tree P x) (a : Shape) : Tree P (a.fill W.ap x) := by
  induction a with
  | x => exact p
  | fork _ _ l r => exact .fork l r

theorem Tree.body (p : Tree P x) (q : Tree P y) (b : Lambda.Body) :
    Tree P (Head.body x y b) := by
  induction b with
  | x => exact p
  | y => exact q
  | fork _ _ l r => exact .fork l r

abbrev Avoid := Tree (fun x => ¬Terminal x)

theorem pop (p : Avoid (.ap (.two b) x)) : Avoid x := by
  cases p with
  | leaf h => exact .leaf fun t => h (t.push b)
  | fork _ r => exact r

theorem avoid_step (p : Avoid s) (m : Weak s t) : Avoid t := by
  induction p generalizing t with
  | leaf h => exact .leaf fun a => h (a.before m)
  | fork l r il ir =>
    cases m with
    | one => exact r.copy _
    | two => exact (pop l).body r _
    | left h => exact .fork (il h) r
    | right h => exact .fork l (ir h)

theorem no_terminal (p : Avoid s) : ¬ Terminal s := by
  rintro ⟨_, q, k⟩
  have avoided {u v} (a : Avoid u) (b : Path u v) : Avoid v := by
    induction b with
    | refl => exact a
    | step m _ ih => exact ih (avoid_step a m)
  have h := avoided p q
  clear p q
  induction k with
  | base => cases h with | leaf n => exact n ⟨_, .refl _, .base _⟩
  | push _ _ ih => exact ih (pop h)

/-- The condition applies at every application, even one about to disappear. -/
def Good : W → Prop
  | .ap x y => Good x ∧ Good y ∧ (Terminal x → Small y) ∧ (Terminal y → Small x)
  | _ => True

/-- Either all trees avoid a terminal stack, or one fixed name suffices
for every tree. Both alternatives validate each new application. -/
structure Safe (P : W → Prop) : Prop where
  join : ∀ {x y}, P x → P y → P (.ap x y)
  sibling : ∀ {x y}, P x → P y → Terminal x → Small y

theorem safe_avoid : Safe (fun x => ¬Terminal x) where
  join l r := no_terminal (.fork (.leaf l) (.leaf r))
  sibling l _ t := (l t).elim

theorem safe_single (i) : Safe (Single i) where
  join := Single.ap
  sibling _ r _ := ⟨i, r⟩

theorem Tree.good (h : Tree (fun x => Good x ∧ P x) s) (a : Safe P) : Good s ∧ P s := by
  induction h with
  | leaf l => exact l
  | fork _ _ l r =>
    exact ⟨⟨l.1, r.1, a.sibling l.2 r.2, a.sibling r.2 l.2⟩, a.join l.2 r.2⟩

/-- For a root contraction, find one safe family containing all the
arguments. This handles copying, erasure, and arbitrary body trees at once. -/
theorem Good.step (h : Good s) (m : Weak s t) : Good t := by
  induction m with
  | one a x =>
    suffices ∃ P, Safe P ∧ P x by
      obtain ⟨P, safe, p⟩ := this
      have l : Tree (fun u => Good u ∧ P u) x := .leaf ⟨h.2.1, p⟩
      exact ((l.copy a).good safe).1
    by_cases hx : Terminal x
    · exact ⟨_, safe_single 0, hx.single 0⟩
    · exact ⟨_, safe_avoid, hx⟩
  | two b x y =>
    suffices ∃ P, Safe P ∧ P x ∧ P y by
      obtain ⟨P, safe, p, q⟩ := this
      have l : Tree (fun u => Good u ∧ P u) x := .leaf ⟨h.1.2.1, p⟩
      have r : Tree (fun u => Good u ∧ P u) y := .leaf ⟨h.2.1, q⟩
      exact ((l.body r b).good safe).1
    by_cases hx : Terminal x
    · obtain ⟨i, r⟩ := h.2.2.1 (hx.push b)
      exact ⟨_, safe_single i, hx.single i, r⟩
    by_cases hy : Terminal y
    · obtain ⟨i, l⟩ := (h.2.2.2 hy).pop
      exact ⟨_, safe_single i, l, hy.single i⟩
    exact ⟨_, safe_avoid, hx, hy⟩
  | left m ih =>
    exact ⟨ih h.1, h.2.1, fun l => h.2.2.1 (l.before m), fun r => (h.2.2.2 r).after m⟩
  | right m ih =>
    exact ⟨h.1, ih h.2.1, fun l => (h.2.2.1 l).after m, fun r => h.2.2.2 (r.before m)⟩

theorem move_weak (m : Move s t) : Weak s t := by
  induction m with
  | one => exact .one _ _
  | two => exact .two _ _ _
  | left _ ih => exact .left ih

theorem map_weak (m : Weak s t) (ρ : Nat → W) : Weak (s.map ρ) (t.map ρ) := by
  induction m with
  | one a x => exact move_weak ((Move.one a x).map ρ)
  | two b x y => exact move_weak ((Move.two b x y).map ρ)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

def rename (f : Nat → Nat) (s : W) := s.map (fun i => .var (f i))

theorem Small.renamed (h : Small s) (f) : Small (rename f s) := by
  obtain ⟨i, t, p, a⟩ := h
  refine ⟨f i, rename f t, ?_, ?_⟩
  · clear a
    induction p with
    | refl => exact .refl _
    | step m _ ih => exact .step (map_weak m _) ih
  clear p
  induction t with
  | var j => exact congrArg f a
  | one | two => trivial
  | ap _ _ l r => exact ⟨l a.1, r a.2⟩

private theorem ap_eq {a b c d : W} (l : a = b) (r : c = d) : W.ap a c = .ap b d := by
  rw [l, r]

/-- Lift a step by its position. No inverse function on names is needed. -/
theorem lift_step (m : Weak u t) (e : rename f s = u) :
    ∃ v, Weak s v ∧ rename f v = t := by
  induction m generalizing s with
  | one a x =>
    cases s with
    | ap l r =>
      obtain ⟨el, er⟩ := W.ap.inj e
      cases l <;> cases el
      subst x
      refine ⟨_, .one _ _, ?_⟩
      clear e
      induction a with
      | x => rfl
      | fork _ _ il ir => exact ap_eq il ir
    | var | one | two => cases e
  | two b x y =>
    cases s with
    | ap l r =>
      obtain ⟨el, er⟩ := W.ap.inj e
      cases l with
      | ap g z =>
        obtain ⟨eg, ez⟩ := W.ap.inj el
        cases g <;> cases eg
        subst x y
        refine ⟨_, .two _ _ _, ?_⟩
        clear el e
        induction b with
        | x | y => rfl
        | fork _ _ il ir => exact ap_eq il ir
      | var | one | two => cases el
    | var | one | two => cases e
  | left _ ih =>
    cases s with
    | ap l r =>
      obtain ⟨el, er⟩ := W.ap.inj e
      obtain ⟨_, p, q⟩ := ih (s := l) el
      exact ⟨_, .left p, ap_eq q er⟩
    | var | one | two => cases e
  | right _ ih =>
    cases s with
    | ap l r =>
      obtain ⟨el, er⟩ := W.ap.inj e
      obtain ⟨_, p, q⟩ := ih (s := r) er
      exact ⟨_, .right p, ap_eq el q⟩
    | var | one | two => cases e

theorem reflect_stack (h : Stack u) (e : rename f s = u) : Stack s := by
  induction h generalizing s with
  | base => cases s <;> cases e; exact .base _
  | push _ _ ih =>
    cases s with
    | ap l r =>
      obtain ⟨el, er⟩ := W.ap.inj e
      cases l <;> cases el
      exact .push _ (ih er)
    | var | one | two => cases e

theorem reflect_terminal (h : Terminal (rename f s)) : Terminal s := by
  obtain ⟨_, p, k⟩ := h
  generalize e : rename f s = u at p
  induction p generalizing s with
  | refl => exact ⟨_, .refl _, reflect_stack k e⟩
  | step m _ ih =>
    obtain ⟨_, q, eq⟩ := lift_step m e
    exact (ih k eq).before q

theorem Good.renamed (h : Good s) (f) : Good (rename f s) := by
  induction s with
  | var | one | two => trivial
  | ap x y l r =>
    change Good (.ap (rename f x) (rename f y))
    exact ⟨l h.1, r h.2.1, fun a => (h.2.2.1 (reflect_terminal a)).renamed f,
      fun b => (h.2.2.2 (reflect_terminal b)).renamed f⟩

theorem initial_good (m : Lambda.Mix) : Good (closed m) ∧ Small (closed m) := by
  induction m with
  | unary | binary => exact ⟨trivial, 0, _, .refl _, trivial⟩
  | app l r il ir =>
    refine ⟨⟨il.1, ir.1, fun _ => ir.2, fun _ => il.2⟩, 0, _, .refl _, ?_⟩
    have uses (u : Lambda.Mix) : Uses (· = 0) (closed u) := by
      induction u with
      | unary | binary => trivial
      | app _ _ a b => exact ⟨a, b⟩
    exact ⟨uses l, uses r⟩

/-- An over-approximation of one side of a branch of J, read from the
conclusion to a premise. The other side need not be ready. -/
inductive Reach : W → Prop where
  | initial (m) : Reach (closed m)
  | step : Reach s → Weak s t → Reach t
  | left : Reach (.ap s t) → Reach s
  | right : Reach (.ap s t) → Reach t
  | ren : Reach s → (f : Nat → Nat) → Reach (rename f s)
  | append : Reach s → (i : Nat) → Reach (.ap s (.var i))

theorem Reach.move (r : Reach s) (m : Move s t) : Reach t := r.step (move_weak m)

theorem Reach.probe (r : Reach s) : Reach (probe s) := by
  exact (r.ren (fun i => if i < 0 then i else i+1)).append 0

theorem Reach.good (r : Reach s) : Good s := by
  induction r with
  | initial m => exact (initial_good m).1
  | step _ m ih => exact ih.step m
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2.1
  | ren _ f ih => exact ih.renamed f
  | append _ i ih =>
    exact ⟨ih, trivial, fun _ => ⟨i, _, .refl _, rfl⟩, fun t => (var_avoids i t).elim⟩

/-- Take either child repeatedly to apply the same bound at any ready occurrence. -/
theorem ready_small (r : Reach s) (h : Ready s) : Small s := by
  cases h with
  | one | two => exact ⟨0, _, .refl _, trivial⟩
  | partialTwo b x =>
    obtain ⟨i, _, p, a⟩ := r.good.2.2.1 ⟨_, .refl _, .base b⟩
    exact ⟨i, _, p.right _, trivial, a⟩

/- Sharp controls. K keeps a name. The identity can expose two names in
an unready application, but K cannot keep that same application. -/
theorem keeps_one :
    Reach (.ap (.two .x) (.var 0)) ∧ Ready (.ap (.two .x) (.var 0)) ∧
    ¬ ∃ t, Path (.ap (.two .x) (.var 0)) t ∧ Uses (fun _ => False) t := by
  refine ⟨(Reach.initial (.binary .x)).probe, .partialTwo _ _, ?_⟩
  rintro ⟨_, p, a⟩
  obtain ⟨_, rfl, q⟩ := partial_path p rfl
  cases q with
  | refl => exact a.2
  | step m => cases m

theorem two_names : Reach (.ap (.var 1) (.var 0)) ∧ ¬ Small (.ap (.var 1) (.var 0)) := by
  have r : Reach (.var 0) := (Reach.initial (.unary .x)).probe.move (.one .x _)
  refine ⟨r.probe, ?_⟩
  rintro ⟨i, _, p, a⟩
  cases p with
  | refl => exact Nat.succ_ne_zero 0 (Eq.trans a.1 (Eq.symm a.2))
  | step m => cases m with
    | left g | right g => cases g

theorem impossible_partial : ¬ Reach (.ap (.two .x) (.ap (.var 1) (.var 0))) := by
  intro r
  exact two_names.2 (ready_small r (.partialTwo _ _)).pop

end FrontierResearch.ReadyBound
