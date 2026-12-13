import FrontierResearch.ReadyBound

/-! After one common reduction, no further weak reduction can put any
name other than one chosen name in a ready subword. -/
namespace FrontierResearch.CommonName
open Head WeakOpen ReadyBound

abbrev Only (i : Nat) := Uses (· = i)

/-- A subword, including the whole word. -/
inductive Part : W → W → Prop where
  | self (s) : Part s s
  | left : Part s x → Part s (.ap x y)
  | right : Part s y → Part s (.ap x y)

def AllReady (i : Nat) (s : W) := ∀ ⦃u⦄, Part u s → Ready u → Only i u

theorem only_ready (h : Only i s) : AllReady i s := by
  intro u p _
  induction p with
  | self => exact h
  | left _ ih => exact ih h.1
  | right _ ih => exact ih h.2

/-- Outside the pieces any variable can occur, with no bound on how many. -/
inductive Piece (i : Nat) : W → Prop where
  | var (j) : Piece i (.var j)
  | block : Only i x → ¬Terminal x → Piece i x

abbrev Loose (i : Nat) := Tree (Piece i)

theorem loose_pop (h : Loose i (.ap (.two b) x)) : Loose i x := by
  cases h with
  | fork _ r => exact r
  | leaf p =>
    cases p with
    | block a n => exact .leaf (.block a.2 fun t => n (t.push b))

theorem loose_step (h : Loose i s) (m : Weak s t) : Loose i t := by
  induction h generalizing t with
  | leaf p =>
    cases p with
    | var => cases m
    | block a n => exact .leaf (.block (Uses.step a m) fun t => n (t.before m))
  | fork l r il ir =>
    cases m with
    | one => exact r.copy _
    | two => exact (loose_pop l).body r _
    | left p => exact .fork (il p) r
    | right p => exact .fork l (ir p)

theorem no_bare (h : Loose i (.two b)) : False := by
  cases h with
  | leaf p => cases p with
    | block _ n => exact n ⟨_, .refl _, .base _⟩

theorem loose_ready (h : Loose i s) : AllReady i s := by
  induction h with
  | leaf p =>
    cases p with
    | var => intro _ p r; cases p; cases r
    | block a _ => exact only_ready a
  | fork l _ il ir =>
    intro u p r
    cases p with
    | self => cases r; exact (no_bare l).elim
    | left a => exact il a r
    | right a => exact ir a r

theorem only_rename (p : Only i s) (f) : Only (f i) (rename f s) := by
  induction s with
  | var => exact congrArg f p
  | one | two => trivial
  | ap _ _ l r => exact ⟨l p.1, r p.2⟩

theorem loose_rename (h : Loose i s) (f) : Loose (f i) (rename f s) := by
  induction h with
  | fork _ _ l r => exact .fork l r
  | leaf p =>
    cases p with
    | var => exact .leaf (.var _)
    | block a n => exact .leaf (.block (only_rename a f) fun t => n (reflect_terminal t))

inductive Kind where
  | only
  | loose

def Target (i : Nat) : Kind → W → Prop
  | .only => Only i
  | .loose => Loose i

theorem Target.after (a : Target i k s) (p : Path s t) : Target i k t := by
  induction p with
  | refl => exact a
  | step m _ ih =>
    apply ih
    cases k with
    | only => exact Uses.step a m
    | loose => exact loose_step a m

theorem Target.all (a : Target i k s) : AllReady i s := by
  cases k with
  | only => exact only_ready a
  | loose => exact loose_ready a

/-- A whole-word path may precede the choice of pieces. -/
def Can (i : Nat) (k : Kind) (s : W) := ∃ t, Path s t ∧ Target i k t

theorem Can.join (a : Can i k s) (b : Can i k t) : Can i k (.ap s t) := by
  obtain ⟨_, p, l⟩ := a
  obtain ⟨_, q, r⟩ := b
  refine ⟨_, (p.left _).trans (q.right _), ?_⟩
  cases k with
  | only => exact ⟨l, r⟩
  | loose => exact Tree.fork l r

theorem Can.pop (a : Can i k (.ap (.two b) x)) : Can i k x := by
  obtain ⟨_, p, h⟩ := a
  obtain ⟨_, rfl, q⟩ := partial_path p rfl
  refine ⟨_, q, ?_⟩
  cases k with
  | only => exact h.2
  | loose => exact loose_pop h

theorem Can.after (a : Can i k s) (m : Weak s t) : Can i k t := by
  obtain ⟨_, p, h⟩ := a
  obtain ⟨_, q, r⟩ := confluence (.step m (.refl _)) p
  exact ⟨_, q, h.after r⟩

theorem Can.renamed (a : Can i k s) (f : Nat → Nat) : Can (f i) k (rename f s) := by
  obtain ⟨t, p, h⟩ := a
  refine ⟨rename f t, ?_, ?_⟩
  · clear h
    induction p with
    | refl => exact .refl _
    | step m _ ih => exact .step (map_weak m _) ih
  cases k with
  | only => exact only_rename h f
  | loose => exact loose_rename h f

/-- For each application, choose jointly for its two children. -/
def Joint : W → Prop
  | .ap s t => Joint s ∧ Joint t ∧ ∃ i k, Can i k s ∧ Can i k t
  | _ => True

theorem tree_joint (p : Tree (fun x => Joint x ∧ Can i k x) s) : Joint s ∧ Can i k s := by
  induction p with
  | leaf h => exact h
  | fork _ _ l r => exact ⟨⟨l.1, r.1, i, k, l.2, r.2⟩, l.2.join r.2⟩

theorem Joint.after (h : Joint s) (m : Weak s t) : Joint t := by
  induction m with
  | one a x =>
    obtain ⟨i, k, _, r⟩ := h.2.2
    have y : Tree (fun u => Joint u ∧ Can i k u) x := .leaf ⟨h.2.1, r⟩
    exact (tree_joint (y.copy a)).1
  | two b x y =>
    obtain ⟨i, k, l, r⟩ := h.2.2
    have u : Tree (fun w => Joint w ∧ Can i k w) x := .leaf ⟨h.1.2.1, l.pop⟩
    have v : Tree (fun w => Joint w ∧ Can i k w) y := .leaf ⟨h.2.1, r⟩
    exact (tree_joint (u.body v b)).1
  | left m ih =>
    obtain ⟨i, k, l, r⟩ := h.2.2
    exact ⟨ih h.1, h.2.1, i, k, l.after m, r⟩
  | right m ih =>
    obtain ⟨i, k, l, r⟩ := h.2.2
    exact ⟨h.1, ih h.2.1, i, k, l, r.after m⟩

theorem Joint.renamed (h : Joint s) (f) : Joint (rename f s) := by
  induction s with
  | var | one | two => trivial
  | ap _ _ il ir =>
    obtain ⟨i, k, l, r⟩ := h.2.2
    exact ⟨il h.1, ir h.2.1, f i, k, l.renamed f, r.renamed f⟩

theorem Joint.can (h : Joint s) : ∃ i k, Can i k s := by
  cases s with
  | var j => exact ⟨j, .only, _, .refl _, rfl⟩
  | one | two => exact ⟨0, .only, _, .refl _, trivial⟩
  | ap =>
    obtain ⟨i, k, l, r⟩ := h.2.2
    exact ⟨i, k, l.join r⟩

/-- A stack supplies a closed reduct. Otherwise even a one-name target can
be viewed as a piece, and accepts any additional variable as a sibling. -/
theorem Joint.append (h : Joint s) (j) : Joint (.ap s (.var j)) := by
  refine ⟨h, trivial, ?_⟩
  by_cases a : Terminal s
  · exact ⟨j, .only, a.single j, _, .refl _, rfl⟩
  obtain ⟨i, k, c⟩ := h.can
  refine ⟨i, .loose, ?_, _, .refl _, Tree.leaf (.var _)⟩
  cases k with
  | loose => exact c
  | only =>
    obtain ⟨_, p, u⟩ := c
    exact ⟨_, p, Tree.leaf (.block u fun ⟨_, q, b⟩ => a ⟨_, p.trans q, b⟩)⟩

theorem initial (m : Lambda.Mix) : Joint (closed m) ∧ Can 0 .only (closed m) := by
  induction m with
  | unary | binary => exact ⟨trivial, _, .refl _, trivial⟩
  | app _ _ l r => exact ⟨⟨l.1, r.1, 0, .only, l.2, r.2⟩, l.2.join r.2⟩

theorem joint (h : Reach s) : Joint s := by
  induction h with
  | initial m => exact (initial m).1
  | step _ m ih => exact ih.after m
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2.1
  | ren _ f ih => exact ih.renamed f
  | append _ j ih => exact ih.append j

theorem common (h : Reach s) :
    ∃ i v, Path s v ∧ ∀ ⦃t u⦄, Path v t → Part u t → Ready u → Only i u := by
  obtain ⟨i, _, v, p, a⟩ := (joint h).can
  exact ⟨i, v, p, fun _ _ q b r => (a.after q).all b r⟩

/- B x y = (x y) (x y), C x y = (x x) (x y) and K x y = x.
For E = K C a, the term (C E) (C b) has two different visible names.
Contracting E suffices to remove a from all future terms. -/
def B : Lambda.Body := .fork (.fork .x .y) (.fork .x .y)
def C : Lambda.Body := .fork (.fork .x .x) (.fork .x .y)
def E : W := .ap (.ap (.two .x) (.two C)) (.var 0)
def exampleWord : W := .ap (.ap (.two C) E) (.ap (.two C) (.var 1))

theorem example_reached : Reach exampleWord := by
  have a := (Reach.initial (.app (.binary B) (.app (.binary .x) (.binary C)))).append 0
  have b : Reach (.ap E E) := a.step (.two B _ _)
  have m : Weak E (.two C) := .two .x _ _
  have c : Reach (.ap (.two C) E) := b.step (.left m)
  have d : Reach (.ap (.ap E E) (.ap E (.var 1))) := (c.append 1).step (.two C _ _)
  exact (d.step (.left (.left m))).step (.right (.left m))

theorem before_choice : ¬ ∃ i, AllReady i exampleWord := by
  rintro ⟨i, h⟩
  have a : 0 = i := (h (.left (.self _)) (.partialTwo _ _)).2.2
  have b : 1 = i := (h (.right (.self _)) (.partialTwo _ _)).2
  exact Nat.succ_ne_zero 0 (b.trans a.symm)

theorem after_choice :
    ∃ v, Weak exampleWord v ∧ ∀ ⦃t⦄, Path v t → AllReady 1 t := by
  have m : Weak E (.two C) := .two .x _ _
  have a : Only 1 (.ap (.ap (.two C) (.two C)) (.ap (.two C) (.var 1))) :=
    ⟨⟨trivial, trivial⟩, trivial, rfl⟩
  exact ⟨_, .left (.right m), fun _ q => only_ready (Uses.path a q)⟩

end FrontierResearch.CommonName
