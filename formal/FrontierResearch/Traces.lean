import FrontierResearch.Head

/-! Traces follow all forward reductions, including those below binders.
The index measures a proof already given. It is not a bound on proof search. -/
namespace FrontierResearch.Traces
open Lambda Substitution Head

inductive Trace : Nat → W → Tm → Prop where
  | var (i : Nat) : Trace 0 (.var i) (.var i)
  | ap : Trace k s a → Trace l t b → Trace (k+l+1) (.ap s t) (.ap a b)
  | head : Move s t → Trace k t a → Trace (k+1) s a
  | lam : Trace k (probe s) a → Trace (k+1) s (.lam a)
  | eta : Trace k (probe s) (.ap (lift 0 a) (.var 0)) → Trace (k+2) s a

def Reads (s : W) (a : Tm) := ∃ k, Trace k s a

theorem Trace.reads (p : Trace k s a) : Reads s a := ⟨k, p⟩
theorem Reads.ap (p : Reads s a) (q : Reads t b) : Reads (.ap s t) (.ap a b) := by
  obtain ⟨_, h⟩ := p
  obtain ⟨_, g⟩ := q
  exact (h.ap g).reads

theorem Reads.head (m : Move s t) (p : Reads t a) : Reads s a := by
  obtain ⟨_, h⟩ := p
  exact (h.head m).reads

theorem Reads.lam (p : Reads (probe s) a) : Reads s (.lam a) := by
  obtain ⟨_, h⟩ := p
  exact h.lam.reads

theorem Reads.eta (p : Reads (probe s) (.ap (lift 0 a) (.var 0))) : Reads s a := by
  obtain ⟨_, h⟩ := p
  exact h.eta.reads

theorem Trace.up (p : Trace n s a) (k : Nat) :
    Trace n (s.up k) (lift k a) := by
  induction p generalizing k with
  | var => exact .var _
  | ap _ _ l r => exact .ap (l k) (r k)
  | head m _ ih => exact .head (m.map _) (ih k)
  | lam _ ih =>
    apply Trace.lam
    rw [← probe_up]
    exact ih (k+1)
  | eta _ ih =>
    apply Trace.eta
    rw [← probe_up, lift_lift _ (Nat.zero_le k)]
    exact ih (k+1)

theorem Trace.sub (p : Trace n s a) (q : Trace l t b) (k : Nat) :
    Reads (s.sub k t) (subst k b a) := by
  induction p generalizing k t b with
  | var i =>
    simp only [W.sub, W.map, subst]
    split
    · exact q.reads
    · exact (Trace.var _).reads
  | ap _ _ left right => exact (left q k).ap (right q k)
  | head m _ ih => exact .head (m.map _) (ih q k)
  | lam _ ih =>
    apply Reads.lam
    rw [← probe_sub]
    exact ih (q.up 0) (k+1)
  | eta _ ih =>
    apply Reads.eta
    rw [← probe_sub, lift_subst_below _ _ (Nat.zero_le k)]
    exact ih (q.up 0) (k+1)

theorem Reads.apply (p : Reads (probe s) a) (q : Trace l t b) :
    Reads (.ap s t) (subst 0 b a) := by
  obtain ⟨_, h⟩ := p
  simpa only [probe_cancel] using h.sub q 0

theorem step_up (h : Step a b) (k : Nat) : Step (lift k a) (lift k b) := by
  induction h generalizing k with
  | beta =>
    rw [lift_subst_above _ _ (Nat.zero_le k)]
    exact .beta _ _
  | eta =>
    simp only [lift, ← lift_lift _ (Nat.zero_le k)]
    exact .eta _
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)
  | under _ ih => exact .under (ih (k+1))

/-- Exposing a binder and preserving a contraction need each other at smaller traces. -/
theorem Trace.preserve (p : Trace n s a) :
    (∀ {b}, Step a b → Reads s b) ∧
    (∀ {b}, a = .lam b → Reads (probe s) b) := by
  induction p with
  | var => constructor <;> intro b h <;> cases h
  | ap h g l r =>
    constructor
    · intro b e
      cases e with
      | beta => exact (l.2 rfl).apply g
      | left h' => exact (l.1 h').ap g.reads
      | right g' => exact h.reads.ap (r.1 g')
    · intro b e; cases e
  | head m _ ih =>
    exact ⟨fun h => .head m (ih.1 h), fun e => .head (.left (m.map _)) (ih.2 e)⟩
  | lam h ih =>
    constructor
    · intro b e
      cases e with
      | under e => exact (ih.1 e).lam
      | eta => exact h.reads.eta
    · intro b e; cases e; exact h.reads
  | eta h ih =>
    constructor
    · intro b e
      exact (ih.1 (.left (step_up e 0))).eta
    · intro b e
      cases e
      simpa only [Substitution.rename] using ih.1 (.beta (lift 1 b) (.var 0))

theorem Reads.steps (p : Reads s a) (h : Steps a b) : Reads s b := by
  induction h with
  | refl => exact p
  | more m _ ih =>
    obtain ⟨_, g⟩ := p
    exact ih (g.preserve.1 m)

theorem initial (s : W) : Reads s s.term := by
  induction s with
  | var i => exact (Trace.var i).reads
  | ap _ _ l r => exact l.ap r
  | one a =>
    apply Reads.lam
    apply Reads.head (Move.one a (.var 0))
    induction a with
    | x => exact (Trace.var 0).reads
    | fork _ _ l r => exact l.ap r
  | two b =>
    apply Reads.lam
    apply Reads.lam
    apply Reads.head (Move.two b (.var 1) (.var 0))
    induction b with
    | x => exact (Trace.var 1).reads
    | y => exact (Trace.var 0).reads
    | fork _ _ l r => exact l.ap r

theorem Trace.opened (p : Trace n s a) :
    Trace (n+1) (probe s) (.ap (lift 0 a) (.var 0)) :=
  .ap (p.up 0) (.var 0)

/-- A disappearing binder costs two units. Opening the opposite trace
costs only one, even when the two histories disagree about every binder. -/
theorem merge (p : Trace n s a) (q : Trace m t a) : J s t := by
  cases p with
  | head h f => exact .first h (merge f q)
  | eta f => exact (merge f q.opened).unprobe
  | var i =>
    cases q with
    | var => exact .var _
    | head h g => exact .second h (merge (.var i) g)
    | eta g => exact (merge (Trace.var i).opened g).unprobe
  | lam f =>
    cases q with
    | lam g => exact (merge f g).unprobe
    | head h g => exact .second h (merge f.lam g)
    | eta g => exact (merge f.lam.opened g).unprobe
  | ap f u =>
    cases q with
    | ap g v => exact .split (merge f g) (merge u v)
    | head h g => exact .second h (merge (f.ap u) g)
    | eta g => exact (merge (f.ap u).opened g).unprobe
termination_by n + m
decreasing_by all_goals omega

theorem complete (h : Convert s.term t.term) : J s t := by
  obtain ⟨_, l, r⟩ := (ChurchRosser.convert_iff_join _ _).mp h
  obtain ⟨_, p⟩ := (initial s).steps l
  obtain ⟨_, q⟩ := (initial t).steps r
  exact merge p q

theorem open_iff (s t : W) : J s t ↔ Convert s.term t.term :=
  ⟨J.sound, complete⟩

/-- The original quantifiers, with no termination assumption on either input. -/
theorem mixed_iff (s t : Mix) : Equal s t ↔ J (closed s) (closed t) := by
  rw [open_iff, closed_term, closed_term]
  rfl

theorem same (s : W) : J s s := complete (.path (.refl _))
theorem flip (p : J s t) : J t s := complete (.symm p.sound)
theorem chain (p : J s t) (q : J t u) : J s u := complete (.trans p.sound q.sound)

/-- The dual conditions for rejecting a pair. No finiteness or effectiveness
is implied by the mere existence of such a relation. -/
structure Blocks (F : W → W → Prop) : Prop where
  variableCase : ∀ i, ¬ F (.var i) (.var i)
  split : ∀ {s t u v}, F (.ap s u) (.ap t v) → F s t ∨ F u v
  first : ∀ {s s' t}, F s t → Move s s' → F s' t
  second : ∀ {s t t'}, F s t → Move t t' → F s t'
  test : ∀ {s t}, F s t → Ready s ∨ Ready t → F (probe s) (probe t)

theorem Blocks.excludes (b : Blocks F) (h : J s t) : ¬ F s t := by
  induction h with
  | var => exact b.variableCase _
  | split _ _ l r => exact fun p => (b.split p).elim l r
  | first m _ ih => exact fun p => ih (b.first p m)
  | second m _ ih => exact fun p => ih (b.second p m)
  | test ready _ ih => exact fun p => ih (b.test p ready)

theorem blocked_iff (s t : W) :
    (∃ F, Blocks F ∧ F s t) ↔ ¬ Convert s.term t.term := by
  rw [← open_iff]
  constructor
  · rintro ⟨_, b, p⟩ h
    exact b.excludes h p
  · intro h
    refine ⟨fun a b => ¬ J a b, ?_, h⟩
    constructor
    · exact fun i p => p (.var i)
    · intro a b x y bad
      by_cases q : J a b
      · exact .inr fun r => bad (.split q r)
      · exact .inl q
    · exact fun p m h => p (.first m h)
    · exact fun p m h => p (.second m h)
    · exact fun p r h => p (.test r h)

/-- The two probes in the opening example. -/
theorem eta_control : J (closed A) (closed I) := by
  apply J.test (.inl (.two _))
  apply J.second (.one .x (.var 0))
  apply J.test (.inl (.partialTwo _ _))
  apply J.first (.two (.fork .x .y) (.var 1) (.var 0))
  exact .split (.var 1) (.var 0)

theorem erase_control : J (closed (.app (.app K I) (.app M M))) (closed I) :=
  (mixed_iff _ _).mp erase_example

theorem duplicate_control :
    J (closed (.app (.app L M) I)) (closed (.app M (.app I I))) :=
  (mixed_iff _ _).mp lark_example

theorem binary_negative : ¬ J (closed K) (closed A) := by
  intro e
  have useBoth := J.split (J.split e ((mixed_iff I I).mp (.path (.refl _))))
    ((mixed_iff M M).mp (.path (.refl _)))
  have k : J (closed (.app (.app K I) M)) (closed I) :=
    .first (.two .x _ _) ((mixed_iff I I).mp (.path (.refl _)))
  have a : J (closed (.app (.app A I) M)) (closed M) :=
    .first (.two (.fork .x .y) _ _) (.first (.one .x _) ((mixed_iff M M).mp (.path (.refl _))))
  have eq : Equal (embed (.atom .x)) (embed (.atom (.fork .x .x))) :=
    .trans (.symm k.sound) (.trans useBoth.sound a.sound)
  exact (by decide : ¬ decide (code (.atom .x) = code (.atom (.fork .x .x))) = true)
    ((ChurchRosser.unary_equal _ _).mpr eq)

def triple := W.one (.fork (.fork .x .x) .x)
def growing : Nat → W
  | 0 => .ap triple triple
  | k+1 => .ap (growing k) triple

theorem grow (k : Nat) : Move (growing k) (growing (k+1)) := by
  induction k with
  | zero => exact .one (.fork (.fork .x .x) .x) _
  | succ _ ih => exact .left ih

theorem growing_negative (k : Nat) : ¬ J (growing k) (closed (.app M M)) := by
  induction k with
  | zero =>
    let p := Word.atom (.fork (.fork .x .x) .x)
    let d := Word.atom (.fork .x .x)
    intro h
    have eq : Equal (embed (.app p p)) (embed (.app d d)) := h.sound
    have bad : ¬ decide (code (.app p p) = code (.app d d)) = true := by
      dsimp only [p, d]
      decide
    exact bad ((ChurchRosser.unary_equal _ _).mpr eq)
  | succ k ih => exact fun h => ih (.first (grow k) h)

end FrontierResearch.Traces
