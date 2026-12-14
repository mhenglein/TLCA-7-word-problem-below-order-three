/-! Restrict equations using positive answers at one of infinitely many finite tests. -/
namespace FrontierResearch.Retention

/-- A bound from some point on, attained arbitrarily late. -/
def Peak (f : Nat → Nat) (n b : Nat) : Prop :=
  (∀ i, b ≤ i → f i ≤ n) ∧ ∀ t, ∃ i, t ≤ i ∧ f i = n

/-- The constants are existential. No uniform computation of them is asserted. -/
theorem recurrent (f : Nat → Nat) {m b : Nat} (bound : ∀ i, b ≤ i → f i ≤ m) :
    ∃ n start, Peak f n start := by
  classical
  induction m generalizing b with
  | zero =>
    refine ⟨0, b, bound, fun t => ⟨max b t, Nat.le_max_right _ _, ?_⟩⟩
    exact Nat.eq_zero_of_le_zero (bound _ (Nat.le_max_left _ _))
  | succ m ih =>
    by_cases often : ∀ t, ∃ i, t ≤ i ∧ f i = m+1
    · exact ⟨m+1, b, bound, often⟩
    have stop : ∃ t, ¬ ∃ i, t ≤ i ∧ f i = m+1 := Classical.not_forall.mp often
    obtain ⟨t, h⟩ := stop
    apply ih (b := max b t)
    intro i hi
    have le := bound i (Nat.le_trans (Nat.le_max_left _ _) hi)
    have ne : f i ≠ m+1 := fun e => h ⟨i, Nat.le_trans (Nat.le_max_right _ _) hi, e⟩
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le ne)

/-- Once the search has this many distinct successes, none is missing. -/
theorem enough {f : Nat → Nat} {n b i seen : Nat} (h : Peak f n b)
    (late : b ≤ i) (sound : seen ≤ f i) (done : n ≤ seen) : seen = f i :=
  Nat.le_antisymm sound (Nat.le_trans (h.1 i late) done)

variable {α : Type}

/-- The two projections are total. 'shown' denotes an explicit constructor.
    A name with a small constructor representative can be projected via that
    representative, even if projecting the name itself leaves the small set. -/
structure View (α : Type) where
  small : α → Prop
  mark : α → Prop
  shown : α → Prop
  child : Bool → α → α
  full : α → α → Prop
  keep : α → α → Prop
  allEq : Equivalence full
  partEq : Equivalence keep
  sound : ∀ {x y}, keep x y → full x y
  project : ∀ {x y}, keep x y → ∀ i, keep (child i x) (child i y)
  inside : ∀ {u}, small u → shown u → ∀ i, small (child i u)

variable {V : View α} {x y : α}

def Rep (V : View α) (x : α) : Prop := ∃ u, V.small u ∧ V.keep x u

def Expose (V : View α) (r : α → α → Prop) (x : α) : Prop :=
  ∃ u, V.small u ∧ V.shown u ∧ r x u

/-- The first field is ordinary closure off the boundary.
    The last two fields retain the two lists of positive answers. -/
structure Answers (V : View α) : Prop where
  plain : ∀ {u}, V.small u → V.mark u ∨ Expose V V.keep u
  openMark : ∀ {u}, V.small u → V.mark u → Expose V V.full u → Expose V V.keep u
  pairs : ∀ {u v}, V.small u → V.small v → V.mark u → V.mark v →
    V.full u v → V.keep u v

theorem follow (e : V.keep x y) (h : Expose V V.keep y) :
    ∀ i, Rep V (V.child i x) := by
  obtain ⟨u, su, vu, a⟩ := h
  exact fun i => ⟨_, V.inside su vu i, V.project (V.partEq.trans e a) i⟩

/-- Either two marks settle the comparison, or both sides can be followed.
    The chosen representatives never replace the terms in the full proof. -/
theorem transport (a : Answers V) (e : V.full x y) (rx : Rep V x) (ry : Rep V y) :
    V.keep x y ∨ ∀ i, Rep V (V.child i x) ∧ Rep V (V.child i y) := by
  obtain ⟨u, su, xu⟩ := rx
  obtain ⟨v, sv, yv⟩ := ry
  have uv := V.allEq.trans (V.allEq.symm (V.sound xu)) (V.allEq.trans e (V.sound yv))
  have pass : ∀ {s t}, V.small s → V.mark s → V.full s t →
      Expose V V.keep t → Expose V V.keep s := by
    rintro s t ss ms st ⟨w, sw, vw, tw⟩
    exact a.openMark ss ms ⟨w, sw, vw, V.allEq.trans st (V.sound tw)⟩
  have both (hu : Expose V V.keep u) (hv : Expose V V.keep v) :=
    fun i => And.intro (follow xu hu i) (follow yv hv i)
  rcases a.plain su with mu | hu <;> rcases a.plain sv with mv | hv
  · have eq := a.pairs su sv mu mv uv
    exact Or.inl (V.partEq.trans xu (V.partEq.trans eq (V.partEq.symm yv)))
  · exact Or.inr (both (pass su mu uv hv) hv)
  · exact Or.inr (both hu (pass sv mv (V.allEq.symm uv) hu))
  · exact Or.inr (both hu hv)

/-- An abstract finite comparison. In the application, induction on a common
    reduct supplies this tree. A retained unary name only uses its left child.
    The two-child case uses constructor congruence after active openings. -/
inductive Trace (V : View α) : α → α → Prop where
  | done {x y : α} (e : V.keep x y) : Trace V x y
  | outside {x y : α} (h : ¬ (Rep V x ∧ Rep V y)) : Trace V x y
  | step {x y : α} (e : V.full x y) (use : Bool → Prop)
      (fold : (∀ i, use i → V.keep (V.child i x) (V.child i y)) → V.keep x y)
      (next : ∀ i, use i → Trace V (V.child i x) (V.child i y)) : Trace V x y

theorem retain (a : Answers V) (w : Trace V x y) (rx : Rep V x) (ry : Rep V y) :
    V.keep x y := by
  induction w with
  | done e => exact e
  | outside h => exact (h ⟨rx, ry⟩).elim
  | step e use fold _ ih =>
    rcases transport a e rx ry with hit | both
    · exact hit
    · exact fold (fun i p => ih i p (both i).1 (both i).2)

theorem restrict (a : Answers V) (trace : ∀ u v, V.full u v → Trace V u v)
    (sx : V.small x) (sy : V.small y) : V.full x y ↔ V.keep x y :=
  ⟨fun e => retain a (trace x y e) ⟨x, sx, V.partEq.refl x⟩ ⟨y, sy, V.partEq.refl y⟩,
    fun e => V.sound e⟩

namespace Example

/-- The largest early value need not recur. -/
theorem transient : Peak (fun i => if i = 0 then 2 else 1) 1 1 ∧
    ¬ Peak (fun i => if i = 0 then 2 else 1) 1 0 := by
  constructor
  · constructor
    · intro i hi
      exact Nat.le_of_eq (if_neg (Nat.ne_of_gt hi))
    · exact fun t => ⟨t+1, Nat.le_succ _, if_neg (Nat.succ_ne_zero _)⟩
  · exact fun h => Nat.not_succ_le_self 1 (h.1 0 (Nat.le_refl 0))

/-- The first coordinate labels a class. The second distinguishes a
    constructor (0), a mark (1) and an outside child (2). -/
def toy (saved : Prop) : View (Nat × Nat) where
  small x := x.2 ≤ 1
  mark x := x.2 = 1
  shown x := x.2 = 0
  child _ x := (x.1, 2*x.2)
  full x y := x.1 = y.1
  keep x y := x.1 = y.1 ∧ (¬ saved → x.2 = y.2)
  allEq := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  partEq := ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun e => ⟨e.1.symm, fun h => (e.2 h).symm⟩,
    fun e f => ⟨e.1.trans f.1, fun h => (e.2 h).trans (f.2 h)⟩⟩
  sound e := e.1
  project e _ := ⟨e.1, fun h => congrArg (2 * ·) (e.2 h)⟩
  inside _ h _ := by rw [h]; exact Nat.zero_le _

theorem saved : Answers (toy True) where
  plain := by
    intro u _
    exact Or.inr ⟨(u.1, 0), Nat.zero_le _, rfl, rfl, fun h => (h trivial).elim⟩
  openMark := by
    intro u _ _ _
    exact ⟨(u.1, 0), Nat.zero_le _, rfl, rfl, fun h => (h trivial).elim⟩
  pairs _ _ _ _ e := ⟨e, fun h => (h trivial).elim⟩

theorem outsideChild (n : Nat) :
    ¬ (toy True).small ((toy True).child false (n, 1)) ∧
    Rep (toy True) ((toy True).child false (n, 1)) ∧
    ¬ (toy True).full (n, 1) (n+1, 0) := by
  have e : (toy True).keep (n, 1) (n, 1) := (toy True).partEq.refl _
  have witness := saved.openMark (u := (n, 1)) (Nat.le_refl _) rfl
    ⟨(n, 0), Nat.zero_le _, rfl, rfl⟩
  exact ⟨Nat.not_succ_le_self 1, follow e witness false, Nat.ne_of_lt (Nat.lt_succ_self _)⟩

/-- Without the presentation of 1 by 0 the full equality is lost, even
    though the two children support a finite trace ending outside. -/
theorem missed (n : Nat) :
    Trace (toy False) (n, 1) (n, 0) ∧
    (toy False).full (n, 1) (n, 0) ∧ ¬ (toy False).keep (n, 1) (n, 0) ∧
    ¬ Answers (toy False) := by
  have bad : ¬ (toy False).keep (n, 1) (n, 0) := fun e => Nat.succ_ne_zero 0 (e.2 id)
  have tr : Trace (toy False) (n, 1) (n, 0) := by
    refine .step rfl (fun _ => True) ?_ ?_
    · intro h
      exact (Nat.succ_ne_zero 1 ((h false trivial).2 id)).elim
    · intro i _
      apply Trace.outside
      rintro ⟨⟨u, su, e⟩, _⟩
      have h : 2 = u.2 := e.2 id
      exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_of_eq h) su)
  refine ⟨tr, rfl, bad, fun a => bad (retain a tr ?_ ?_)⟩
  · exact ⟨(n, 1), Nat.le_refl _, (toy False).partEq.refl _⟩
  · exact ⟨(n, 0), Nat.zero_le _, (toy False).partEq.refl _⟩

end Example

end FrontierResearch.Retention
