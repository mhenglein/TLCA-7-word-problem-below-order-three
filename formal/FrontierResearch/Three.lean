import FrontierResearch.Separate
import FrontierResearch.Collisions

/-! Three names suffice for all finite head proofs from closed inputs.
Only a ready side permits the three simultaneous tests. -/
namespace FrontierResearch.Three
open Head Lambda ReadyBound Shift Separate

def keep (d : Fin 3) (i : Nat) : Nat := if i = d.val then 0 else 1
def ask (d : Fin 3) (s : W) := probe (rename (keep d) s)

/-- Name 0 is fresh. The old d becomes 1 and all other names become 2. -/
inductive H : W → W → Prop where
  | var (i : Nat) : H (.var i) (.var i)
  | split : H s t → H u v → H (.ap s u) (.ap t v)
  | first : Move s u → H u t → H s t
  | second : Move t v → H s v → H s t
  | test : Ready s ∨ Ready t → (∀ d : Fin 3, H (ask d s) (ask d t)) → H s t

/- The unrestricted proof maps into H along any simultaneous renaming. -/
theorem mapped (p : J s t) (f) : H (rename f s) (rename f t) := by
  induction p generalizing f with
  | var => exact .var _
  | split _ _ il ir => exact .split (il _) (ir _)
  | first m _ ih => exact .first (m.map _) (ih _)
  | second m _ ih => exact .second (m.map _) (ih _)
  | test r _ ih =>
    refine .test (r.imp (fun a => a.map _) (fun b => b.map _)) ?_
    intro d
    unfold ask
    rw [compose, compose, ← rename_probe, ← rename_probe]
    exact ih _

theorem of_J (p : J s t) : H s t := by
  have e (w) : rename id w = w := by
    induction w with
    | var | one | two => rfl
    | ap _ _ l r => change W.ap (rename id _) (rename id _) = _; rw [l,r]
  simpa only [e] using mapped p id

abbrev Bounded (s : W) := Uses (· < 3) s
def Domain (s : W) := Reach s ∧ Bounded s

theorem Domain.initial (s : Mix) : Domain (closed s) := by
  refine ⟨.initial _, ?_⟩
  induction s with
  | unary | binary => trivial
  | app _ _ l r => exact ⟨l,r⟩

theorem Domain.parts (a : Domain (.ap s t)) : Domain s ∧ Domain t :=
  ⟨⟨a.1.left,a.2.1⟩,⟨a.1.right,a.2.2⟩⟩

theorem Domain.step (a : Domain s) (m : Move s t) : Domain t :=
  ⟨a.1.move m, a.2.step (move_weak m)⟩

theorem ask_bounded (d : Fin 3) (s) : Bounded (ask d s) := by
  refine ⟨?_, by change 0 < 3; decide⟩
  induction s with
  | var i =>
    change keep d i + 1 < 3
    unfold keep
    split <;> decide
  | one | two => trivial
  | ap _ _ l r => exact ⟨l,r⟩

theorem Domain.ask (a : Domain s) (d) : Domain (Three.ask d s) :=
  ⟨(a.1.ren _).probe, ask_bounded d s⟩

/-- The sole surviving name, if present, is distinguished by one test.
The algorithm need not find it or the weak reduction that exposes it. -/
theorem choice (a : Domain s) (r : Ready s) :
    ∃ d : Fin 3, ∀ t, J (rename (keep d) s) (rename (keep d) t) → J s t := by
  obtain ⟨i,u,p,h⟩ := ready_small a.1 r
  let d : Fin 3 := if hi : i < 3 then ⟨i,hi⟩ else 0
  have safe : Uses (SafeAt (keep d)) u := by
    have b := a.2.path p
    clear p
    induction u with
    | one | two => trivial
    | var j =>
      change j = i at h
      subst j
      change i < 3 at b
      change SafeAt (keep d) i
      intro k e
      by_cases ne : i = k
      · exact ne
      simp [keep, d, b, Ne.symm ne] at e
    | ap _ _ l r => exact ⟨l h.1 b.1, r h.2 b.2⟩
  exact ⟨d,fun _ e => after p safe e⟩

theorem H.sound (p : H s t) (a : Domain s) (b : Domain t) : J s t := by
  induction p with
  | var => exact .var _
  | split _ _ il ir =>
    exact .split (il a.parts.1 b.parts.1) (ir a.parts.2 b.parts.2)
  | first m _ ih => exact .first m (ih (a.step m) b)
  | second m _ ih => exact .second m (ih a (b.step m))
  | test r _ ih =>
    have old (d : Fin 3) := (ih d (a.ask d) (b.ask d)).unprobe
    rcases r with l | r
    · obtain ⟨d,k⟩ := choice a l
      exact k _ (old d)
    · obtain ⟨d,k⟩ := choice b r
      exact flip (k _ (flip (old d)))

theorem reached_iff (a : Domain s) (b : Domain t) :
    H s t ↔ Convert s.term t.term :=
  ⟨fun e => (e.sound a b).sound, fun e => of_J (Traces.complete e)⟩

theorem mixed_iff (s t : Mix) : Equal s t ↔ H (closed s) (closed t) := by
  rw [Traces.mixed_iff]
  exact ⟨of_J,fun h => h.sound (.initial _) (.initial _)⟩

/- Failure requires at least one failing test at a ready pair.
The existence of such a relation gives no bound on its description. -/
structure Blocks (F : W → W → Prop) : Prop where
  variableCase : ∀ i, ¬ F (.var i) (.var i)
  split : ∀ {s t u v}, F (.ap s u) (.ap t v) → F s t ∨ F u v
  first : ∀ {s u t}, F s t → Move s u → F u t
  second : ∀ {s t v}, F s t → Move t v → F s v
  test : ∀ {s t}, F s t → Ready s ∨ Ready t → ∃ d, F (ask d s) (ask d t)

theorem Blocks.excludes (b : Blocks F) (p : H s t) : ¬ F s t := by
  induction p with
  | var => exact b.variableCase _
  | split _ _ l r => exact fun e => (b.split e).elim l r
  | first m _ ih => exact fun e => ih (b.first e m)
  | second m _ ih => exact fun e => ih (b.second e m)
  | test r _ ih =>
    intro e
    obtain ⟨d,k⟩ := b.test e r
    exact ih d k

/-- The negative witness can be restricted to reached words on three names. -/
theorem blocked_iff (s t : Mix) : ¬ Equal s t ↔
    ∃ F, Blocks F ∧ (∀ {x y}, F x y → Domain x ∧ Domain y) ∧ F (closed s) (closed t) := by
  rw [mixed_iff]
  constructor
  · intro h
    refine ⟨fun x y => Domain x ∧ Domain y ∧ ¬ H x y, ?_,
      fun e => ⟨e.1,e.2.1⟩, .initial _, .initial _, h⟩
    constructor
    · exact fun _ e => e.2.2 (.var _)
    · intro x y u v e
      by_cases l : H x y
      · exact .inr ⟨e.1.parts.2, e.2.1.parts.2, fun p => e.2.2 (.split l p)⟩
      · exact .inl ⟨e.1.parts.1, e.2.1.parts.1, l⟩
    · exact fun e m => ⟨e.1.step m, e.2.1, fun p => e.2.2 (.first m p)⟩
    · exact fun e m => ⟨e.1, e.2.1.step m, fun p => e.2.2 (.second m p)⟩
    · intro x y e r
      have bad : ¬ ∀ d, H (ask d x) (ask d y) := fun p => e.2.2 (.test r p)
      obtain ⟨d,k⟩ := Classical.not_forall.mp bad
      exact ⟨d,e.1.ask d,e.2.1.ask d,k⟩
  · rintro ⟨_,b,_,e⟩ p
    exact b.excludes p e

theorem eta_control : H (closed A) (closed I) := by
  apply H.test (.inl (.two _))
  intro d
  apply H.second (.one .x (.var 0))
  apply H.test (.inl (.partialTwo _ _))
  intro k
  apply H.first (.two (.fork .x .y) _ _)
  exact .split (.var _) (.var _)

theorem negative_control : ¬ H (closed K) (closed A) :=
  fun p => Traces.binary_negative (p.sound (.initial _) (.initial _))

/- The domain matters. Wrap the three-name counterexample in K.
Each probe forgets at least one distinction even though the originals
are unequal. These open words cannot both be reached. -/
def wrap (w : W) := W.ap (closed K) w

theorem unwrap (p : J (wrap s) (wrap t)) : J s t := by
  have one (u : W) : J (.ap (wrap u) (.var 0)) u :=
    .first (.two .x _ _) (same _)
  exact chain (flip (one s)) (chain (.split p (.var _)) (one t))

theorem open_counterexample :
    ∃ s t, Bounded s ∧ Bounded t ∧ Ready s ∧ Ready t ∧ H s t ∧
      ¬ Convert s.term t.term := by
  obtain ⟨u,v,bu,bv,_,_,neq,images⟩ := Collisions.no_fixed_range 2
  have bound {s : W} (a : Uses (· ≤ 2) s) : Bounded (wrap s) := by
    refine ⟨trivial,?_⟩
    induction s with
    | var => exact Nat.lt_succ_of_le a
    | one | two => trivial
    | ap _ _ l r => exact ⟨l a.1,r a.2⟩
  refine ⟨wrap u,wrap v,bound bu,bound bv,.partialTwo _ _,.partialTwo _ _,?_,
    fun e => neq (unwrap (Traces.complete e)).sound⟩
  apply H.test (.inl (.partialTwo _ _))
  intro d
  have small : ∀ i, i ≤ 2 → keep d i < 2 := by
    intro i _
    unfold keep
    split <;> decide
  have e := Traces.complete (images _ small)
  have raised := mapped e (fun i => if i < 0 then i else i+1)
  exact .split (.split (of_J (same (closed K))) raised) (.var _)

end FrontierResearch.Three
