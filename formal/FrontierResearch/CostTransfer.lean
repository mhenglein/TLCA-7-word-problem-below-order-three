import FrontierResearch.SoleProof
import FrontierResearch.WeakOpen

/-! Pull a counted four-rule derivation back through weak contractions
in application contexts. No restriction to the one-letter alphabet. -/
namespace FrontierResearch.CostTransfer
open Head SoleProof

/-- Simultaneous contractions in disjoint subtrees. -/
inductive Batch : W → W → Prop where
  | same (s) : Batch s s
  | move : Move s t → Batch s t
  | ap : Batch s t → Batch u v → Batch (.ap s u) (.ap t v)

/-- All selected contractions lie inside arguments of the head. -/
inductive Args : W → W → Prop where
  | var (i) : Args (.var i) (.var i)
  | one (a) : Args (.one a) (.one a)
  | two (b) : Args (.two b) (.two b)
  | ap : Args s t → Batch u v → Args (.ap s u) (.ap t v)

variable {s t u v x y : W} {n : Nat}

theorem Args.same (w : W) : Args w w := by
  induction w with
  | var | one | two => constructor
  | ap _ _ ih _ => exact .ap ih (.same _)

theorem Args.batch (p : Args s t) : Batch s t := by
  induction p with
  | var | one | two => exact .same _
  | ap _ h ih => exact .ap ih h

theorem Args.ready (p : Args s t) (r : Ready t) : Ready s := by
  cases r with
  | one | two => cases p; constructor
  | partialTwo =>
    cases p with
    | ap q _ => cases q; exact .partialTwo _ _

/-- Expose the possible head step before looking at the proof. -/
theorem expose (p : Batch s t) : ∃ w, Path s w ∧ Args w t := by
  induction p with
  | same => exact ⟨_,.stop,.same _⟩
  | move m => exact ⟨_,.go m .stop,.same _⟩
  | ap op r ih =>
    obtain ⟨w,l,q⟩ := ih
    refine ⟨.ap w _,?_,.ap q r⟩
    clear q op
    induction l with
    | stop => exact .stop
    | go m _ rest => exact .go (.left m) rest

theorem Batch.fill (p : Batch s t) (a : Shape) :
    Batch (a.fill W.ap s) (a.fill W.ap t) := by
  induction a with
  | x => exact p
  | fork _ _ l r => exact .ap l r

theorem Batch.body (p : Batch s t) (q : Batch u v) (b : Lambda.Body) :
    Batch (Head.body s u b) (Head.body t v b) := by
  induction b with
  | x => exact p
  | y => exact q
  | fork _ _ l r => exact .ap l r

/-- Contracting the head copies the selected argument steps exactly
where the corresponding parameter occurs. -/
theorem commute (m : Move t v) (p : Args s t) :
    ∃ w, Move s w ∧ Batch w v := by
  induction m generalizing s with
  | one a =>
    cases p with
    | ap q h => cases q; exact ⟨_,.one _ _,h.fill a⟩
  | two b =>
    cases p with
    | ap q k =>
      cases q with
      | ap l h => cases l; exact ⟨_,.two _ _ _,h.body k b⟩
  | left _ ih =>
    cases p with
    | ap q h =>
      obtain ⟨_,a,b⟩ := ih q
      exact ⟨_,.left a,.ap b h⟩

theorem Batch.map (p : Batch s t) (ρ : Nat → W) :
    Batch (s.map ρ) (t.map ρ) := by
  induction p with
  | same => exact .same _
  | move m => exact .move (m.map ρ)
  | ap _ _ l r => exact .ap l r

theorem Batch.probe (p : Batch s t) : Batch (Head.probe s) (Head.probe t) :=
  .ap (p.map _) (.same _)

/-- Recursion is on the derivation, including zero-cost head steps. -/
theorem pull (e : D n s t) (p : Batch x s) : D n x t := by
  induction e generalizing x with
  | var =>
    obtain ⟨w,l,q⟩ := expose p
    cases q
    exact restore l .stop (.var _)
  | split i j _ _ ih ig =>
    obtain ⟨w,l,q⟩ := expose p
    cases q with
    | ap r h => exact restore l .stop (.split i j (ih r.batch) (ig h))
  | first m _ ih =>
    obtain ⟨w,l,q⟩ := expose p
    obtain ⟨_,k,r⟩ := commute m q
    exact restore l .stop (.first k (ih r))
  | second m _ ih => exact .second m (ih p)
  | test h _ ih =>
    obtain ⟨w,l,q⟩ := expose p
    exact restore l .stop (.test (h.imp q.ready id) (ih q.batch.probe))

theorem ofStep (p : WeakOpen.Weak x s) : Batch x s := by
  induction p with
  | one => exact .move (.one _ _)
  | two => exact .move (.two _ _ _)
  | left _ ih => exact .ap ih (.same _)
  | right _ ih => exact .ap (.same _) ih

theorem left (p : WeakOpen.Path x s) (e : D n s t) : D n x t := by
  induction p with
  | refl => exact e
  | step m _ ih => exact pull (ih e) (ofStep m)

/-- Full contextual weak reduction on both sides, at the original index. -/
theorem backwards (p : WeakOpen.Path x s) (q : WeakOpen.Path y t)
    (e : D n s t) : D n x y :=
  left p (flip (left q (flip e)))

/-- The marked argument reduces under the duplicating head. -/
theorem duplicate (i : Nat) :
    D 1 (.ap (.one (.fork .x .x)) (.ap (.one .x) (.var i)))
      (.ap (.var i) (.var i)) := by
  have p : WeakOpen.Path (.ap (.one .x) (.var i)) (.var i) :=
    .step (.one .x _) (.refl _)
  apply backwards (p.right _) (.refl _)
  exact .first (.one _ _) (.split (by decide : 0 < 1) (by decide : 0 < 1)
    (.var i) (.var i))

/-- A partial first projection carries an argument through a fresh test. -/
theorem fresh (i : Nat) :
    D 1 (.ap (.two .x) (.ap (.one .x) (.var i))) (.ap (.two .x) (.var i)) := by
  have p : WeakOpen.Path (.ap (.one .x) (.var i)) (.var i) :=
    .step (.one .x _) (.refl _)
  apply backwards (p.right _) (.refl _)
  exact .test (.inl (.partialTwo _ _))
    (.first (.two _ _ _) (.second (.two _ _ _) (.var (i+1))))

/-- One split is really necessary for this pair. -/
theorem needSplit (i : Nat) : ¬ D 0 (.ap (.var i) (.var i)) (.ap (.var i) (.var i)) := by
  intro e
  cases e with
  | split h => exact Nat.not_lt_zero _ h
  | first m | second m => cases m with | left p => cases p

end FrontierResearch.CostTransfer
