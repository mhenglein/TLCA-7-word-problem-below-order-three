/-!
Observation argument and two-bound induction of §§3 and 5 of
2026-12-14-sole-uniform-lift.md. This uses traces of left choices.
An event at position i denotes first reaching a raw root or a pure K
at that position. Both events may fail to occur on the inspected part.
Lengths, runs, and the two applications of the fixed-K test are premises.
-/
namespace SoleUniformLift

structure Trace where
  read : Nat → Option Nat
  raw : Nat → Prop
  fixed : Nat → Prop

/-- A zero after a fixed lag. All later possible starts through the
absolute limit m are excluded by their required zero. -/
def Run (t : Trace) (lag i m : Nat) : Prop :=
  t.read (i + lag) = some 0 ∧
  ∀ j, i < j → j ≤ m → t.read (j + lag) ≠ some 0

structure Gap (t : Trace) (b : Nat) : Prop where
  missing : ∀ n, t.read n = some (b+1) →
    ∃ i, i ≤ n ∧ (t.raw i ∨ t.fixed i)

structure Test (t : Trace) (b lag s w : Nat) : Prop where
  gap : Gap t b
  proposed : Run t lag s (s+w)
  entry : t.read (s+w) = some (b+1)
  atRaw : ∀ i, i ≤ s+w → t.raw i → Run t lag i (s+w)
  noFixed : ∀ i, i ≤ s+w → t.fixed i → False

variable {t : Trace} {b lag i j m s w : Nat}

theorem aligned (p : Run t lag i m) (q : Run t lag j m)
    (pi : i ≤ m) (qj : j ≤ m) : i = j := by
  apply Nat.le_antisymm
  · by_cases h : i ≤ j
    · exact h
    exact (q.2 i (Nat.lt_of_not_ge h) pi p.1).elim
  · by_cases h : j ≤ i
    · exact h
    exact (p.2 j (Nat.lt_of_not_ge h) qj q.1).elim

theorem locate (p : Test t b lag s w) : t.raw s := by
  obtain ⟨u,hu,h⟩ := p.gap.missing _ p.entry
  cases h with
  | inr hf => exact (p.noFixed u hu hf).elim
  | inl hr =>
    have e := aligned (p.atRaw u hu hr) p.proposed hu (Nat.le_add_right _ _)
    rw [← e]
    exact hr

/-- At the smaller bound use the fixed opposing K to exclude an
aligned raw event. At the larger bound use s=0 on a nonraw term. -/
def Conflict (b : Nat) : Prop :=
  ∃ (t : Trace) (lag s w : Nat), Test t b lag s w ∧ ¬ t.raw s

theorem impossible (p : Conflict b) : False := by
  obtain ⟨_,_,_,_,test,opposing⟩ := p
  exact opposing (locate test)

/-!
A child obligation is a pair of symbolic terms and a strictly smaller
ground witness size. There can be any number of children. In the raw
case a recovered parameter pair suffices. In a J comparison use both
actual child pairs. A pure/pure comparison can copy the whole proof.
-/
structure System (α : Type) where
  small : α → Prop
  large : α → Prop
  inc : ∀ {x}, small x → large x
  pure : α → Prop
  raw : α → Prop
  splitPure : ∀ x, pure x ∨ ¬ pure x
  splitRaw : ∀ x, raw x ∨ ¬ raw x
  middle : α → Prop
  ground : α → α → Nat → Prop
  sym : ∀ {x y n}, ground x y n → ground y x n
  lifted : α → α → Prop
  copy : ∀ {x y n}, ground x y n → pure x → pure y → lifted x y
  narrow : Nat
  wide : Nat
  barrier : ∀ {x y n}, ground x y n → pure x → large x → middle x →
    ¬ pure y → small y → Conflict narrow
  unique : ∀ {x y n}, ground x y n → large x → large y → raw x → ¬ raw y → Conflict wide
  child : α → α → Prop
  stays : ∀ {x a}, child x a → small x → ¬ pure x → small a
  staysPure : ∀ {x a}, child x a → pure x → pure a
  growth : ∀ {x a}, child x a → pure x → large x → ¬ middle x → large a
  descend : ∀ {x y n}, ground x y n → large x → large y →
    (¬ pure x → small x) → (¬ pure y → small y) → (raw x ↔ raw y) →
    (∀ a b k, child x a → child y b → k < n → ground a b k → lifted a b) →
    lifted x y

variable {α : Type} {S : System α} {x y a : α} {n : Nat}

def Good (S : System α) (x : α) := S.large x ∧ (¬ S.pure x → S.small x)

theorem closed (g : S.ground x y n) (hx : Good S x) (hy : Good S y)
    (mixed : S.pure x → S.pure y → False) (step : S.child x a) :
    Good S a := by
  cases S.splitPure x with
  | inl px =>
    have ny := mixed px
    have clear : ¬ S.middle x := fun h =>
      impossible (S.barrier g px hx.1 h ny (hy.2 ny))
    exact ⟨S.growth step px hx.1 clear, fun bad => (bad (S.staysPure step px)).elim⟩
  | inr px =>
    have sm := S.stays step (hx.2 px) px
    exact ⟨S.inc sm, fun _ => sm⟩

theorem lift (g : S.ground x y n) (hx : Good S x) (hy : Good S y) :
    S.lifted x y := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    have e : (S.pure x ∧ S.pure y) ∨ ¬ (S.pure x ∧ S.pure y) := by
      cases S.splitPure x with
      | inr h => exact .inr (fun p => h p.1)
      | inl h =>
        cases S.splitPure y with
        | inr l => exact .inr (fun p => l p.2)
        | inl l => exact .inl ⟨h,l⟩
    rcases e with both | mixed
    · exact S.copy g both.1 both.2
    have same : S.raw x ↔ S.raw y := by
      constructor
      · intro r
        cases S.splitRaw y with
        | inl z => exact z
        | inr z => exact (impossible (S.unique g hx.1 hy.1 r z)).elim
      · intro r
        cases S.splitRaw x with
        | inl z => exact z
        | inr z => exact (impossible (S.unique (S.sym g) hy.1 hx.1 r z)).elim
    apply S.descend g hx.1 hy.1 hx.2 hy.2 same
    intro a b k l r lt g'
    exact ih k lt g'
      (closed g hx hy (fun px py => mixed ⟨px,py⟩) l)
      (closed (S.sym g) hy hx (fun py px => mixed ⟨px,py⟩) r)

theorem initial (g : S.ground x y n) (hx : S.small x) (hy : S.small y) :
    S.lifted x y :=
  lift g ⟨S.inc hx, fun _ => hx⟩ ⟨S.inc hy, fun _ => hy⟩

#print axioms aligned
#print axioms locate
#print axioms lift
#print axioms initial

end SoleUniformLift
