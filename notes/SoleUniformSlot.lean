/-!
Transport along a chosen route at one finite ceiling.
A successful intervention must have the given suffix on the other
source. Every step after leaving that source stays outside the set
that misses the chosen target. Directions include prefix removal.
-/
namespace SoleUniformSlot

inductive Tag where
  | low
  | own
  | other
  | goal
  | later

structure Stage (α ι : Type) where
  kind : α → Tag
  wide : α → Prop
  side : α → Prop
  rel : α → α → Prop
  use : α → ι → Prop
  go : α → ι → α
  miss : ∀ {x}, side x → kind x ≠ .goal
  stay : ∀ {x i}, side x → kind x = .low → use x i → side (go x i)
  move : ∀ {x i}, wide x → kind x ≠ .later → kind x ≠ .goal → use x i → wide (go x i)
  expose : ∀ {x y i}, wide x → wide y → rel x y → use x i →
    use y i ∧ rel (go x i) (go y i)
  finish : ∀ {x y}, wide x → wide y → rel x y → kind x = .goal → kind y = .goal
  early : ∀ {x y}, wide x → wide y → rel x y → kind x = .low →
    kind y ≠ .goal ∧ kind y ≠ .later

variable {α ι : Type} {V : Stage α ι} {a b x y : α} {i : ι} {s : List ι}

/-- a is a low representative of the original row.
    b is the other row on the original parameter. -/
structure Reps (V : Stage α ι) (a b : α) : Prop where
  small : V.side a
  wa : V.wide a
  wb : V.wide b
  ka : V.kind a = .low
  kb : V.kind b = .other

structure Guard (V : Stage α ι) (a b x : α) : Prop where
  wide : V.wide x
  low : V.kind x = .low
  back : ∀ {y}, V.wide y → V.rel x y → V.kind y = .own → V.rel x a
  across : ∀ {y}, V.wide y → V.rel x y → V.kind y = .other → V.rel x b

inductive Route (V : Stage α ι) (a b : α) : α → List ι → Prop where
  | last {x : α} : V.wide x → V.kind x = .goal → Route V a b x []
  | via {x : α} {i : ι} {s : List ι} : Guard V a b x → V.use x i →
    Route V a b (V.go x i) s → Route V a b x (i::s)

inductive Carries (V : Stage α ι) : α → List ι → Prop where
  | last {x : α} : V.wide x → V.kind x = .goal → Carries V x []
  | via {x : α} {i : ι} {s : List ι} : V.wide x → V.kind x = .low → V.use x i →
    Carries V (V.go x i) s → Carries V x (i::s)

theorem outside (p : Carries V x s) : ¬ V.side x := by
  induction p with
  | last _ goal => exact fun h => V.miss h goal
  | via _ low step _ ih => exact fun h => ih (V.stay h low step)

inductive Hit (V : Stage α ι) (b : α) : α → List ι → Prop where
  | now {x : α} {i : ι} {s : List ι} : V.rel x b → V.use b i → Carries V (V.go b i) s → Hit V b x (i::s)
  | later {x : α} {i : ι} {s : List ι} : Hit V b (V.go x i) s → Hit V b x (i::s)

theorem transport (r : Reps V a b) (p : Route V a b x s)
    (w : V.wide y) (e : V.rel x y) : Hit V b x s ∨ Carries V y s := by
  induction p generalizing y with
  | last wx goal => exact .inr (.last w (V.finish wx w e goal))
  | @via x i s guard step _ ih =>
    have move : ∀ {v}, V.wide v → V.rel x v → V.kind v ≠ .later → V.kind v ≠ .goal →
        Hit V b x (i::s) ∨ (V.use v i ∧ Carries V (V.go v i) s) := by
      intro v wv ev later goal
      obtain ⟨allowed, eq⟩ := V.expose guard.wide wv ev step
      rcases ih (V.move wv later goal allowed) eq with hit | tail
      · exact .inl (.later hit)
      exact .inr ⟨allowed, tail⟩
    obtain ⟨ng,nl⟩ := V.early guard.wide w e guard.low
    cases k : V.kind y with
    | goal => exact (ng k).elim
    | later => exact (nl k).elim
    | low =>
      rcases move w e nl ng with hit | ⟨allowed,tail⟩
      · exact .inl hit
      exact .inr (.via w k allowed tail)
    | own =>
      have ea := guard.back w e k
      rcases move r.wa ea (by rw [r.ka]; intro h; cases h) (by rw [r.ka]; intro h; cases h)
        with hit | ⟨allowed,tail⟩
      · exact .inl hit
      exact (outside tail (V.stay r.small r.ka allowed)).elim
    | other =>
      have eb := guard.across w e k
      rcases move r.wb eb (by rw [r.kb]; intro h; cases h) (by rw [r.kb]; intro h; cases h)
        with hit | ⟨allowed,tail⟩
      · exact .inl hit
      exact .inl (.now eb allowed tail)

theorem switch (r : Reps V a b) (p : Route V a b x s)
    (w : V.wide y) (d : V.side y) (e : V.rel x y) : Hit V b x s := by
  rcases transport r p w e with h | q
  · exact h
  exact (outside q d).elim

#print axioms outside
#print axioms transport
#print axioms switch

end SoleUniformSlot
