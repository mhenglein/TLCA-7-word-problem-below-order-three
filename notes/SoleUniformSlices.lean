/-!
Against two intermediate sets, one for each missing target.
A single stage with later separation at a fixed proof ceiling.
Different later symbols should have different natural number tags.
-/
namespace SoleUniformSlices

inductive Mark where
  | low
  | row (s : Bool)
  | later (id : Nat)

structure View (α : Type) where
  code : α → Mark
  basic : α → Prop
  side : Bool → α → Prop
  wide : α → Prop
  target : Bool → Nat
  rel : α → α → Prop
  step : α → α → Prop
  flip : ∀ {x y}, rel x y → rel y x
  compose : ∀ {x y z}, rel x y → rel y z → rel x z
  project : ∀ {x y z}, rel x y → step x z → ∃ w, step y w ∧ rel z w
  inc : ∀ c {x}, basic x → side c x
  big : ∀ {c x}, side c x → wide x
  miss : ∀ {c x}, side c x → code x ≠ .later (target c)
  stay : ∀ {x z}, basic x → code x = .low → step x z → basic z
  keep : ∀ {c x z}, side c x → code x = .low → step x z → side c z
  next : ∀ {x z}, wide x → (∀ t, code x ≠ .later t) → step x z → wide z
  higher : ∀ {x y t}, wide x → wide y → rel x y → code x = .later t → code y = .later t
  distinct : ∀ {x y s b}, wide x → wide y → rel x y → code x = .row s → code y = .row b → s = b

variable {α : Type} {V : View α} {x y z : α} {n : Nat} {c s : Bool}

def Early (V : View α) (x : α) : Prop := ∀ t, V.code x ≠ .later t

inductive Path (V : View α) (c : Bool) : Nat → α → Prop where
  | done {x : α} : V.code x = .later (V.target c) → Path V c 0 x
  | more {n : Nat} {x y : α} : Early V x → V.step x y → Path V c n y → Path V c (n+1) x

theorem broad (h : V.basic x) : V.wide x := V.big (V.inc false h)

theorem transport (hx : V.wide x) (hy : V.wide y) (eq : V.rel x y)
    (p : Path V c n x) : Path V c n y := by
  induction p generalizing y with
  | done last => exact .done (V.higher hx hy eq last)
  | more early step _ ih =>
    have ey : Early V y := fun _ h => early _ (V.higher hy hx (V.flip eq) h)
    obtain ⟨w, move, matchStep⟩ := V.project eq step
    exact .more ey move (ih (V.next hx early step) (V.next hy ey move) matchStep)

def Bad (V : View α) (D : α → Prop) (s : Bool) : Prop :=
  ∃ x y, D x ∧ D y ∧ V.code x = .row s ∧ V.code y = .low ∧ V.rel x y

/-- At each missing target some path is required.
    An initial path on a current symbol is uniform in its parameter,
    or it goes through that parameter, giving a shorter path inside. -/
structure Access (V : View α) : Prop where
  one : ∀ c, ∃ n x, V.side c x ∧ Path V c n x
  uniform : ∀ {c n x s}, V.side c x → V.code x = .row s → Path V c n x →
    (∀ {z}, V.side c z → V.code z = .row s → Path V c n z) ∨
    ∃ m z, m < n ∧ V.side c z ∧ Path V c m z

theorem drop (mem : V.side c x) (tag : V.code x = .low)
    (p : Path V c n x) : ∃ m z, m < n ∧ V.side c z ∧ Path V c m z := by
  cases p with
  | done last => exact (V.miss mem last).elim
  | more _ step rest => exact ⟨_, _, Nat.lt_succ_self _, V.keep mem tag step, rest⟩

theorem atMostOne (a : Access V) (c : Bool) (both : ∀ s, Bad V (V.side c) s) : False := by
  have reduce : ∀ {n x}, V.side c x → Path V c n x →
      ∃ m z, m < n ∧ V.side c z ∧ Path V c m z := by
    intro n x mem path
    cases h : V.code x with
    | low => exact drop mem h path
    | later t =>
      cases path with
      | done last => exact (V.miss mem last).elim
      | more early _ _ => exact (early t h).elim
    | row s =>
      rcases a.uniform mem h path with all | shorter
      · obtain ⟨u,v,hu,hv,row,low,eq⟩ := both s
        exact drop hv low (transport (V.big hu) (V.big hv) eq (all hu row))
      exact shorter
  have none : ∀ n x, V.side c x → Path V c n x → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x mem path
      obtain ⟨m,z,lt,h,p⟩ := reduce mem path
      exact ih m lt z h p
  obtain ⟨n,x,h,p⟩ := a.one c
  exact none n x h p

theorem other (a : Access V) (bad : Bad V V.basic s) (c : Bool) :
    ¬Bad V (V.side c) (!s) := by
  intro bad'
  obtain ⟨x,y,hx,hy,row,low,eq⟩ := bad
  have here : Bad V (V.side c) s :=
    ⟨x,y,V.inc c hx,V.inc c hy,row,low,eq⟩
  apply atMostOne a c
  intro t
  cases s <;> cases t <;> first | exact here | exact bad'

/-- The guarded vertices on a chosen path have low literal roots.
    A match to the original row must give a return to its original class.
    At an intervention by the opposite row one of the two sets suffices. -/
structure Guard (V : View α) (s : Bool) (u x : α) : Prop where
  low : V.code x = .low
  back : ∀ {y}, V.basic y → V.rel x y → V.code y = .row s → V.rel x u
  intervene : ∀ {y}, V.basic y → V.rel x y → V.code y = .row (!s) → ∃ c, V.side c x

inductive Route (V : View α) (s : Bool) (u : α) : α → Prop where
  | endAt {x : α} {c : Bool} : V.code x = .later (V.target c) → Route V s u x
  | via {x z : α} : Guard V s u x → V.step x z → Route V s u z → Route V s u x

def Chosen (V : View α) : Prop :=
  ∀ {s u}, V.basic u → V.code u = .row s → ∃ x, V.step u x ∧ Route V s u x

theorem blocked (a : Access V) (chosen : Chosen V) (s : Bool) : ¬Bad V V.basic s := by
  intro bad
  have protectedOther := other a bad
  obtain ⟨u,t,hu,ht,row,low,eq⟩ := bad
  have exclude : ∀ {x}, Route V s u x → V.wide x →
      ∀ {y}, V.basic y → V.rel x y → False := by
    intro x route
    induction route with
    | @endAt x c label =>
      intro hx y hy e
      exact V.miss (V.inc c hy) (V.higher hx (broad hy) e label)
    | @via x z g step _ ih =>
      intro hx y hy e
      have next : V.wide z := V.next hx (by intro i; rw [g.low]; intro h; cases h) step
      have go : ∀ {v}, V.basic v → V.code v = .low → V.rel x v → False := by
        intro v hv lv matchX
        obtain ⟨w, move, matchZ⟩ := V.project matchX step
        exact ih next (V.stay hv lv move) matchZ
      cases tag : V.code y with
      | low => exact go hy tag e
      | later i =>
        have impossible := V.higher (broad hy) hx (V.flip e) tag
        rw [g.low] at impossible
        cases impossible
      | row b =>
        by_cases h : b = s
        · subst b
          exact go ht low (V.compose (g.back hy e tag) eq)
        have opposite : b = !s := by cases b <;> cases s <;> first | rfl | exact (h rfl).elim
        rw [opposite] at tag
        obtain ⟨c,hc⟩ := g.intervene hy e tag
        exact protectedOther c ⟨y,x,V.inc c hy,hc,tag,g.low,V.flip e⟩
  obtain ⟨x,move,r⟩ := chosen hu row
  obtain ⟨y,step,e⟩ := V.project eq move
  exact exclude r (V.next (broad hu) (by intro i; rw [row]; intro h; cases h) move)
    (V.stay ht low step) e

theorem separate (a : Access V) (chosen : Chosen V)
    (hx : V.basic x) (hy : V.basic y) (row : V.code x = .row s) (eq : V.rel x y) :
    V.code y = .row s := by
  cases tag : V.code y with
  | low => exact (blocked a chosen s ⟨x,y,hx,hy,row,tag,eq⟩).elim
  | row t => rw [V.distinct (broad hx) (broad hy) eq row tag]
  | later i =>
    have h := V.higher (broad hy) (broad hx) (V.flip eq) tag
    rw [row] at h
    cases h

#print axioms transport
#print axioms drop
#print axioms atMostOne
#print axioms other
#print axioms blocked
#print axioms separate

end SoleUniformSlices
