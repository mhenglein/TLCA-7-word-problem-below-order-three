import FrontierResearch.Wrapped

/-! A fresh test of one bare recursive operator can be answered with a
state from the other orbit. Generalizing over word substitutions makes
this choice without increasing the comparison proof under induction. -/
namespace FrontierResearch.Reflection
open Lambda Head Traces Wrapped
open Multiplicity (plain still)

variable {b : Body} {s t u v a c : W}

theorem pure_eq (p : J s t) (l : plain s) (r : plain t) : s = t := by
  induction p with
  | var => rfl
  | split _ _ f g => rw [f l.1 r.1,g l.2 r.2]
  | first m => exact (still m l).elim
  | second m => exact (still m r).elim
  | test h =>
    cases h with
    | inl h => cases h <;> simp [plain] at l
    | inr h => cases h <;> simp [plain] at r

theorem pure_body (b : Body) : plain (body (.var 0) (.var 1) b) := by
  induction b with
  | x | y => trivial
  | fork _ _ l r => exact ⟨l,r⟩

theorem openX (b : Body) :
    J (.ap (.ap (X b) (.var 0)) (.var 1)) (body (.var 0) (.var 1) (letter b)) :=
  .first (.two _ _ _) (same _)

theorem notPureX (h : J (X b) t) (r : plain t) : False := by
  have p := chain (Traces.flip (openX b)) (.split (.split h (.var 0)) (.var 1))
  have e := pure_eq p (pure_body _) ⟨⟨r,trivial⟩,trivial⟩
  have f : W.var 0 = W.ap t (.var 0) := (W.ap.inj e).1
  cases f

inductive Live (b : Body) : W → Prop where
  | bare : Live b (R b)
  | mark {s : W} : Mark b (fun _ => True) s → Live b s

theorem forget {S : W → Prop} (h : Mark b S s) : Live b s := by
  apply Live.mark
  induction h with
  | root => exact .root trivial
  | x _ ih => exact .x ih
  | arg _ ih => exact .arg ih

theorem Live.arg (h : Live b s) (u : W) : Live b (.ap s u) := by
  cases h with
  | bare => exact .mark (.root trivial)
  | mark p => exact .mark (.arg p)

theorem Live.up (h : Live b s) : Live b (s.up 0) := by
  cases h with
  | bare => exact .bare
  | mark p =>
    apply Live.mark
    induction p with
    | root => exact .root trivial
    | x _ ih => exact .x ih
    | arg _ ih => exact .arg ih

theorem notPure (p : J s t) (h : Live b s) (r : plain t) : False := by
  induction p with
  | var => cases h with | mark q => cases q
  | split l _ f g =>
    cases h with
    | bare => exact notPureX l r.1
    | mark h =>
      cases h with
      | root => exact f .bare r.1
      | x p => exact g (.mark p) r.2
      | arg p => exact f (.mark p) r.1
  | first m _ ih =>
    cases h with
    | bare => exact (Ready.partialTwo _ _).stuck m
    | mark q => exact ih (.mark (mark_any_move q m)) r
  | second m => exact still m r
  | @test s t _ _ ih =>
    exact ih (h.up.arg _) ⟨(Multiplicity.shift t 0 0).2.2 r,trivial⟩

theorem notX (p : J s (X b)) (h : Live b s) : False :=
  notPure (chain (.split (.split p (.var 0)) (.var 1)) (openX b))
    ((h.arg _).arg _) (pure_body _)

def extend (ρ : Nat → W) (x : W) : Nat → W
  | 0 => x
  | i+1 => ρ i

theorem assign (s : W) (ρ : Nat → W) (x : W) :
    (probe s).map (extend ρ x) = W.ap (s.map ρ) x := by
  suffices h : (s.up 0).map (extend ρ x) = s.map ρ by
    simp only [probe,W.map,extend,h]
  induction s with
  | var i => simp [W.up,W.map,extend]
  | one | two => rfl
  | ap _ _ l r => simp only [up_ap,W.map,l,r]

theorem mapped (p : J s t) (ρ : Nat → W) : J (s.map ρ) (t.map ρ) := by
  induction p generalizing ρ with
  | var => exact same _
  | split _ _ l r => exact .split (l ρ) (r ρ)
  | first m _ ih => exact .first (m.map _) (ih ρ)
  | second m _ ih => exact .second (m.map _) (ih ρ)
  | @test s t ready _ ih =>
    have e (z : W) : z.map (fun i => (ρ i).up 0) = (z.map ρ).up 0 := by
      induction z with
      | var | one | two => rfl
      | ap _ _ l r => simp only [W.map,up_ap,l,r]
    have q := ih (extend (fun i => (ρ i).up 0) (.var 0))
    rw [assign,assign,e,e] at q
    exact .test (ready.imp (fun r => r.map _) (fun r => r.map _)) q

abbrev Paint (b : Body) (a : W) := Mark b (orbit b a)

inductive Facing (b : Body) (a c : W) : W → W → Prop where
  | both {s t : W} : Paint b a s → Paint b c t → Facing b a c s t
  | left {s : W} : Paint b a s → Facing b a c s (R b)
  | right {t : W} : Paint b c t → Facing b a c (R b) t

def Meet (b : Body) (a c : W) := ∃ i j, J (iter b i a) (iter b j c)

theorem meet_of_states (l : orbit b a s) (r : orbit b c t) (h : J s t) : Meet b a c := by
  obtain ⟨i,rfl⟩ := l
  obtain ⟨j,rfl⟩ := r
  exact ⟨i,j,h⟩

theorem Facing.sameWord (z : Facing b a c s s) : Meet b a c := by
  cases z with
  | both l r =>
    obtain ⟨_,p,q⟩ := mark_intersection l r
    exact meet_of_states p q (same _)
  | left h | right h => exact (no_mark_R h).elim

theorem Facing.stepLeft (z : Facing b a c s t) (m : Move s u) : Facing b a c u t := by
  cases z with
  | both l r => exact .both (orbit_mark_move l m) r
  | left l => exact .left (orbit_mark_move l m)
  | right _ => exact ((Ready.partialTwo _ _).stuck m).elim

theorem Facing.stepRight (z : Facing b a c s t) (m : Move t v) : Facing b a c s v := by
  cases z with
  | both l r => exact .both l (orbit_mark_move r m)
  | left _ => exact ((Ready.partialTwo _ _).stuck m).elim
  | right r => exact .right (orbit_mark_move r m)

theorem Facing.test (z : Facing b a c s t) : ∃ x, Facing b a c (.ap s x) (.ap t x) := by
  cases z with
  | both l r => exact ⟨a,.both (.arg l) (.arg r)⟩
  | left l => exact ⟨c,.both (.arg l) (.root (orbit_zero b c))⟩
  | right r => exact ⟨a,.both (.root (orbit_zero b a)) (.arg r)⟩

theorem splitBare (h : Paint b a (.ap s u)) (p : J s (X b)) (q : J u (X b)) : False := by
  cases h with
  | root _ => exact notX p .bare
  | x r => exact notX q (forget r)
  | arg r => exact notX p (forget r)

theorem Facing.split (z : Facing b a c (.ap s u) (.ap t v)) (p : J s t) (q : J u v)
    (l : Facing b a c s t → Meet b a c) (r : Facing b a c u v → Meet b a c) :
    Meet b a c := by
  cases z with
  | left h => exact (splitBare h p q).elim
  | right h => exact (splitBare h (Traces.flip p) (Traces.flip q)).elim
  | both x y =>
    cases x with
    | root x =>
      cases y with
      | root y => exact meet_of_states x y q
      | x _ => exact (notX p .bare).elim
      | arg y => exact l (.right y)
    | x x =>
      cases y with
      | root _ => exact (notX (Traces.flip p) .bare).elim
      | x y => exact r (.both x y)
      | arg y => exact (notX (Traces.flip p) (forget y)).elim
    | arg x =>
      cases y with
      | root _ => exact l (.left x)
      | x _ => exact (notX p (forget x)).elim
      | arg y => exact l (.both x y)

theorem recover (p : J s t) (ρ : Nat → W) (z : Facing b a c (s.map ρ) (t.map ρ)) :
    Meet b a c := by
  induction p generalizing ρ with
  | var => exact z.sameWord
  | split p q l r => exact z.split (mapped p ρ) (mapped q ρ) (l ρ) (r ρ)
  | first m _ ih => exact ih ρ (z.stepLeft (m.map ρ))
  | second m _ ih => exact ih ρ (z.stepRight (m.map ρ))
  | test _ _ ih =>
    obtain ⟨x,e⟩ := z.test
    apply ih (extend ρ x)
    rwa [assign,assign]

theorem reflection (p : J (call b a) (call b c)) :
    ∃ i j, J (iter b i a) (iter b j c) := by
  have ident (s : W) : s.map W.var = s := by
    induction s with
    | var | one | two => rfl
    | ap _ _ l r => simp only [W.map,l,r]
  apply recover p W.var
  rw [ident,ident]
  exact .both (.root (orbit_zero _ _)) (.root (orbit_zero _ _))

end FrontierResearch.Reflection
