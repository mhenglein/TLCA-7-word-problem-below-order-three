import FrontierResearch.SoleClock
import FrontierResearch.WeakOpen

/-! A final variable counts the prefixes removed by P x y = x (y V₁ ... V_d).
The right subtrees may use either variable any number of times. -/
namespace FrontierResearch.SolePrefix
open Lambda Head WeakOpen SoleClock

def letter (b : Body) : W := .two (.fork .x b)

/-- Open words over this letter alone. -/
def Uses (b : Body) : W → Prop
  | .var _ => True
  | .one _ => False
  | .two c => c = .fork .x b
  | .ap s t => Uses b s ∧ Uses b t

variable {b a : Body} {s t u v : W} {d n : Nat}

theorem inBody (a : Body) (h : Uses b s) (g : Uses b t) :
    Uses b (body s t a) := by
  induction a with
  | x => exact h
  | y => exact g
  | fork _ _ p q => exact ⟨p,q⟩

theorem shift (h : Uses b s) : Uses b (s.up 0) := by
  induction s with
  | var | one | two => exact h
  | ap _ _ p q => exact ⟨p h.1, q h.2⟩

theorem allowed (m : Weak s t) (h : Uses b s) : Uses b t := by
  induction m with
  | one => exact h.1.elim
  | two => exact inBody _ h.1.2 h.2
  | left _ ih => exact ⟨ih h.1, h.2⟩
  | right _ ih => exact ⟨h.1, ih h.2⟩

theorem stepOfMove (m : Move s t) : Weak s t := by
  induction m with
  | one => exact .one _ _
  | two => exact .two _ _ _
  | left _ ih => exact .left ih

theorem mapStep (ρ : Nat → W) (m : Weak s t) : Weak (s.map ρ) (t.map ρ) := by
  induction m with
  | one a x => exact stepOfMove ((Move.one a x).map ρ)
  | two b x y => exact stepOfMove ((Move.two b x y).map ρ)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem unshift (h : Path (s.up 0) u) : Path s (u.sub 0 (.var 0)) := by
  have aux {v w : W} (p : Path v w) : Path (v.sub 0 (.var 0)) (w.sub 0 (.var 0)) := by
    induction p with
    | refl => exact .refl _
    | step m _ ih => exact .step (mapStep _ m) ih
  simpa only [sub_up] using aux h

/-- A variable with exactly n successive arguments. -/
inductive Spine : Nat → W → Prop where
  | zero : Spine 0 (.var 0)
  | more {i : Nat} {l r : W} : Spine i l → Spine (i+1) (.ap l r)

theorem Spine.unique (p : Spine n s) (q : Spine d s) : n = d := by
  induction p generalizing d with
  | zero => cases q; rfl
  | more _ ih => cases q with | more h => exact congrArg Nat.succ (ih h)

theorem Spine.preserve (p : Spine n s) (m : Weak s t) : Spine n t := by
  induction p generalizing t with
  | zero => cases m
  | more h ih =>
    cases m with
    | one => cases h
    | two => cases h with | more g => cases g
    | left m => exact .more (ih m)
    | right => exact .more h

theorem append (f : FromY a d) (p : Spine n t) (s : W) :
    Spine (n+d) (body s t a) := by
  induction f with
  | here => exact p
  | more _ ih => exact .more ih

def wrap (b : Body) : Nat → W → W
  | 0, c => c
  | k+1, c => wrap b k (.ap (letter b) c)

theorem prefixStep (b : Body) (k : Nat) (m : Weak s t) :
    Weak (wrap b k s) (wrap b k t) := by
  induction k generalizing s t with
  | zero => exact m
  | succ _ ih => exact ih (.right m)

/-- After k steps at the product root the right spine has k*d arguments. -/
def View (b : Body) (d : Nat) (s t : W) :=
  ∃ k c r, t = .ap c r ∧ Uses b c ∧ Spine (k*d) r ∧ Path s (wrap b k c)

theorem advance (f : FromY b d) (p : View b d s t) (m : Weak t u) : View b d s u := by
  obtain ⟨k,c,r,rfl,h,z,w⟩ := p
  cases m with
  | one => exact h.elim
  | two a x =>
    have e : a = .fork .x b := h.1
    subst a
    exact ⟨k+1,x,body x r b,rfl,h.2,by rw [Nat.succ_mul]; exact append f z _,w⟩
  | left m => exact ⟨k,_,_,rfl,allowed m h,z,w.trans (.step (prefixStep b k m) (.refl _))⟩
  | right m => exact ⟨k,_,_,rfl,h,z.preserve m,w⟩

theorem inspect (f : FromY b d) (h : Uses b s) (p : Path (probe s) t) :
    View b d (s.up 0) t := by
  have aux {u v : W} (q : Path u v) (a : View b d (s.up 0) u) :
      View b d (s.up 0) v := by
    induction q with
    | refl => exact a
    | step m _ ih => exact ih (advance f a m)
  exact aux p ⟨0,_,_,rfl,shift h,by rw [Nat.zero_mul]; exact .zero,.refl _⟩

def Join (s t : W) := ∃ u, Path s u ∧ Path t u

theorem unprobe (f : FromY b (d+1)) (hs : Uses b s) (ht : Uses b t)
    (j : Join (probe s) (probe t)) : Join s t := by
  obtain ⟨w,p,q⟩ := j
  obtain ⟨i,c,r,rfl,_,z,l⟩ := inspect f hs p
  obtain ⟨k,a,v,e,_,g,m⟩ := inspect f ht q
  cases e
  have eq : i = k := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (z.unique g)
  subst k
  exact ⟨_,unshift l, unshift m⟩

theorem joins (f : FromY b (d+1)) (e : J s t) (hs : Uses b s) (ht : Uses b t) :
    Join s t := by
  induction e with
  | var => exact ⟨_,.refl _,.refl _⟩
  | split _ _ ih ig =>
    obtain ⟨w,p,q⟩ := ih hs.1 ht.1
    obtain ⟨z,l,r⟩ := ig hs.2 ht.2
    exact ⟨.ap w z,(p.left _).trans (l.right _),(q.left _).trans (r.right _)⟩
  | first m _ ih =>
    obtain ⟨w,p,q⟩ := ih (allowed (stepOfMove m) hs) ht
    exact ⟨_,.step (stepOfMove m) p,q⟩
  | second m _ ih =>
    obtain ⟨w,p,q⟩ := ih hs (allowed (stepOfMove m) ht)
    exact ⟨_,p,.step (stepOfMove m) q⟩
  | test _ _ ih => exact unprobe f hs ht (ih ⟨shift hs,trivial⟩ ⟨shift ht,trivial⟩)

/-- Full untyped conversion is exactly weak joinability for the specified letter. -/
theorem criterion (f : FromY b (d+1)) (hs : Uses b s) (ht : Uses b t) :
    Convert s.term t.term ↔ Join s t := by
  constructor
  · exact fun h => joins f (Traces.complete h) hs ht
  · rintro ⟨w,p,q⟩
    exact (WeakOpen.path p).sound.trans (WeakOpen.path q).sound.symm

namespace Example

/-- The case P x y = x (y x), T = (P (P P)) P. -/
def arg : Body := .fork .y .x
def P := letter arg
def R := W.ap P P
def S := W.ap P R
def T := W.ap S P

theorem ok : Uses arg T := ⟨⟨rfl,rfl,rfl⟩,rfl⟩

theorem unfoldT : Path T (.ap P T) :=
  .step (.two _ _ _) (.step (.two _ _ _) (.refl _))

theorem yes : Convert T.term (W.ap P T).term :=
  (criterion (s := T) (t := .ap P T) (d := 0) (.more .here) ok ⟨rfl,ok⟩).mpr ⟨_,unfoldT,.refl _⟩

/-- All reducts of T have one of two cores, under any number of prefixes. -/
inductive Live : W → Prop where
  | start : Live T
  | middle : Live (.ap R S)
  | push {w : W} : Live w → Live (.ap P w)

theorem stuckP (m : Weak P t) : False := by cases m

theorem stuckR (m : Weak R t) : False := by
  cases m with
  | left x | right x => exact stuckP x

theorem stuckS (m : Weak S t) : False := by
  cases m with
  | left x => exact stuckP x
  | right x => exact stuckR x

theorem keep (h : Live s) (m : Weak s t) : Live t := by
  induction h generalizing t with
  | start =>
    cases m with
    | two => exact .middle
    | left x => exact (stuckS x).elim
    | right x => exact (stuckP x).elim
  | middle =>
    cases m with
    | two => exact .push .start
    | left x => exact (stuckR x).elim
    | right x => exact (stuckS x).elim
  | push _ ih =>
    cases m with
    | left x => exact (stuckP x).elim
    | right x => exact .push (ih x)

theorem stays (h : Live s) (p : Path s t) : Live t := by
  induction p with
  | refl => exact h
  | step m _ ih => exact ih (keep h m)

/-- In a reduct of T applied to anything, the operator remains live. -/
theorem operator {w : W} (p : Path w t) (e : w = .ap s u) (h : Live s) :
    ∃ f v, t = .ap f v ∧ Live f := by
  induction p generalizing s u with
  | refl => exact ⟨_,_,e,h⟩
  | step m _ ih =>
    subst_vars
    cases m with
    | one => cases h
    | left x => exact ih rfl (keep h x)
    | right => exact ih rfl h
    | two => cases h with | push g => exact ih rfl g

theorem noR : ¬ Live R := by
  intro h
  cases h with | push g => cases g

theorem noS : ¬ Live S := by
  intro h
  cases h with | push g => exact noR g

/-- The same divergent word also distinguishes T from T T. -/
theorem no : ¬ Convert T.term (W.ap T T).term := by
  intro e
  obtain ⟨w,p,q⟩ := (criterion (s := T) (t := .ap T T) (d := 0) (.more .here) ok ⟨ok,ok⟩).mp e
  obtain ⟨f,r,rfl,g⟩ := operator q rfl .start
  cases stays .start p with
  | start => exact noS g
  | middle => exact noR g
  | push => cases g

end Example
end FrontierResearch.SolePrefix
