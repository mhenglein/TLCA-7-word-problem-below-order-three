/-! Count left projections relative to a parameter. The parameter may itself
have an infinite left path. No global depth function or normal form is assumed. -/
namespace FrontierResearch.RelativeLength

variable {α : Type}

/-- Equivalent roots have the same observation, even after going left. -/
structure View (α : Type) where
  left : α → α
  weight : α → Nat
  eqv : α → α → Prop
  same : ∀ {x y}, eqv x y → weight x = weight y
  project : ∀ {x y}, eqv x y → eqv (left x) (left y)

/-- Reach the stored parameter at exactly n, strictly above its weight
    at every earlier position. Intervening weights need not decrease. -/
inductive Span (V : View α) (r : α) : α → Nat → Prop where
  | here : Span V r r 0
  | more {x n} (above : V.weight r < V.weight x)
      (rest : Span V r (V.left x) n) : Span V r x (n+1)

variable {V : View α} {r x y u v : α} {i j k : Nat}

theorem floor (p : Span V r x i) : V.weight r ≤ V.weight x := by
  cases p with
  | here => exact Nat.le_refl _
  | more h _ => exact Nat.le_of_lt h

/-- A comparison through a shared representative suffices. -/
theorem length (p : Span V r x i) (q : Span V r y j)
    (e : V.eqv x u) (f : V.eqv y u) : i = j := by
  induction p generalizing y j u with
  | here =>
    cases q with
    | here => rfl
    | more h _ => exact (Nat.ne_of_lt h ((V.same e).trans (V.same f).symm)).elim
  | more h _ ih =>
    cases q with
    | here => exact (Nat.ne_of_lt h ((V.same f).trans (V.same e).symm)).elim
    | more _ t => exact congrArg Nat.succ (ih t (V.project e) (V.project f))

/-- The two children x,y have lengths i,j to r. Compare them to u,v.
    If v reaches u in k projections above u, then j is exactly k+i.
    In particular u need not be literally x. -/
theorem offset (p : Span V r x i) (q : Span V r y j) (s : Span V u v k)
    (e : V.eqv x u) (f : V.eqv y v) : j = k + i := by
  induction s generalizing y j with
  | here => exact (length q p f e).trans (Nat.zero_add _).symm
  | more h _ ih =>
    cases q with
    | here =>
      have hi := Nat.lt_of_le_of_lt (floor p) ((V.same e).symm ▸ h : V.weight x < _)
      exact (Nat.ne_of_lt hi (V.same f)).elim
    | more _ t =>
      rw [Nat.succ_add, ih t (V.project f)]

/-- k complete blocks of length d, followed by d-1 more choices. -/
def run (d k : Nat) := d * k + (d - 1)

theorem different {d a b : Nat} (hd : 0 < d)
    (p : Span V x y (run d a)) (q : Span V u v (run d b))
    (e : V.eqv x u) (f : V.eqv y v) : a = b := by
  have h := offset (r := x) .here p q e f
  have strict : ∀ {a b}, a < b → run d a < run d b :=
    fun lt => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt hd) _
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact (Nat.ne_of_lt (strict lt) h).elim
  · exact eq
  · exact (Nat.ne_of_lt (strict gt) h.symm).elim

theorem tooShort {d limit : Nat} (p : Span V r x i) (q : Span V r y j)
    (s : Span V u v (run d k)) (small : j ≤ limit + i)
    (big : limit < run d k) (e : V.eqv x u) : ¬ V.eqv y v := by
  intro f
  exact (Nat.not_le_of_lt (Nat.add_lt_add_right big i)) (offset p q s e f ▸ small)

namespace Example

/-- The second coordinate is irrelevant. Zero is a fixed point. -/
def counter : View (Nat × Bool) where
  left x := (x.1 - 1, x.2)
  weight := Prod.fst
  eqv x y := x.1 = y.1
  same h := h
  project h := congrArg (fun a : Nat => a - 1) h

theorem fromAbove (a n : Nat) (bit : Bool) :
    Span counter (a,bit) (a+n,bit) n := by
  induction n with
  | zero => exact .here
  | succ n ih =>
    refine .more ?_ ih
    exact Nat.lt_of_le_of_lt (Nat.le_add_right a n) (Nat.lt_succ_self _)

/-- Both possible observations are inhabited. The comparison with a different
    parameter forces the exact length, including the extra two steps. -/
theorem changeParameter (n j : Nat) :
    Span counter (0,false) (2+n,false) j ↔ j = n+2 := by
  constructor
  · intro h
    exact offset (fromAbove 0 2 false) h (fromAbove 2 n true) rfl rfl
  · rintro rfl
    simpa only [Nat.zero_add, Nat.add_comm n 2] using fromAbove 0 (n+2) false

theorem indices (a b : Nat) :
    counter.eqv (2 + run 3 a,false) (2 + run 3 b,true) ↔ a = b := by
  constructor
  · exact different (d := 3) (by decide)
      (fromAbove 2 (run 3 a) false) (fromAbove 2 (run 3 b) true) rfl
  · rintro rfl
    rfl

theorem shortBranch : ¬ counter.eqv (3,false) (7,true) :=
  tooShort (d := 3) (k := 1) (limit := 1)
    (fromAbove 0 2 false) (fromAbove 0 3 false) (fromAbove 2 5 true)
    (by decide) (by decide) rfl

/-- Without strictness there would be both a zero and a one-step return. -/
theorem cycle : counter.left (0,false) = (0,false) ∧
    Span counter (0,false) (0,false) 0 ∧ ¬ Span counter (0,false) (0,false) 1 := by
  refine ⟨rfl, .here, ?_⟩
  intro h
  exact Nat.noConfusion (length h .here (u := (0,true)) rfl rfl)

end Example
end FrontierResearch.RelativeLength
