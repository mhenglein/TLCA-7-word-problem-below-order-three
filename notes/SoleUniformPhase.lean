/-!
Numerical phase argument in §8 of 2026-12-14-sole-uniform-hidden.md.
Slots 0 and 1 read the first and second assignments. Later slots and
the integer gap lengths are unrestricted. Congruence and alignment
are external. The index arithmetic allows arbitrary integer assignments.
-/
namespace SoleUniformPhase

theorem maximumOn (X : Nat → Prop) (f : Nat → Int) (seed : X 0)
    (n : Nat) (hn : 0 < n) :
    ∃ k, k < n ∧ X k ∧ ∀ j, j < n → X j → f j ≤ f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases mz : m = 0
    · subst m
      refine ⟨0, by omega, seed, ?_⟩
      intro j hj _
      have eq : j = 0 := by omega
      rw [eq]
      exact Int.le_refl _
    obtain ⟨k,hk,hx,bound⟩ := ih (by omega)
    by_cases hi : X m ∧ f k ≤ f m
    · refine ⟨m, by omega, hi.1, ?_⟩
      intro j hj x
      by_cases eq : j = m
      · subst j
        exact Int.le_refl _
      exact Int.le_trans (bound j (by omega) x) hi.2
    refine ⟨k, by omega, hx, ?_⟩
    intro j hj x
    by_cases eq : j = m
    · subst j
      have h : ¬ f k ≤ f m := fun h => hi ⟨x,h⟩
      omega
    exact bound j (by omega) x

theorem noDrift (X : Nat → Prop) (f : Nat → Int) (seed : X 0)
    (n : Nat) (hn : 0 < n) (c : Int)
    (step : ∀ k, k < n → X k → ∃ p, p < n ∧ X p ∧ f k - f p = c) :
    c = 0 := by
  obtain ⟨k,hk,xk,maximal⟩ := maximumOn X f seed n hn
  obtain ⟨p,hp,xp,down⟩ := step k hk xk
  have h₁ := maximal p hp xp
  obtain ⟨l,hl,xl,minimal⟩ := maximumOn X (fun i => - f i) seed n hn
  obtain ⟨q,hq,xq,up⟩ := step l hl xl
  have h₂ := minimal q hq xq
  omega

/-- Rotation of the period can subtract one unit on wrapping.
    Equality on a nonempty invariant set of slots forces no rotation. -/
theorem rotation {n r : Nat} (hr : r < n) {d a b : Int} (hd : 0 < d)
    (X : Nat → Prop) (seed : X 0) (g : Nat → Int)
    (step : ∀ k, k < n → X k →
      ∃ p, p < n ∧ X p ∧ ∃ w : Int,
        (k : Int) + r = p + (n : Int)*w ∧
        d*b + g k = d*(a-w) + g p) :
    r = 0 := by
  have h := noDrift X (fun k => (n : Int)*g k + d*k) seed n (by omega)
    (d * ((n : Int)*(a-b) - r)) (by
      intro k hk x
      obtain ⟨p,hp,y,w,shift,eq⟩ := step k hk x
      refine ⟨p,hp,y,?_⟩
      grind)
  have u : (n : Int)*(a-b) = r := by
    have := Int.mul_eq_zero.mp h
    omega
  by_cases le : a-b ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) le
    omega
  have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega)
    (Int.natCast_nonneg n)
  rw [Int.mul_one] at hh
  omega

structure Pattern where
  n : Nat
  two : 2 ≤ n
  d : Int
  pos : 0 < d
  x : Nat → Bool
  gap : Nat → Int
  first : x 0 = true
  second : x 1 = false

def nextPair (swap : Bool) (a : Int × Int) : Int × Int :=
  if swap then (a.2-1, a.1) else (a.1-1, a.2)

def time (s : Pattern) (a : Int × Int) (k : Nat) : Int :=
  s.d*(if s.x k then a.1 else a.2) + s.gap k

/-- Equality of 2n successive distances, comparing phase zero at b to
    phase r at a. No agreement of the labels at those slots is presumed. -/
def agree (s : Pattern) (swap : Bool) (a b : Int × Int) (r : Nat) : Prop :=
  ∀ k, k < s.n →
    let p := if k+r < s.n then k+r else k+r-s.n
    let z := if k+r < s.n then a else nextPair swap a
    time s b k = time s z p ∧
    time s (nextPair swap b) k = time s (nextPair swap z) p

variable {s : Pattern} {a b : Int × Int} {r : Nat}

theorem fixed (hr : r < s.n) (e : agree s false a b r) : r = 0 := by
  refine rotation (a:=a.1) (b:=b.1) hr s.pos (fun k => s.x k = true)
    s.first s.gap ?_
  intro k hk hx
  specialize e k hk
  change s.x k = true at hx
  have d := s.pos
  by_cases c : k+r < s.n
  · simp [c, time, nextPair, hx, Int.mul_sub] at e
    cases h : s.x (k+r) <;> simp [h] at e
    · omega
    exact ⟨k+r, c, h, 0, by simp, by simpa using e.1⟩
  · simp [c, time, nextPair, hx, Int.mul_sub] at e
    cases h : s.x (k+r-s.n) <;> simp [h] at e
    · omega
    exact ⟨k+r-s.n, by omega, h, 1, by rw [Int.mul_one]; omega,
      by simpa [Int.mul_sub] using e.1⟩

def pairGap (s : Pattern) (k : Nat) :=
  s.gap k + s.gap k - (if s.x k then s.d else 0)

theorem combined (s : Pattern) (a : Int × Int) (k : Nat) :
    time s a k + time s (nextPair true a) k =
    s.d*(a.1+a.2) + pairGap s k := by
  cases x : s.x k <;> simp [time, nextPair, pairGap, x] <;> grind

theorem swapping (hr : r < s.n) (e : agree s true a b r) : r = 0 := by
  refine rotation (a:=a.1+a.2) (b:=b.1+b.2) hr s.pos
    (fun _ => True) True.intro (pairGap s) ?_
  intro k hk _
  specialize e k hk
  have both := (congrArg (fun u => u + time s (nextPair true b) k) e.1).trans
    (congrArg (fun v => _ + v) e.2)
  rw [combined, combined] at both
  by_cases c : k+r < s.n
  · exact ⟨k+r,c,True.intro,0,by simp,by simpa [c] using both⟩
  · refine ⟨k+r-s.n,by omega,True.intro,1,by rw [Int.mul_one]; omega,?_⟩
    simp only [c, if_false, nextPair, if_true] at both
    rw [show a.1+a.2-1 = a.2-1+a.1 by omega]
    exact both

theorem recover {swap : Bool} (hr : r < s.n) (e : agree s swap a b r) :
    r = 0 ∧ a = b := by
  have zero : r = 0 := by
    cases swap
    · exact fixed hr e
    · exact swapping hr e
  subst r
  have n := s.two
  have d := s.pos
  have f := (e 0 (by omega)).1
  have g := (e 1 (by omega)).1
  simp [show 0 < s.n by omega, show 1 < s.n by omega,
    time, s.first, s.second] at f g
  have cancel : ∀ x y : Int, s.d*x = s.d*y → y=x := by
    intro x y h
    have v : s.d*(x-y) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
    have q := Int.mul_eq_zero.mp v
    omega
  exact ⟨rfl, Prod.ext (cancel _ _ f) (cancel _ _ g)⟩

#print axioms maximumOn
#print axioms noDrift
#print axioms rotation
#print axioms fixed
#print axioms combined
#print axioms swapping
#print axioms recover

end SoleUniformPhase
