/-!
Prefix observations in §5 of 2026-12-14-sole-uniform-second-comb.md.
Take α to be rigid equivalence classes. At a stopped constant extend
the left step by the identity and use observation zero. The concrete
bounds on constant orbits and the two paths are external.
-/
namespace SoleUniformPrefixes

variable {α : Type} (L : α → α) (count : α → Nat)

def walk : Nat → α → α
  | 0, x => x
  | n+1, x => L (walk n x)

theorem concat (i j : Nat) (x : α) :
    walk L (i+j) x = walk L j (walk L i x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, walk, ih, walk]

def EventuallyBounded (P : Nat) :=
  ∀ x, ∃ n, ∀ j, n ≤ j → count (walk L j x) ≤ P

def Bounded (P : Nat) (x : α) :=
  ∀ j, count (walk L j x) ≤ P

theorem repeatWalk (x : α) (p : Nat) (hx : walk L p x = x) (n : Nat) :
    walk L (p*n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, concat, ih, hx]

theorem periodic {P : Nat} (h : EventuallyBounded L count P) (x : α)
    (p : Nat) (hp : 0 < p) (hx : walk L p x = x) :
    Bounded L count P x := by
  intro j
  obtain ⟨n, after⟩ := h x
  have large : n ≤ p*n := Nat.le_mul_of_pos_left n hp
  have := after (p*n+j) (by omega)
  rwa [concat, repeatWalk L x p hx] at this

theorem repeatedTail {P : Nat} (h : EventuallyBounded L count P)
    (right : α) {t u : Nat} (lt : t < u)
    (eq : walk L t right = walk L u right) (k : Nat) (hk : t ≤ k) :
    count (walk L k right) ≤ P := by
  have cycle : walk L (u-t) (walk L t right) = walk L t right := by
    rw [← concat, Nat.add_sub_of_le (by omega : t ≤ u)]
    exact eq.symm
  have := periodic L count h _ _ (by omega : 0 < u-t) cycle (k-t)
  rwa [← concat, Nat.add_sub_of_le hk] at this

/-- Ground-right branch. Within t steps we have reached a class
    whose observations are bounded immediately, including offset 0. -/
theorem ground {B P : Nat} (right : α) {t k : Nat} (short : t ≤ B)
    (later : 2*B < k) (high : P < count (walk L k right))
    (base : Bounded L count P (walk L t right)) : False := by
  have := base (k-t)
  rw [← concat, Nat.add_sub_of_le (by omega : t ≤ k)] at this
  omega

/-- Common-parameter branch. In a putative match the right child
    reaches the left child after len steps. Their respective paths
    of lengths t and s end at the same parameter. -/
theorem exclude {B P : Nat} (h : EventuallyBounded L count P)
    (left right r : α) {s t len k : Nat} (lenBig : 2*B < len)
    (connect : walk L len right = left)
    (toLeft : walk L s left = r) (toRight : walk L t right = r)
    (gap : t ≤ s+B) (later : 2*B < k)
    (high : P < count (walk L k right))
    (near : B < s → ∃ j, j < s ∧ s ≤ j+B ∧ P < count (walk L j left)) :
    False := by
  have back : walk L t right = walk L (len+s) right := by
    rw [concat, connect, toLeft, toRight]
  have low := repeatedTail L count h right (by omega : t < len+s) back
  by_cases small : s ≤ B
  · have := low k (by omega)
    omega
  · obtain ⟨j,_,hj,highLeft⟩ := near (by omega)
    have := low (len+j) (by omega)
    rw [concat, connect] at this
    omega

#print axioms concat
#print axioms repeatWalk
#print axioms periodic
#print axioms repeatedTail
#print axioms ground
#print axioms exclude

end SoleUniformPrefixes
