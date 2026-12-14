/-!
Duo part 2. Represent measured labels by pairs, using a diagonal for
a single stack or a Q index. One transition is a single L or an
arbitrarily long consecutive F walk. This checks the guard and its
use at a finite reading of a distant orbit. The generation alternatives
and opacity after many orbit steps are supplied by the ordinary proof.
-/
namespace SoleUniformDuo

structure Label where
  lo : Nat
  hi : Nat

/-- The maximum may be close to J only if the lower index
    still admits r steps of decrease. -/
def Guard (J H r : Nat) (p : Label) : Prop :=
  p.hi ≤ J ∧ (p.hi + r*H ≤ J ∨ r+2 ≤ p.lo)

/-- A low result, a possible increase at a small lower index, a
    diagonal, or a pair with at most one decrease in its minimum. -/
inductive Step (H : Nat) (p q : Label) : Prop where
  | low (h : q.hi ≤ H)
  | small (l : p.lo ≤ 1) (h : q.hi ≤ p.hi + H)
  | diagonal (e : q.lo = q.hi) (h : q.hi ≤ p.hi)
  | pair (l : p.lo ≤ q.lo + 1) (h : q.hi ≤ p.hi)

variable {J H r n : Nat} {p q : Label}

theorem seed (space : r*H+(r+2) ≤ J) (e : p.lo = p.hi)
    (hi : p.hi ≤ J) : Guard J H r p := by
  refine ⟨hi, ?_⟩
  cases Nat.le_total (r+2) p.lo with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl (by omega)

theorem next (space : (r+1)*H+(r+1+2) ≤ J)
    (g : Guard J H (r+1) p) (t : Step H p q) : Guard J H r q := by
  rcases g with ⟨hi, old⟩
  rw [Nat.succ_mul] at space old
  cases t with
  | low =>
    clear old
    exact ⟨by omega, Or.inl (by omega)⟩
  | diagonal eq h =>
    clear old
    exact seed (by omega) eq (Nat.le_trans h hi)
  | small =>
    cases old with
    | inl h => exact ⟨by omega, Or.inl (by omega)⟩
    | inr h => exact False.elim (by omega)
  | pair _ top =>
    refine ⟨Nat.le_trans top hi, ?_⟩
    cases old with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega)

inductive Walk (H : Nat) : Label → Nat → Label → Prop where
  | nil (p : Label) : Walk H p 0 p
  | extend {p q t n : _} : Step H p q → Walk H q n t → Walk H p (n+1) t

theorem bound (space : r*H+(r+2) ≤ J)
    (g : Guard J H r p) (w : Walk H p n q) (le : n ≤ r) :
    q.hi ≤ J := by
  induction w generalizing r with
  | nil => exact g.1
  | extend step _ ih =>
    cases r with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ r =>
      apply ih _ (next space g step) (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_mul] at space
      omega

/-- Consecutive F choices cost one segment. Between left steps
    there is at most one such segment. -/
inductive Segments : Nat → Nat → Prop where
  | tail (f : Nat) (h : f ≤ 1) : Segments 0 f
  | before {m n : _} (f : Nat) (h : f ≤ 1) :
      Segments m n → Segments (m+1) (f+1+n)

theorem count {m : Nat} (s : Segments m n) : n ≤ 2*m+1 := by
  induction s <;> omega

def Read (J H r m j : Nat) :=
  ∃ (p q : Label) (n : Nat), Guard J H r p ∧ Walk H p n q ∧
    Segments m n ∧ q.hi = j

theorem orbitBound {m j : Nat} (space : r*H+(r+2) ≤ J)
    (le : 2*m+1 ≤ r) (read : Read J H r m j) : j ≤ J := by
  obtain ⟨_, _, _, g, w, s, eq⟩ := read
  exact eq ▸ bound space g w (Nat.le_trans (count s) le)

theorem separate {X : Type} {x y : X} {m j : Nat}
    (space : r*H+(r+2) ≤ J) (le : 2*m+1 ≤ r) (large : J < j)
    (observe : x = y → Read J H r m j) : x ≠ y :=
  fun e => Nat.not_le_of_gt large (orbitBound space le (observe e))

#print axioms seed
#print axioms next
#print axioms bound
#print axioms count
#print axioms orbitBound
#print axioms separate

end SoleUniformDuo
