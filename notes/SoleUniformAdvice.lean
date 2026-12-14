/-!
Two obligations from ground-prune §2 and advice §§1,3.
The first records the last positive-delay test after alignment.
A read is a right observation on a left walk. The second uses
stage counts of distinct successes and the procedures built
from their first proofs. No object-language decision is assumed
at a stage that has missed a positive answer.
-/
namespace SoleUniformAdvice

/-- j−1 whole blocks on the longer side. In block N−2 its
    last entry is N−2. -/
structure Longer (read : Nat → Option Nat) (d N j : Nat) : Prop where
  edge : read (d*(N-1)-1) = some (N-2)
  clear : ∀ k, d ≤ k → k < d*(j-1) → read k ≠ some 0

/-- p=1 reaches t and then the opposing F. At p≥2 the last
    observation is already a nonstack. -/
def Final (read : Nat → Option Nat) (d N p q : Nat) : Prop :=
  (p = 1 ∧ read (d*(N-1) + (d-1-q) + (d-1)) = some 0) ∨
  (2 ≤ p ∧ read (d*(N-1)-1) = none)

theorem conflict {read d N j p q} (hd : 3 ≤ d) (hn : 3 ≤ N)
    (hj : N + 11 ≤ j) (long : Longer read d N j) (last : Final read d N p q) :
    False := by
  rcases last with ⟨_,z⟩ | ⟨_,star⟩
  · have lo := Nat.mul_le_mul_left d
      (Nat.sub_le_sub_right (Nat.le_trans (show 2 ≤ 3 from by decide) hn) 1)
    have slack : (N-1)+2 ≤ j-1 :=
      Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le N 1) 2)
          (Nat.add_lt_add_left (show 2 < 11 from by decide) N)) hj)
    have hi := Nat.mul_le_mul_left d slack
    change d*1 ≤ d*(N-1) at lo
    rw [Nat.mul_one] at lo
    rw [Nat.mul_add, Nat.mul_two] at hi
    have h1 := Nat.sub_lt (Nat.lt_of_lt_of_le (show 0 < 3 from by decide) hd)
      (show 0 < 1 from by decide)
    have h2 := Nat.lt_of_le_of_lt (Nat.sub_le (d-1) q) h1
    apply long.clear _ _ _ z
    · exact Nat.le_trans lo (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · rw [Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add h2 h1) _) hi
  · have eq := long.edge
    rw [star] at eq
    cases eq

/-- For stage s, count s is the number of distinct positive
    questions seen, and test s is the total procedure then used.
    The algorithm only changes on a new success. -/
structure Search (Input : Type) (D : Nat) where
  count : Nat → Nat
  test : Nat → Input → Bool
  truth : Input → Prop
  bounded : ∀ s, count s ≤ D
  mono : ∀ {s t}, s ≤ t → count s ≤ count t
  fixed : ∀ {s t}, s ≤ t → count s = count t → test s = test t
  sound : ∀ {s x}, test s x = true → truth x
  complete : ∀ {s}, (∀ t, count t ≤ count s) →
    ∀ {x}, truth x → test s x = true

variable {Input : Type} {D : Nat} (A : Search Input D)

/-- At most D changes on *any* increasing sequence of
    observation stages, even with different distinguishing inputs. -/
theorem changes (st : Nat → Nat) (n : Nat)
    (advance : ∀ i, i < n → st i ≤ st (i+1))
    (change : ∀ i, i < n → A.test (st i) ≠ A.test (st (i+1))) : n ≤ D := by
  suffices h : n ≤ A.count (st n) from Nat.le_trans h (A.bounded _)
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := advance n (Nat.lt_succ_self n)
    have lt : A.count (st n) < A.count (st (n+1)) :=
      Nat.lt_of_le_of_ne (A.mono h)
        (fun e => change n (Nat.lt_succ_self n) (A.fixed h e))
    exact Nat.lt_of_le_of_lt (ih
      (fun i l => advance i (Nat.lt_succ_of_lt l))
      (fun i l => change i (Nat.lt_succ_of_lt l))) lt

/-- Any stage reaching the exact count supplies a correct
    answer for every input and the same procedure thereafter. -/
theorem stabilize {s : Nat} (h : ∀ t, A.count t ≤ A.count s) :
    (∀ t, s ≤ t → A.test s = A.test t) ∧
    ∀ t, A.count t = A.count s → ∀ x, (A.test t x = true ↔ A.truth x) := by
  constructor
  · intro t l
    exact A.fixed l (Nat.le_antisymm (A.mono l) (h t))
  intro t e x
  exact ⟨A.sound, A.complete (fun u => e.symm ▸ h u)⟩

/-- An explicit excluded-middle hypothesis for existence only.
    No implementation of this hypothesis is provided. -/
theorem maximum (casesHit : ∀ k, (∃ s, A.count s = k) ∨ ¬ (∃ s, A.count s = k)) :
    ∃ k, k ≤ D ∧ (∃ s, A.count s = k) ∧ (∀ t, A.count t ≤ k) := by
  suffices aux : ∀ b, (∀ t, A.count t ≤ b) →
      ∃ k, k ≤ b ∧ (∃ s, A.count s = k) ∧ (∀ t, A.count t ≤ k)
    from aux D A.bounded
  intro b
  induction b with
  | zero =>
    intro h
    exact ⟨0, Nat.le_refl _, ⟨0, Nat.eq_zero_of_le_zero (h 0)⟩, h⟩
  | succ b ih =>
    intro h
    cases casesHit (b+1) with
    | inl hit => exact ⟨b+1, Nat.le_refl _, hit, h⟩
    | inr miss =>
      obtain ⟨k,l,q,r⟩ := ih (fun t =>
        Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h t) (fun e => miss ⟨t,e⟩)))
      exact ⟨k,Nat.le_succ_of_le l,q,r⟩

#print axioms conflict
#print axioms changes
#print axioms stabilize
#print axioms maximum

end SoleUniformAdvice
