/-!
Rank calculation for §3 of 2026-12-14-sole-uniform-metric.md.
The pair a,b denotes K(a+1,b). The two lists of column successors,
the restriction on all other steps, and the four-child charge are
hypotheses on the extracted visits. All costs are natural numbers.
-/
namespace SoleUniformMetric

def larger (a b : Nat) := if b ≤ a then a else b

theorem leL (a b : Nat) : a ≤ larger a b := by
  unfold larger
  by_cases h : b ≤ a
  · rw [if_pos h]
    exact Nat.le_refl _
  · rw [if_neg h]
    exact Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem leR (a b : Nat) : b ≤ larger a b := by
  unfold larger
  by_cases h : b ≤ a
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    exact Nat.le_refl _

theorem upper {a b n : Nat} (l : a ≤ n) (r : b ≤ n) : larger a b ≤ n := by
  unfold larger
  by_cases h : b ≤ a
  · rw [if_pos h]
    exact l
  · rw [if_neg h]
    exact r

def rank (a b : Nat) := larger (a+1-b) (b+1-a)

theorem flip (a b : Nat) : rank a b = rank b a :=
  Nat.le_antisymm (upper (leR _ _) (leL _ _)) (upper (leR _ _) (leL _ _))

theorem edge (a : Nat) : rank a 0 = a+1 := by
  unfold rank larger
  rw [Nat.sub_zero]
  exact if_pos (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left 1 a))

theorem other (a : Nat) : rank 0 a = a+1 := (flip _ _).trans (edge a)

theorem predStep (n : Nat) : n ≤ n.pred + 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ _ => exact Nat.le_refl _

theorem lower (a b : Nat) : rank a b ≤ rank (a+1) b + 1 := by
  apply upper
  · exact Nat.le_trans (Nat.sub_le_sub_right (Nat.le_succ _) b)
      (Nat.le_trans (leL _ _) (Nat.le_succ _))
  · have h : b+1-(a+1) ≤ rank (a+1) b := leR _ _
    rw [Nat.sub_succ] at h
    exact Nat.le_trans (predStep _) (Nat.add_le_add_right h 1)

/-- Discarding the costs, the numerical possibilities at the next K. -/
inductive Next (m : Nat) : Nat → Nat → Nat → Nat → Prop
  | small {a b u v} : rank u v ≤ m → Next m a b u v
  | dec (a b) : Next m (a+1) (b+1) a (b+1)
  | swap (a b) : Next m (a+1) (b+1) b (a+1)
  | eFirst (q) : Next m 0 (q+1) q 0
  | eSecond (q) : Next m 0 q (q+1) 0
  | eThird (q) : Next m 0 q 0 (q+1)
  | fFirst (p) : Next m (p+1) 0 p 0
  | fSecond (p) : Next m p 0 (p+1) 0
  | fThird (p) : Next m p 0 0 (p+1)

variable {m a b u v k : Nat}

theorem bound (n : Next m a b u v) :
    rank u v ≤ m ∨ rank u v ≤ rank a b + 1 := by
  cases n with
  | small h => exact .inl h
  | dec a b => exact .inr (lower _ _)
  | swap a b =>
    apply Or.inr
    rw [flip (a+1)]
    exact lower _ _
  | eFirst q =>
    apply Or.inr
    rw [edge,other]
    exact Nat.le_add_right _ 2
  | eSecond q => apply Or.inr; rw [edge,other]; exact Nat.le_refl _
  | eThird q => apply Or.inr; rw [other,other]; exact Nat.le_refl _
  | fFirst p =>
    apply Or.inr
    rw [edge,edge]
    exact Nat.le_add_right _ 2
  | fSecond p => apply Or.inr; rw [edge,edge]; exact Nat.le_refl _
  | fThird p => apply Or.inr; rw [other,edge]; exact Nat.le_refl _

inductive Visits (m : Nat) : Nat → Nat → Nat → Prop
  | start {a b : Nat} (cost : Nat) : rank a b ≤ m → Visits m a b cost
  | step {a b u v k c : Nat} : Visits m a b k → Next m a b u v →
      (m < rank u v → rank a b < rank u v → 4 ≤ c) → Visits m u v (k+c)

theorem charge (p : Visits m a b k) : 4 * rank a b ≤ 4*m+k := by
  induction p with
  | start cost h => exact Nat.le_trans (Nat.mul_le_mul_left 4 h) (Nat.le_add_right _ _)
  | @step a b u v k c _ n cost prev =>
    rw [← Nat.add_assoc]
    by_cases small : rank u v ≤ m
    · exact Nat.le_trans (Nat.mul_le_mul_left 4 small)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    by_cases down : rank u v ≤ rank a b
    · exact Nat.le_trans (Nat.mul_le_mul_left 4 down) (Nat.le_trans prev (Nat.le_add_right _ _))
    have more := cost (Nat.lt_of_not_ge small) (Nat.lt_of_not_ge down)
    have h := Nat.mul_le_mul_left 4 ((bound n).resolve_left small)
    rw [Nat.mul_succ] at h
    exact Nat.le_trans h (Nat.add_le_add prev more)

theorem noShortcut {i : Nat} (large : 4*m+20 < i)
    (p : Visits m a b k) (target : (a = i ∧ b = 0) ∨ (a = 0 ∧ b = i)) :
    3*i+10 < k := by
  have r : rank a b = i+1 := by
    cases target with
    | inl t => rw [t.1,t.2,edge]
    | inr t => rw [t.1,t.2,other]
  have h := charge p
  rw [r,Nat.mul_succ,Nat.succ_mul 3 i] at h
  have l := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 10 ≤ 20) (4*m)) large
  have s : 4*m + (3*i+10) < 4*m + k := by
    rw [← Nat.add_assoc, Nat.add_comm (4*m) (3*i), Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l (3*i))
      (Nat.le_trans (Nat.le_add_right _ _) h)
  exact Nat.lt_of_add_lt_add_left s

#print axioms lower
#print axioms bound
#print axioms charge
#print axioms noShortcut

end SoleUniformMetric
