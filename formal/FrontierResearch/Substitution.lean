import FrontierResearch.Lambda

/-! Index arithmetic for unrestricted reduction, including open terms. -/
namespace FrontierResearch.Substitution
open Lambda
open Tm

theorem lift_lift (t : Tm) (h : i ≤ j) :
    lift i (lift j t) = lift (j+1) (lift i t) := by
  induction t generalizing i j with
  | var k =>
    by_cases a : k < i
    · simp [lift, a, show k < j by omega, show k < j+1 by omega]
    · by_cases b : k < j
      · simp [lift, a, b]
      · simp [lift, a, b, show ¬ k+1 < i by omega]
  | ap _ _ l r => simp only [lift, l h, r h]
  | lam _ ih => simp only [lift, ih (Nat.succ_le_succ h)]

theorem cancel (t u : Tm) (i : Nat) : subst i u (lift i t) = t := by
  induction t generalizing i u with
  | var k =>
    by_cases h : k < i
    · simp [lift, subst, h, Nat.ne_of_lt h]
    · simp [lift, subst, h, show k+1 ≠ i by omega, show ¬ k+1 < i by omega]
  | ap _ _ l r => simp only [lift, subst, l, r]
  | lam _ ih => simp only [lift, subst, ih]

theorem lift_injective {s t : Tm} (h : lift i s = lift i t) : s = t := by
  simpa only [cancel] using congrArg (subst i (var 0)) h

theorem rename (t : Tm) (i : Nat) :
    subst i (var i) (lift (i+1) t) = t := by
  induction t generalizing i with
  | var k =>
    rcases Nat.lt_trichotomy k i with h | h | h
    · simp [lift, subst, h, Nat.ne_of_lt h, show k < i+1 by omega]
    · subst k; simp [lift, subst]
    · simp [lift, subst, show ¬ k < i+1 by omega, show k+1 ≠ i by omega,
            show ¬ k+1 < i by omega]
  | ap _ _ l r => simp only [lift, subst, l, r]
  | lam _ ih => simp [lift, subst, ih]

theorem lift_subst_above (t u : Tm) (h : j ≤ i) :
    lift i (subst j u t) = subst j (lift i u) (lift (i+1) t) := by
  induction t generalizing i j u with
  | var k =>
    rcases Nat.lt_trichotomy k j with a | a | a
    · simp [lift, subst, Nat.ne_of_lt a, a, show k < i by omega, show k < i+1 by omega]
    · subst k; simp [lift, subst, show j < i+1 by omega]
    · by_cases b : k ≤ i
      · simp [lift, subst, show k ≠ j by omega, show ¬ k < j by omega,
              show k < i+1 by omega, show k-1 < i by omega]
      · simp [lift, subst, show k ≠ j by omega, show ¬ k < j by omega,
              show ¬ k < i+1 by omega, show ¬ k-1 < i by omega,
              show k+1 ≠ j by omega, show ¬ k+1 < j by omega, show k-1+1 = k by omega]
  | ap _ _ l r => simp only [lift, subst, l _ h, r _ h]
  | lam _ ih =>
    simp only [lift, subst, ih _ (Nat.succ_le_succ h), lift_lift u (Nat.zero_le i)]

theorem lift_subst_below (t u : Tm) (h : i ≤ j) :
    lift i (subst j u t) = subst (j+1) (lift i u) (lift i t) := by
  induction t generalizing i j u with
  | var k =>
    by_cases a : k < i
    · simp [lift, subst, a, show k ≠ j by omega, show k < j by omega,
            show k ≠ j+1 by omega, show k < j+1 by omega]
    · rcases Nat.lt_trichotomy k j with b | b | b
      · simp [lift, subst, a, b, Nat.ne_of_lt b]
      · subst k; simp [lift, subst, a]
      · simp [lift, subst, a, show k ≠ j by omega, show ¬ k < j by omega,
              show ¬ k-1 < i by omega, show k-1+1 = k by omega]
  | ap _ _ l r => simp only [lift, subst, l _ h, r _ h]
  | lam _ ih =>
    simp only [lift, subst, ih _ (Nat.succ_le_succ h), lift_lift u (Nat.zero_le i)]

theorem subst_subst (t v u : Tm) (h : j ≤ i) :
    subst i v (subst j u t) =
      subst j (subst i v u) (subst (i+1) (lift j v) t) := by
  induction t generalizing i j u v with
  | var k =>
    rcases Nat.lt_trichotomy k j with a | a | a
    · simp [subst, a, Nat.ne_of_lt a, show k < i+1 by omega,
            show k < i by omega, show k ≠ i by omega, show k ≠ i+1 by omega]
    · subst k; simp [subst, show j < i+1 by omega, show j ≠ i+1 by omega]
    · rcases Nat.lt_trichotomy k (i+1) with b | b | b
      · simp [subst, show k ≠ j by omega, show ¬ k < j by omega,
              show k ≠ i+1 by omega, b, show k-1 < i by omega, show k-1 ≠ i by omega]
      · subst k; simp [subst, show i+1 ≠ j by omega, show ¬ i+1 < j by omega, cancel]
      · simp [subst, show k ≠ j by omega, show ¬ k < j by omega,
              show k ≠ i+1 by omega, show ¬ k < i+1 by omega,
              show ¬ k-1 < i by omega, show k-1 ≠ i by omega,
              show k-1 ≠ j by omega, show ¬ k-1 < j by omega]
  | ap _ _ l r => simp only [subst, l _ _ h, r _ _ h]
  | lam _ ih =>
    simp only [subst, ih _ _ (Nat.succ_le_succ h),
      lift_lift v (Nat.zero_le j), lift_subst_below u v (Nat.zero_le i)]

end FrontierResearch.Substitution
