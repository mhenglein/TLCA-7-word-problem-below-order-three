import FrontierResearch.SoleTower

/-! Bound the rank of a last argument that exceeds its parent's rank.
This is stable under non-bare updates. A bare update only needs to fit
when the other side supplies a matching argument of this kind. -/
namespace FrontierResearch.SoleEdge
open Lambda Head SoleRank SoleClock SoleBound SoleMixedBound SoleGraph SoleTower Shape

inductive Fits (M : Nat) : Shape → Prop
  | small {s} : ht s ≤ M → Fits M s
  | wrap {a} : Fits M a → r (pref a) ≤ M → ht (pref a) ≤ M + r (pref a) →
      Fits M (pref a)
  | node {l v} : Fits M l → Fits M v → 0 < r l →
      (r (.fork l v) < r v → r v ≤ M) →
      ht (.fork l v) ≤ (M+M) * (r (.fork l v) + 1) → Fits M (.fork l v)

variable {M m i : Nat} {s t l a c u : Shape}

theorem Fits.good (p : Fits M s) : Good (M+M) s := by
  induction p with
  | small h => exact .small (by omega)
  | wrap _ g h => exact .small (by omega)
  | node _ _ g _ h l r => exact .node l r g h

theorem Fits.parts (p : Fits M (.fork s t)) : Fits M s ∧ Fits M t := by
  cases p with
  | small h => rw [ht] at h; exact ⟨.small (by omega),.small (by omega)⟩
  | wrap q => exact ⟨.small (Nat.zero_le _),q⟩
  | node p q => exact ⟨p,q⟩

theorem Fits.edge (p : Fits M (.fork l u)) (h : r (.fork l u) < r u) : r u ≤ M := by
  cases p with
  | small g => rw [ht] at g; have := lower_height u; omega
  | wrap => rw [r,r,if_pos rfl] at h; omega
  | node _ _ _ f => exact f h

theorem Fits.partial (p : Fits M (pref a)) :
    r (pref a) ≤ M ∧ ht (pref a) ≤ M + r (pref a) := by
  cases p with
  | small h => have := lower_height (pref a); constructor <;> omega
  | wrap _ g h => exact ⟨g,h⟩
  | node _ _ g => cases g

theorem Fits.dup (p : Fits M s) (g : 1 ≤ M) : Fits M (sq s) := by
  cases s with
  | x => exact .small g
  | fork l t =>
    exact .node p p (pos _ _) (by rw [r,ite_self]; omega)
      (height_bound (double p.good (by omega)))

theorem nest_size (m) : size (nest m) = m := by
  induction m with
  | zero => rfl
  | succ _ ih => simp [nest,size,ih]

theorem full_size (m) : size (updateAt m) = m + 2 := by
  simp [updateAt,size,nest_size]

theorem Fits.prefixes (p : Fits M (pref a)) (h : r a + i + 1 ≤ M) :
    Fits M (pref (chainAt i a .x)) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    have l := ih (by omega)
    rw [step]
    refine .wrap l ?_ ?_
    · simp only [r,if_true,chain_rank]; omega
    · have d := l.partial.2
      simp only [pref,r,if_true] at d
      rw [ht,ht]
      simp only [r,if_true]
      omega

theorem Fits.tip_of_rank (p : Fits M (pref a)) (g : 1 ≤ M)
    (h : r (growAt m a .x) ≤ M) : Fits M (growAt m a .x) := by
  rw [bare,tip_rank,chain_rank] at h
  have q := p.prefixes (i := m) (by omega)
  rw [bare]
  refine .node q (.small (Nat.zero_le _)) (pos _ _) (fun _ => Nat.zero_le _) ?_
  have b := q.partial
  have d : ht (tip (chainAt m a .x)) ≤ M+M+1 := by
    change max (ht (pref _)) 0 + 1 ≤ _
    omega
  have z := tip_rank (chainAt m a .x)
  change ht (tip _) ≤ (M+M) * (r (tip _) + 1)
  have l := Nat.mul_le_mul_left (M+M) (show 2 ≤ r (tip (chainAt m a .x)) + 1 by omega)
  rw [Nat.mul_two] at l
  omega

theorem Fits.nested (p : Fits M (pref a)) (q : Fits M u) (g : 0 < r u)
    (h : i ≤ M+M) : Fits M (chainAt i a u) := by
  induction i with
  | zero => exact p.parts.2
  | succ i ih =>
    rw [step]
    refine .node q (ih (by omega)) g ?_ ?_
    · cases i with
      | zero =>
        have l := p.partial.1
        simp only [r,if_true] at l
        change _ → r a ≤ M
        omega
      | succ i => rw [step]; simp only [r,if_neg (Nat.ne_of_gt g)]; omega
    · exact slope (b := nest (i+1)) q.good (stored p.good)
        (by rw [nest_size]; exact h)
        (by change r u < r (.fork u _); rw [r,if_neg (Nat.ne_of_gt g)]; omega)

theorem Fits.nonbare (p : Fits M (pref a)) (q : Fits M u) (g : 0 < r u)
    (h : m+2 ≤ M) : Fits M (growAt m a u) := by
  rw [applied]
  refine .node (p.nested (i := m+1) q g (by omega)) q (pos _ _) ?_ ?_
  · have l := applied_rank m a g
    rw [applied] at l
    omega
  · exact slope (b := updateAt m) q.good (stored p.good)
      (by rw [full_size]; omega) (by rw [applied_rank _ _ g]; omega)

theorem Fits.iterates (p : Fits M s) (h : m+2 ≤ M) (i : Nat) :
    Fits M (iterate (updateAt m) i s) := by
  induction i generalizing s with
  | zero => exact p
  | succ i ih =>
    apply ih
    by_cases e : s = .x
    · subst s
      have q := height_substShape .x .x (updateAt m)
      rw [ht,full_size] at q
      exact .small (by omega)
    · exact Fits.nonbare (a := .x) (.small (show 1 ≤ M by omega)) p (positive e) h

end FrontierResearch.SoleEdge
