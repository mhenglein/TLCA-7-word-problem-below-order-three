import FrontierResearch.GateRow

/-! Build a finite Shape by a bounded scan of the table. All choices
depending on the unknown input are gates in that Shape. -/
namespace FrontierResearch.GateCompiler
open Head WeakOpen TowerProducts Heights GateBits GateReference GateChoice GateRow

def weight (row : Row) := row.extra + row.add + row.sub

def bound (t : Table) : Nat → Nat
  | 0 => 0
  | j+1 => max (bound t j) (weight (t.row j))

def mass (t : Table) := bound t (6^t.digits)

def limit (t : Table) := max (240 * 6^t.digits) (6 * (mass t + 1))

def scan (t : Table) (src : Shape) (r : Ref) : Nat → Shape
  | 0 => quotient src
  | j+1 => applyRow src r (scan t src r j) (matchesAt src t.digits j) (t.row j)

def compile (t : Table) : Shape :=
  scan t .x (large .x (mass t + 4)) (6^t.digits)

theorem weight_le (t : Table) (i j : Nat) (h : i < j) :
    weight (t.row i) ≤ bound t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [bound]
    by_cases e : i = j
    · subst i; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

variable {t : Table} {n L : Nat}

theorem ample (h : limit t ≤ n) : 240 ≤ n := by
  have k : 0 < 6^t.digits := Nat.pow_pos (by decide)
  unfold limit at h
  omega

theorem reserve (h : limit t ≤ n) (le : (mass t+4)*n ≤ L) (i : Nat)
    (hi : i < 6^t.digits) :
    (t.row i).sub < n/6 ∧ n/6 + (t.row i).extra * (n/6) + (t.row i).add + 15 ≤ L := by
  have hn := ample h
  have m : weight (t.row i) ≤ mass t := weight_le t _ _ hi
  unfold weight at m
  have a := Nat.mul_le_mul_right n (show (t.row i).extra ≤ mass t by omega)
  have b := Nat.mul_le_mul_left (t.row i).extra (show n/6 ≤ n by omega)
  unfold limit at h
  rw [Nat.add_mul] at le
  omega

/-- Until the matching row, keep the quotient. Then keep the result. -/
def soFar (t : Table) (n j : Nat) :=
  if n % 6^t.digits < j then t.step n else n/6

theorem soFar_bounds (h : limit t ≤ n) (le : (mass t+4)*n ≤ L) (j) :
    0 < soFar t n j ∧ soFar t n j + 15 ≤ L := by
  have hn := ample h
  obtain ⟨a,b⟩ := reserve h le (n % 6^t.digits) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  unfold soFar Table.step Row.eval
  rw [Nat.succ_mul]
  split <;> omega

theorem scan_ok {z src r} (p : Gives z src (g n)) (h : limit t ≤ n)
    (e : At z r L) (le : (mass t+4)*n ≤ L) (j : Nat) (hj : j ≤ 6^t.digits) :
    Gives z (scan t src r j) (g (soFar t n j)) := by
  induction j with
  | zero =>
    rw [soFar, if_neg (Nat.not_lt_zero _)]
    exact quotient_ok p (ample h)
  | succ j ih =>
    have hj' : j < 6^t.digits := hj
    have test := matchesAt_ok p t.digits j (Nat.le_trans (Nat.le_max_left _ _) h)
    rw [Nat.mod_eq_of_lt hj'] at test
    have next := apply_ok p (ample h) e (by rw [Nat.add_mul] at le; omega)
      test (ih (by omega)) (t.row j)
    have bounds := soFar_bounds h le j
    by_cases eq : n % 6^t.digits = j
    · have prev : soFar t n j = n/6 := by rw [soFar, eq, if_neg (Nat.lt_irrefl _)]
      have final : soFar t n (j+1) = n/6 + (t.row j).extra * (n/6)
          + (t.row j).add - (t.row j).sub := by
        rw [soFar, if_pos (by omega), Table.step, eq, Row.eval, Nat.succ_mul,
          Nat.add_comm _ (n/6)]
      have room := reserve h le j hj'
      simp only [decide_eq_true eq, ↓reduceIte, prev] at next
      rw [final]
      exact next room.1 (by omega)
    · have keep : soFar t n (j+1) = soFar t n j := by
        unfold soFar; split <;> split <;> first | rfl | omega
      simp only [decide_eq_false eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at next
      rw [keep]
      exact next bounds.1 bounds.2

/-- The circuit itself has no other kind of leaf than the placeholder. -/
theorem compile_ok (t : Table) (n : Nat) (h : limit t ≤ n) :
    Path ((compile t).fill W.ap (g n)) (g (t.step n)) := by
  have p : Gives (g n) .x (g n) := .refl _
  obtain ⟨L, le, e⟩ := large_ok p (ample h) (mass t+4)
  have result := scan_ok p h e le (6^t.digits) (Nat.le_refl _)
  rw [soFar, if_pos (Nat.mod_lt _ (Nat.pow_pos (by decide)))] at result
  exact result

end FrontierResearch.GateCompiler
