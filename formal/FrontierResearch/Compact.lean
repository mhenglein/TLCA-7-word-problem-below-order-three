import FrontierResearch.ReductionOrbit
import FrontierResearch.ReductionSource

/-! A smaller arithmetic encoding for the already verified reduction.

The machine simulator and the lambda separation theorem are unchanged.  This
module only proves that one low base-six digit per instruction, together with
the fixed cap-240 padding, is enough for the same adjacent-start argument. -/
namespace FrontierResearch.Compact

open FrontierResearch.Heights
open FrontierResearch.Lambda
open FrontierResearch.Machine
open FrontierResearch.GateCompiler
open FrontierResearch.ReductionOrbit
open FrontierResearch.ReductionSource

def limit (p : List Instr) : Nat := GateCompiler.limit (table p)

def N (p : List Instr) : Nat := 1440 * base p

theorem rows_eq (p : List Instr) : 6 ^ (table p).digits = 6 * base p := by
  change 6 ^ digits p = 6 * base p
  exact modulus_eq_six_base p

theorem rows_linear (p : List Instr) :
    6 ^ (table p).digits ≤ 36 * (2 * p.length + 1) := by
  calc
    6 ^ (table p).digits = 6 * base p := rows_eq p
    _ ≤ 6 * (6 * (2 * p.length + 1)) :=
      Nat.mul_le_mul_left 6 (base_upper p)
    _ = 36 * (2 * p.length + 1) := by omega

theorem base_div_six_mul (p : List Instr) : base p / 6 * 6 = base p := by
  unfold base
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
  simp [Nat.mul_comm]

theorem base_div_six (p : List Instr) : base p / 6 = scale p := by
  unfold base
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 6)

theorem alpha_le (p : List Instr) (r : Nat) : alphaOf p r ≤ 18 := by
  unfold alphaOf
  rw [List.head?_drop]
  split
  · cases p[pcOf p r]? with
    | none => simp
    | some i => cases i <;> simp <;> split <;> omega
  · omega

theorem bitOf_le (p : List Instr) (r : Nat) : bitOf p r ≤ 1 := by
  unfold bitOf
  have h := Nat.mod_lt (controlOf p r) (by decide : 0 < 2)
  omega

theorem fallthrough_lt_base (p : List Instr) (r : Nat) :
    fallthrough p r < base p := by
  unfold fallthrough
  have hc := clip_le p (pcOf p r + 1)
  have hb := bitOf_le p r
  have hbase := base_large p
  omega

theorem targetOf_lt_base (p : List Instr) (r : Nat) :
    targetOf p r < base p := by
  unfold targetOf
  rw [List.head?_drop]
  have hf := fallthrough_lt_base p r
  have hc (q : Nat) := clip_le p q
  have hb := bitOf_le p r
  have hbase := base_large p
  split
  · cases p[pcOf p r]? with
    | none => simp; omega
    | some i =>
      cases i with
      | incA => exact hf
      | incB => exact hf
      | decA q =>
          by_cases hz : aZero p r = true
          · simp [hz]
            exact hf
          · simp [hz]
            have hq := hc q
            omega
      | decB q =>
          by_cases hz : bZero p r = true
          · simp [hz]
            exact hf
          · simp [hz]
            have hq := hc q
            omega
  · omega

theorem control_div_le (p : List Instr) (r : Nat) :
    controlOf p r / 6 ≤ base p / 6 - 1 := by
  have hc : controlOf p r < base p := Nat.mod_lt _ (base_pos p)
  have hd : controlOf p r / 6 < base p / 6 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).2
    calc
      controlOf p r < base p := hc
      _ = base p / 6 * 6 := (base_div_six_mul p).symm
  omega

theorem row_weight_formula_le (p : List Instr) (r : Nat) :
    weight (rowFor p r) ≤
      17 + (base p - 1) + 18 * (base p / 6 - 1) := by
  have ha : alphaOf p r ≤ 18 := alpha_le p r
  have hpos : 0 < alphaOf p r := alpha_pos p r
  have ht : targetOf p r < base p := targetOf_lt_base p r
  have hd : controlOf p r / 6 ≤ base p / 6 - 1 := control_div_le p r
  have hs : alphaOf p r * (controlOf p r / 6) ≤
      18 * (base p / 6 - 1) := Nat.mul_le_mul ha hd
  have he : alphaOf p r - 1 ≤ 17 := by omega
  have ht : targetOf p r ≤ base p - 1 := by omega
  have hleft : (alphaOf p r - 1) + targetOf p r ≤
      17 + (base p - 1) := Nat.add_le_add he ht
  have hsum := Nat.add_le_add_right hleft
    (alphaOf p r * (controlOf p r / 6))
  have hsum' := Nat.add_le_add_left hs (17 + (base p - 1))
  change (alphaOf p r - 1) + targetOf p r +
      alphaOf p r * (controlOf p r / 6) ≤
      17 + (base p - 1) + 18 * (base p / 6 - 1)
  apply Nat.le_trans hsum
  apply Nat.le_trans hsum'
  exact Nat.le_refl _

theorem row_weight_le (p : List Instr) (r : Nat) :
    weight (rowFor p r) ≤ 4 * base p - 2 := by
  have h := row_weight_formula_le p r
  apply Nat.le_trans h
  rw [base_div_six p]
  unfold base
  have hs := scale_pos p
  omega

theorem bound_le_of_row (t : Table) (M : Nat)
    (h : ∀ r, weight (t.row r) ≤ M) :
    ∀ n, bound t n ≤ M := by
  intro n
  induction n with
  | zero => simp [bound]
  | succ n ih =>
    rw [bound]
    exact (Nat.max_le).2 ⟨ih, h n⟩

theorem mass_formula_le (p : List Instr) :
    mass (table p) ≤ 17 + (base p - 1) + 18 * (base p / 6 - 1) := by
  unfold mass
  exact bound_le_of_row (table p) _ (fun r => row_weight_formula_le p r) _

theorem mass_le (p : List Instr) :
    mass (table p) ≤ 4 * base p - 2 := by
  have h := mass_formula_le p
  apply Nat.le_trans h
  rw [base_div_six p]
  unfold base
  have hs := scale_pos p
  omega

theorem limit_eq (p : List Instr) : limit p = N p := by
  change GateCompiler.limit (table p) = 1440 * base p
  unfold GateCompiler.limit
  rw [rows_eq]
  have hm := mass_le p
  have hmass' := Nat.add_le_add_right hm 1
  have hB : 0 < base p := base_pos p
  have hmass : mass (table p) + 1 ≤ 4 * base p - 1 := by
    apply Nat.le_trans hmass'
    omega
  have hsecond' := Nat.mul_le_mul_left 6 hmass
  have hsecond : 6 * (mass (table p) + 1) ≤ 1440 * base p := by
    apply Nat.le_trans hsecond'
    omega
  rw [show 240 * (6 * base p) = 1440 * base p by omega]
  exact Nat.max_eq_left hsecond

theorem encode_ge_N (p : List Instr) (x : EConfig) :
    N p ≤ encode p 240 x := by
  rw [encode_as_base]
  have hbase : 0 < base p := base_pos p
  have hprod : padding 240 ≤ product 240 x := by
    unfold product
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _
      (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have hpad : 1440 ≤ padding 240 := by decide
  have hmul : 1440 * base p ≤ base p * product 240 x := by
    have h₁ : 1440 * base p ≤ base p * padding 240 := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (base p) hpad
    have h₂ : base p * padding 240 ≤ base p * product 240 x :=
      Nat.mul_le_mul_left (base p) hprod
    exact Nat.le_trans h₁ h₂
  exact Nat.le_trans (by simpa [N] using hmul) (Nat.le_add_right _ _)

theorem high (p : List Instr) (s : Config) (bit : Bool) (i : Nat) :
    limit p ≤ (table p).orbit (start p s 240 + bit.toNat) i := by
  rw [orbit_start]
  rw [limit_eq]
  exact encode_ge_N p _

def reduce (p : List Instr) (s : Config) : Mix × Mix :=
  let t := table p
  let n := start p s 240
  (word t n, word t (n + 1))

theorem reduction_iff (p : List Instr) (s : Config) :
    Equal (reduce p s).1 (reduce p s).2 ↔ ReductionSource.Terminates p s := by
  let t := table p
  let n := start p s 240
  have left : ∀ i, GateCompiler.limit t ≤ t.orbit n i := by
    intro i
    exact high p s false i
  have right : ∀ j, GateCompiler.limit t ≤ t.orbit (n + 1) j := by
    intro j
    exact high p s true j
  exact (orbit_iff left right).trans
    ((meets_iff p s 240).trans (ReductionSource.halts_iff p s))

end FrontierResearch.Compact
