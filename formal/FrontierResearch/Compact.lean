import FrontierResearch.Fixed

/-! Every machine uses a linear number of table rows. A single padding
factor of 1441 suffices for every program and every starting state. -/
namespace FrontierResearch.Compact
open Heights Lambda Machine GateCompiler ReductionOrbit ReductionSource

theorem rows_eq (p : List Instr) : 6 ^ (table p).digits = 6 * base p :=
  modulus_eq_six_base p

theorem rows_linear (p : List Instr) :
    6 ^ (table p).digits ≤ 36 * (2 * p.length + 1) := by
  rw [rows_eq]
  have := base_upper p
  omega

theorem alpha_le (p : List Instr) (r : Nat) : alphaOf p r ≤ 18 := by
  unfold alphaOf
  rw [List.head?_drop]
  split
  · cases p[pcOf p r]? with
    | none => simp
    | some i => cases i <;> simp <;> split <;> omega
  · omega

theorem target_lt (p : List Instr) (r : Nat) : targetOf p r < base p := by
  have b := base_large p
  have bit : bitOf p r ≤ 1 := by unfold bitOf; omega
  have small (q) : 2 * clip p q + bitOf p r < base p := by
    have := clip_le p q
    omega
  unfold targetOf
  rw [List.head?_drop]
  split
  · cases p[pcOf p r]? with
    | none => exact Nat.lt_trans (Nat.lt_succ_self _) b
    | some i =>
      cases i <;> simp only [fallthrough] <;> first | exact small _ | split <;> exact small _
  · omega

theorem row_weight_le (p : List Instr) (r : Nat) :
    weight (rowFor p r) ≤ 4 * base p - 2 := by
  have a := alpha_le p r
  have t := target_lt p r
  have c : controlOf p r < base p := Nat.mod_lt _ (base_pos p)
  have q := Nat.mul_le_mul_right (controlOf p r / 6) a
  have pos := scale_pos p
  unfold base at t c
  simp only [weight, rowFor, base]
  omega

theorem mass_le (p : List Instr) : mass (table p) ≤ 4 * base p - 2 := by
  suffices ∀ j, bound (table p) j ≤ 4 * base p - 2 from this _
  intro j
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.max_le.mpr ⟨ih,row_weight_le p j⟩

theorem limit_eq (p : List Instr) : limit (table p) = 1440 * base p := by
  unfold limit
  rw [rows_eq]
  have := mass_le p
  have := base_pos p
  omega

theorem enough (p : List Instr) (x : EConfig) : limit (table p) ≤ encode p 240 x := by
  rw [limit_eq, encode_as_base, Nat.mul_comm 1440]
  have h : padding 240 ≤ product 240 x := by
    unfold product
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 1440 ≤ padding 240) h))
    (Nat.le_add_right _ _)

theorem high (p : List Instr) (s : Config) (bit : Bool) (i : Nat) :
    limit (table p) ≤ (table p).orbit (start p s 240 + bit.toNat) i := by
  rw [orbit_start]
  exact enough p _

def reduce (p : List Instr) (s : Config) : Mix × Mix :=
  let n := start p s 240
  (word (table p) n, word (table p) (n+1))

theorem reduction_iff (p : List Instr) (s : Config) :
    Equal (reduce p s).1 (reduce p s).2 ↔ Terminates p s :=
  (orbit_iff (high p s false) (high p s true)).trans
    ((meets_iff p s 240).trans (halts_iff p s))

/-- The same small factor works for the cleaned program and the literal target. -/
theorem fixed (p : List Instr) (s : Config) :
    let n := Fixed.input p 240 s
    let z := Fixed.goal p 240
    (Equal (Fixed.W p n) (Fixed.W p z) ↔ Terminates p s) ∧
    (WeakOpen.Path (Head.closed (Fixed.W p n)) (Head.closed (Fixed.W p z)) ↔ Terminates p s) ∧
    (Equal (Fixed.W p n) (Fixed.W p (n+1)) ↔ Terminates p s) := by
  have h : Fixed.Safe p 240 := enough (Drain.clean p)
  exact ⟨Fixed.fixed_iff h s, Fixed.forward_iff h s, Fixed.adjacent_iff h s⟩

theorem example_heights :
    let p := [Instr.decA 0]
    let t := table p
    let n := start p ⟨0,1,0⟩ 240
    n = 17292 ∧ t.step n = 8646 ∧ t.step (n+1) = 8647 ∧
      t.orbit n 2 = 8648 ∧ t.orbit (n+1) 2 = 8649 ∧
      t.orbit n 3 = 8648 ∧ t.orbit (n+1) 3 = 8648 := by decide

end FrontierResearch.Compact
