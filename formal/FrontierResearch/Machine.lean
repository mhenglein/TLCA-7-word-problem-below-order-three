import FrontierResearch.Heights

namespace FrontierResearch.Machine

open FrontierResearch.Heights

/-! Encode a two-counter machine by a fixed table. Each ordinary step preserves
one extra bit. A missing instruction clears it. The partial semantics and the
proof that clipping preserves halting are in ReductionSource. -/

inductive Instr where
  | incA
  | incB
  | decA (q : Nat)
  | decB (q : Nat)
  deriving DecidableEq

structure Config where
  pc : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

structure EConfig where
  cfg : Config
  bit : Bool
  deriving DecidableEq

def clip (p : List Instr) (pc : Nat) : Nat := min pc p.length

def normalize (p : List Instr) (s : Config) : Config :=
  { s with pc := clip p s.pc }

def machineStep (p : List Instr) (s : Config) : Config :=
  if s.pc < p.length then
    match p[s.pc]? with
    | none => { s with pc := p.length }
    | some Instr.incA => { pc := clip p (s.pc + 1), a := s.a + 1, b := s.b }
    | some Instr.incB => { pc := clip p (s.pc + 1), a := s.a, b := s.b + 1 }
    | some (Instr.decA q) =>
        if s.a = 0 then { pc := clip p (s.pc + 1), a := s.a, b := s.b }
        else { pc := clip p q, a := s.a - 1, b := s.b }
    | some (Instr.decB q) =>
        if s.b = 0 then { pc := clip p (s.pc + 1), a := s.a, b := s.b }
        else { pc := clip p q, a := s.a, b := s.b - 1 }
  else
    { s with pc := p.length }

def run (p : List Instr) (s : Config) : Nat → Config
  | 0 => normalize p s
  | n + 1 => machineStep p (run p s n)

def Halts (p : List Instr) (s : Config) : Prop :=
  ∃ n, (run p s n).pc = p.length

def eStep (p : List Instr) (s : EConfig) : EConfig :=
  if s.cfg.pc = p.length then
    { cfg := s.cfg, bit := false }
  else
    { cfg := machineStep p s.cfg, bit := s.bit }

def eRun (p : List Instr) (s : EConfig) : Nat → EConfig
  | 0 => s
  | n + 1 => eStep p (eRun p s n)

/-! The low digits hold the address and bit. One additional digit tests
both divisibilities of the register product. -/

/-! Choose the least useful power of six without a logarithm or a search.  The
recursive depth keeps `6 * 6^(depth n)` just above `2*n+1` and within one
factor of it. -/
def depth : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let d := depth n
      if 2 * (n + 1) + 1 < 6 * 6 ^ d then d else d + 1

def exponent (p : List Instr) : Nat := depth p.length + 1

def digits (p : List Instr) : Nat := exponent p + 1

def scale (p : List Instr) : Nat := 6 ^ depth p.length

def base (p : List Instr) : Nat := 6 * scale p

def modulus (p : List Instr) : Nat := 6 ^ digits p

def padding (cap : Nat) : Nat := 6 * cap + 1

def code (x : EConfig) : Nat := 2 * x.cfg.pc + x.bit.toNat

def encode (p : List Instr) (cap : Nat) (x : EConfig) : Nat :=
  base p * padding cap * 2 ^ x.cfg.a * 3 ^ x.cfg.b + code x

def product (cap : Nat) (x : EConfig) : Nat :=
  padding cap * 2 ^ x.cfg.a * 3 ^ x.cfg.b

def start (p : List Instr) (s : Config) (cap : Nat) : Nat :=
  encode p cap { cfg := normalize p s, bit := false }

def controlOf (p : List Instr) (r : Nat) : Nat := r % base p

def pcOf (p : List Instr) (r : Nat) : Nat := controlOf p r / 2

def bitOf (p : List Instr) (r : Nat) : Nat := controlOf p r % 2

def factorResidue (p : List Instr) (r : Nat) : Nat := r / base p % 6

def aZero (p : List Instr) (r : Nat) : Bool := factorResidue p r % 2 == 1

def bZero (p : List Instr) (r : Nat) : Bool := !(factorResidue p r % 3 == 0)

def fallthrough (p : List Instr) (r : Nat) : Nat :=
  2 * clip p (pcOf p r + 1) + bitOf p r

/-- Use the head after dropping the address. The proof below rewrites
this to ordinary list lookup by List.head?_drop. -/
def targetOf (p : List Instr) (r : Nat) : Nat :=
  if pcOf p r < p.length then
    match (p.drop (pcOf p r)).head? with
    | none => 2 * p.length
    | some Instr.incA => fallthrough p r
    | some Instr.incB => fallthrough p r
    | some (Instr.decA q) => if aZero p r then fallthrough p r else 2 * clip p q + bitOf p r
    | some (Instr.decB q) => if bZero p r then fallthrough p r else 2 * clip p q + bitOf p r
  else
    2 * p.length

def alphaOf (p : List Instr) (r : Nat) : Nat :=
  if pcOf p r < p.length then
    match (p.drop (pcOf p r)).head? with
    | none => 6
    | some Instr.incA => 12
    | some Instr.incB => 18
    | some (Instr.decA _) => if aZero p r then 6 else 3
    | some (Instr.decB _) => if bZero p r then 6 else 2
  else
    6

def rowFor (p : List Instr) (r : Nat) : Row :=
  { extra := alphaOf p r - 1
    add := targetOf p r
    sub := alphaOf p r * (controlOf p r / 6) }

def table (p : List Instr) : Heights.Table :=
  { digits := digits p, row := rowFor p }

theorem six_pow_succ_le (n : Nat) : n + 1 ≤ 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        n + 1 + 1 ≤ 6 * (n + 1) := by omega
        _ ≤ 6 * 6 ^ n := Nat.mul_le_mul_left 6 ih
        _ = 6 ^ (n + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

theorem depth_bounds (n : Nat) :
    2 * n + 1 < 6 * 6 ^ depth n ∧
      6 * 6 ^ depth n ≤ 6 * (2 * n + 1) := by
  induction n with
  | zero => simp [depth]
  | succ n ih =>
    let d := depth n
    let b := 6 * 6 ^ d
    have hi : 2 * n + 1 < b ∧ b ≤ 6 * (2 * n + 1) := by
      simpa [d, b] using ih
    have hb : 0 < b := by
      dsimp [b]
      exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    by_cases h : 2 * (n + 1) + 1 < b
    · have hd : depth (n + 1) = d := by simp [depth, d, h, b]
      rw [hd]
      constructor
      · simpa [b] using h
      · dsimp [b] at hi ⊢
        omega
    · have hle : b ≤ 2 * (n + 1) + 1 := by omega
      have hd : depth (n + 1) = d + 1 := by simp [depth, d, h, b]
      rw [hd]
      rw [Nat.pow_succ']
      constructor
      · dsimp [b] at hi hb ⊢
        omega
      · dsimp [b] at hle ⊢
        omega

theorem scale_pos (p : List Instr) : 0 < scale p := by
  unfold scale
  exact Nat.pow_pos (by omega)

theorem base_pos (p : List Instr) : 0 < base p := by
  unfold base
  exact Nat.mul_pos (by omega) (scale_pos p)

theorem base_eq_pow (p : List Instr) : base p = 6 ^ exponent p := by
  exact (Nat.pow_succ' (m := 6) (n := depth p.length)).symm

theorem modulus_eq_six_base (p : List Instr) : modulus p = 6 * base p := by
  rw [base_eq_pow, modulus, digits, Nat.pow_succ']

theorem base_large (p : List Instr) : 2 * p.length + 1 < base p := by
  rw [base_eq_pow]
  simpa [exponent, Nat.pow_succ'] using (depth_bounds p.length).1

theorem base_upper (p : List Instr) :
    base p ≤ 6 * (2 * p.length + 1) := by
  rw [base_eq_pow]
  simpa [exponent, Nat.pow_succ'] using (depth_bounds p.length).2

theorem clip_le (p : List Instr) (n : Nat) : clip p n ≤ p.length := by
  exact Nat.min_le_right _ _

theorem normalize_pc_le (p : List Instr) (s : Config) : (normalize p s).pc ≤ p.length := by
  exact clip_le p s.pc

theorem machineStep_pc_le (p : List Instr) (s : Config) :
    (machineStep p s).pc ≤ p.length := by
  unfold machineStep
  split
  · cases p[s.pc]? with
    | none => simp
    | some i => cases i <;> simp [clip_le] <;> split <;> simp [clip_le]
  · simp

theorem eStep_pc_le (p : List Instr) (s : EConfig) :
    (eStep p s).cfg.pc ≤ p.length := by
  unfold eStep
  split <;> simp_all [machineStep_pc_le]

theorem eRun_pc_le (p : List Instr) (s : EConfig) (h : s.cfg.pc ≤ p.length) (i : Nat) :
    (eRun p s i).cfg.pc ≤ p.length := by
  induction i with
  | zero => exact h
  | succ i _ => exact eStep_pc_le p _

theorem bit_toNat_le (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> simp

theorem code_le (p : List Instr) (x : EConfig) (h : x.cfg.pc ≤ p.length) :
    code x ≤ 2 * p.length + 1 := by
  unfold code
  cases x.bit <;> simp
  · omega
  · omega

theorem code_lt_base (p : List Instr) (x : EConfig) (h : x.cfg.pc ≤ p.length) :
    code x < base p := by
  exact Nat.lt_of_le_of_lt (code_le p x h) (base_large p)

theorem padding_mod_two (cap : Nat) : padding cap % 2 = 1 := by
  simp [padding, Nat.add_mod, Nat.mul_mod]

theorem padding_mod_three (cap : Nat) : padding cap % 3 = 1 := by
  simp [padding, Nat.add_mod, Nat.mul_mod]

theorem three_pow_mod_two (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      simpa using ih

theorem two_pow_mod_three_ne_zero (n : Nat) : 2 ^ n % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      intro h
      have hx : 2 ^ n % 3 < 3 := Nat.mod_lt _ (by omega)
      omega

theorem factor_mod_two (cap a b : Nat) :
    (padding cap * 2 ^ a * 3 ^ b) % 2 = if a = 0 then 1 else 0 := by
  cases a with
  | zero =>
      simp [padding_mod_two, three_pow_mod_two, Nat.mul_mod]
  | succ a =>
      have hd : 2 ∣ padding cap * 2 ^ (a + 1) * 3 ^ b := by
        refine ⟨padding cap * 2 ^ a * 3 ^ b, ?_⟩
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      simp [Nat.mod_eq_zero_of_dvd hd]

theorem factor_mod_three (cap a b : Nat) :
    (padding cap * 2 ^ a * 3 ^ b) % 3 = 0 ↔ 0 < b := by
  cases b with
  | zero =>
      simp only [Nat.pow_zero, Nat.mul_one]
      rw [Nat.mul_mod, padding_mod_three]
      simp only [Nat.one_mul, Nat.mod_mod]
      exact ⟨fun h => (two_pow_mod_three_ne_zero a h).elim, fun h => (by omega)⟩
  | succ b =>
      constructor
      · intro _
        omega
      · intro _
        apply Nat.mod_eq_zero_of_dvd
        refine ⟨padding cap * 2 ^ a * 3 ^ b, ?_⟩
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem factor_residue_a_test (cap a b : Nat) :
    ((padding cap * 2 ^ a * 3 ^ b) % 6) % 2 = 1 ↔ a = 0 := by
  rw [Nat.mod_mod_of_dvd _ ⟨3, by omega⟩, factor_mod_two]
  cases a <;> simp

theorem factor_residue_b_test (cap a b : Nat) :
    ((padding cap * 2 ^ a * 3 ^ b) % 6) % 3 = 0 ↔ 0 < b := by
  rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩]
  exact factor_mod_three cap a b

theorem encode_as_base (p : List Instr) (cap : Nat) (x : EConfig) :
    encode p cap x = base p * product cap x + code x := by
  simp [encode, product, Nat.mul_assoc]

theorem encode_control (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    controlOf p (encode p cap x) = code x := by
  unfold controlOf
  rw [encode_as_base, Nat.mul_add_mod, Nat.mod_eq_of_lt (code_lt_base p x hpc)]

theorem encode_factor_residue (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    factorResidue p (encode p cap x) = product cap x % 6 := by
  unfold factorResidue
  rw [encode_as_base]
  rw [Nat.mul_add_div (base_pos p)]
  have hc : code x / base p = 0 := Nat.div_eq_of_lt (code_lt_base p x hpc)
  simp [hc]

theorem alpha_pos (p : List Instr) (r : Nat) : 0 < alphaOf p r := by
  unfold alphaOf
  rw [List.head?_drop]
  split
  · cases p[pcOf p r]? with
    | none => simp
    | some i => cases i <;> simp <;> split <;> omega
  · omega

theorem modulus_dvd (p : List Instr) : base p ∣ modulus p := by
  rw [modulus_eq_six_base]
  exact ⟨6, by simp [Nat.mul_comm]⟩

theorem encoded_control_residue (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    controlOf p (encode p cap x % modulus p) = code x := by
  unfold controlOf
  rw [Nat.mod_mod_of_dvd _ (modulus_dvd p)]
  exact encode_control p cap x hpc

theorem encoded_factor_residue (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    factorResidue p (encode p cap x % modulus p) = product cap x % 6 := by
  unfold factorResidue
  rw [modulus_eq_six_base]
  rw [show 6 * base p = base p * 6 by simp [Nat.mul_comm]]
  have hquot := Nat.mod_mul_right_div_self (encode p cap x) (base p) 6
  rw [hquot, Nat.mod_mod]
  exact encode_factor_residue p cap x hpc

theorem encoded_pc_residue (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    pcOf p (encode p cap x % modulus p) = x.cfg.pc := by
  unfold pcOf
  rw [encoded_control_residue p cap x hpc]
  unfold code
  cases x.bit <;> simp <;> omega

theorem encoded_bit_residue (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    bitOf p (encode p cap x % modulus p) = x.bit.toNat := by
  unfold bitOf
  rw [encoded_control_residue p cap x hpc]
  unfold code
  cases x.bit <;> simp

theorem encoded_aZero_residue (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    aZero p (encode p cap x % modulus p) = decide (x.cfg.a = 0) := by
  unfold aZero
  rw [encoded_factor_residue p cap x hpc]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  simpa [product] using factor_residue_a_test cap x.cfg.a x.cfg.b

theorem encoded_bZero_residue (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    bZero p (encode p cap x % modulus p) = decide (x.cfg.b = 0) := by
  unfold bZero
  rw [encoded_factor_residue p cap x hpc]
  by_cases hz : (product cap x % 6) % 3 = 0
  · have hb : 0 < x.cfg.b := (factor_residue_b_test cap x.cfg.a x.cfg.b).mp hz
    have hbne : x.cfg.b ≠ 0 := by omega
    simp [hz, hbne]
  · have hb : ¬ 0 < x.cfg.b := by
      intro h
      exact hz ((factor_residue_b_test cap x.cfg.a x.cfg.b).mpr h)
    have hbzero : x.cfg.b = 0 := by omega
    have hz3 : ¬ product cap x % 3 = 0 := by
      have heq : product cap x % 6 % 3 = product cap x % 3 :=
        Nat.mod_mod_of_dvd _ ⟨2, by omega⟩
      rw [← heq]
      exact hz
    simp [hbzero, hz3]

/-- The row subtraction cancels exactly the contribution of the low digits. -/
theorem row_eval_encoded (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    (rowFor p (encode p cap x % modulus p)).eval (encode p cap x) =
      alphaOf p (encode p cap x % modulus p) * scale p * product cap x +
        targetOf p (encode p cap x % modulus p) := by
  let r := encode p cap x % modulus p
  let α := alphaOf p r
  let t := targetOf p r
  have hα : 0 < α := alpha_pos p r
  have hquot : encode p cap x / 6 = scale p * product cap x + code x / 6 := by
    rw [encode_as_base, base, Nat.mul_assoc, Nat.mul_add_div (by decide : 0 < 6)]
  change ((α - 1 + 1) * (encode p cap x / 6) + t -
    α * (controlOf p r / 6)) = α * scale p * product cap x + t
  rw [hquot, encoded_control_residue p cap x hpc]
  have hα' : α - 1 + 1 = α := by omega
  rw [hα']
  simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]

/-- Check the missing instruction and all four real instructions. -/
theorem step_encoded (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) :
    (table p).step (encode p cap x) = encode p cap (eStep p x) := by
  change (rowFor p (encode p cap x % modulus p)).eval (encode p cap x) = _
  rw [row_eval_encoded p cap x hpc, encode_as_base p cap (eStep p x)]
  simp only [alphaOf, targetOf, fallthrough, encoded_pc_residue p cap x hpc,
    encoded_bit_residue p cap x hpc, encoded_aZero_residue p cap x hpc,
    encoded_bZero_residue p cap x hpc, List.head?_drop]
  by_cases halt : x.cfg.pc = p.length
  · simp [eStep, halt, base, code, product]
  have live : x.cfg.pc < p.length := by omega
  have present := List.getElem?_eq_getElem live
  simp only [live, ↓reduceIte, present, eStep, halt, machineStep, base, code, product]
  cases p[x.cfg.pc] with
  | incA =>
    simp only [Nat.pow_succ, show (12 : Nat) = 6 * 2 by decide, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm]
  | incB =>
    simp only [Nat.pow_succ, show (18 : Nat) = 6 * 3 by decide, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm]
  | decA q =>
    cases ha : x.cfg.a with
    | zero => simp
    | succ a =>
      simp only [decide_eq_true_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.pow_succ,
        show (6 : Nat) = 3 * 2 by decide, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  | decB q =>
    cases hb : x.cfg.b with
    | zero => simp
    | succ b =>
      simp only [decide_eq_true_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.pow_succ,
        show (6 : Nat) = 2 * 3 by decide, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem encode_ge_cap (p : List Instr) (cap : Nat) (x : EConfig) : cap ≤ encode p cap x := by
  rw [encode_as_base]
  have lo : padding cap ≤ product cap x := by
    unfold product
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  exact Nat.le_trans (by unfold padding; omega : cap ≤ padding cap)
    (Nat.le_trans lo (Nat.le_trans (Nat.le_mul_of_pos_left _ (base_pos p)) (Nat.le_add_right _ _)))

theorem start_bit (p : List Instr) (s : Config) (cap : Nat) (bit : Bool) :
    start p s cap + bit.toNat = encode p cap ⟨normalize p s, bit⟩ := by
  cases bit <;> simp [start, encode, code, Nat.add_assoc]

theorem orbit_encoded (p : List Instr) (cap : Nat) (x : EConfig)
    (hpc : x.cfg.pc ≤ p.length) (i : Nat) :
    (table p).orbit (encode p cap x) i = encode p cap (eRun p x i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Heights.Table.orbit, ih]
    exact step_encoded p cap (eRun p x i) (eRun_pc_le p x hpc i)

theorem orbit_start (p : List Instr) (s : Config) (cap : Nat) (bit : Bool) (i : Nat) :
    (table p).orbit (start p s cap + bit.toNat) i =
      encode p cap (eRun p ⟨normalize p s, bit⟩ i) := by
  rw [start_bit]
  exact orbit_encoded p cap _ (normalize_pc_le p s) i

/-- Padding is independent of the orbit. The compiler limit can be chosen first. -/
theorem high (p : List Instr) (s : Config) (cap : Nat) (bit : Bool) (i : Nat) :
    cap ≤ (table p).orbit (start p s cap + bit.toNat) i := by
  rw [orbit_start]
  exact encode_ge_cap _ _ _

theorem machineStep_at_missing (p : List Instr) (s : Config)
    (h : s.pc = p.length) : machineStep p s = s := by
  cases s with
  | mk pc a b =>
    change pc = p.length at h
    subst pc
    simp [machineStep]

theorem eStep_cfg (p : List Instr) (s : EConfig) :
    (eStep p s).cfg = machineStep p s.cfg := by
  unfold eStep
  split
  · exact (machineStep_at_missing p s.cfg (by assumption)).symm
  · rfl

theorem eRun_cfg (p : List Instr) (s : Config) (bit : Bool) (i : Nat) :
    (eRun p ⟨normalize p s, bit⟩ i).cfg = run p s i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [eRun, eStep_cfg, ih, run]

theorem eRun_bit_nohalt (p : List Instr) (s : Config) (bit : Bool)
    (h : ¬ Halts p s) (i : Nat) :
    (eRun p ⟨normalize p s, bit⟩ i).bit = bit := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have live : (run p s i).pc ≠ p.length := fun he => h ⟨i,he⟩
    simp only [eRun, eStep, eRun_cfg, live, ↓reduceIte, ih]

theorem encode_mod_two (p : List Instr) (cap : Nat) (x : EConfig) :
    encode p cap x % 2 = x.bit.toNat := by
  rw [encode_as_base, base, Nat.mul_assoc, code]
  have := bit_toNat_le x.bit
  omega

theorem no_collision_of_nohalt (p : List Instr) (s : Config) (cap : Nat)
    (h : ¬ Halts p s) :
    ¬ ∃ i j, (table p).orbit (start p s cap) i =
      (table p).orbit (start p s cap + 1) j := by
  have bit (b : Bool) (i) :
      (table p).orbit (start p s cap + b.toNat) i % 2 = b.toNat := by
    rw [orbit_start, encode_mod_two, eRun_bit_nohalt p s b h]
  rintro ⟨i, j, eq⟩
  have zero : (table p).orbit (start p s cap) i % 2 = 0 := bit false i
  have one : (table p).orbit (start p s cap + 1) j % 2 = 1 := bit true j
  rw [eq, one] at zero
  cases zero

theorem collision_of_halt (p : List Instr) (s : Config) (cap : Nat)
    (h : Halts p s) :
    ∃ i j, (table p).orbit (start p s cap) i =
      (table p).orbit (start p s cap + 1) j := by
  obtain ⟨n, hn⟩ := h
  have meet (bit : Bool) : (table p).orbit (start p s cap + bit.toNat) (n+1) =
      encode p cap ⟨run p s n, false⟩ := by
    rw [orbit_start, eRun]
    simp only [eStep, eRun_cfg, hn, ↓reduceIte]
  exact ⟨n+1, n+1, (meet false).trans (meet true).symm⟩

/-- The two times are independent. No equality is possible on an infinite run. -/
theorem meets_iff (p : List Instr) (s : Config) (cap : Nat) :
    (∃ i j, (table p).orbit (start p s cap) i =
      (table p).orbit (start p s cap + 1) j) ↔ Halts p s := by
  refine ⟨fun e => ?_, collision_of_halt p s cap⟩
  by_cases h : Halts p s
  · exact h
  · exact (no_collision_of_nohalt p s cap h e).elim

end FrontierResearch.Machine
