import FrontierResearch.Reduction

/-! Equality on bit-zero encodings is exactly intersection of the two
machine trajectories. The times need not coincide. -/
namespace FrontierResearch.Meeting
open Machine ReductionOrbit Lambda

theorem factors {a b c d : Nat} (e : 2^a * 3^b = 2^c * 3^d) :
    a = c ∧ b = d := by
  have parity {i j k l : Nat} (h : 2^i * 3^j = 2^k * 3^l) : i = 0 ↔ k = 0 := by
    have q := congrArg (fun z => z % 2) h
    have r (u v : Nat) : 2^u * 3^v % 2 = if u = 0 then 1 else 0 := by
      simpa only [padding, Nat.mul_zero, Nat.zero_add, Nat.one_mul] using factor_mod_two 0 u v
    change 2^i * 3^j % 2 = 2^k * 3^l % 2 at q
    rw [r, r] at q
    split at q <;> split at q <;> omega
  induction a generalizing c with
  | zero =>
    obtain rfl := (parity e).mp rfl
    simp only [Nat.pow_zero, Nat.one_mul] at e
    exact ⟨rfl, (Nat.pow_right_inj (by decide : 1 < 3)).mp e⟩
  | succ a ih =>
    cases c with
    | zero => exact ((Nat.succ_ne_zero a) ((parity e).mpr rfl)).elim
    | succ c =>
      rw [Nat.pow_succ', Nat.pow_succ' (m := 2) (n := c),
        Nat.mul_assoc, Nat.mul_assoc 2] at e
      obtain ⟨h,g⟩ := ih (Nat.mul_left_cancel (by decide : 0 < 2) e)
      exact ⟨congrArg Nat.succ h,g⟩

theorem injective {p : List Instr} {cap : Nat} {x y : EConfig}
    (hx : x.cfg.pc ≤ p.length) (hy : y.cfg.pc ≤ p.length)
    (h : encode p cap x = encode p cap y) : x.cfg = y.cfg := by
  have a := encode_control p cap x hx
  rw [h, encode_control _ _ _ hy] at a
  have pc := encoded_pc_residue p cap x hx
  rw [h, encoded_pc_residue _ _ _ hy] at pc
  rw [encode, encode, a, Nat.mul_assoc, Nat.mul_assoc (base p * padding cap)] at h
  have pos : 0 < base p * padding cap := Nat.mul_pos (base_pos p) (by unfold padding; omega)
  have e := factors (Nat.mul_left_cancel pos (Nat.add_right_cancel h))
  change Config.mk x.cfg.pc x.cfg.a x.cfg.b = Config.mk y.cfg.pc y.cfg.a y.cfg.b
  rw [pc, e.1, e.2]
theorem track (p : List Instr) (s : Config) (cap i : Nat) :
    (table p).orbit (start p s cap) i = encode p cap ⟨run p s i, false⟩ := by
  have step (x : Config) : eStep p ⟨x,false⟩ = ⟨machineStep p x,false⟩ := by
    unfold eStep
    split
    · rw [machineStep_at_missing _ _ (by assumption)]
    · rfl
  have path : eRun p ⟨normalize p s,false⟩ i = ⟨run p s i,false⟩ := by
    induction i with
    | zero => rfl
    | succ i ih => rw [eRun, ih, step, run]
  exact (orbit_start p s cap false i).trans (congrArg (encode p cap) path)

theorem valid (p : List Instr) (s : Config) (i : Nat) : (run p s i).pc ≤ p.length := by
  cases i with
  | zero => exact normalize_pc_le p s
  | succ i => exact machineStep_pc_le p _

def call (p : List Instr) (s : Config) :=
  word (table p) (start p s (GateCompiler.limit (table p)))

theorem meet_iff (p : List Instr) (s u : Config) :
    Equal (call p s) (call p u) ↔ ∃ i j, run p s i = run p u j := by
  let n := GateCompiler.limit (table p)
  have hi (v : Config) (i : Nat) : n ≤ (table p).orbit (start p v n) i :=
    high p v n false i
  unfold call
  rw [orbit_iff (hi s) (hi u)]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  rw [track, track]
  exact ⟨fun e => injective (valid p s i) (valid p u j) e, fun e => by rw [e]⟩

end FrontierResearch.Meeting
