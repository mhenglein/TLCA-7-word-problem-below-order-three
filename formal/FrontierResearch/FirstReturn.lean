import FrontierResearch.Assembler

namespace FrontierResearch.FirstReturn

open Machine Registers Virtual Assembler

def program (c : Cmd) : List Instr := [.decB 0, .decB 0] ++ emit c 2 0

def alternate (c : Cmd) : List Instr := [.incB, .decB 0] ++ emit c 2 0

theorem program_at (c : Cmd) :
    Block.At (program c) 2 (emit c 2 0) := by
  simpa [program] using (Block.right (p := program c)
    (i := 0) (a := [.decB 0, .decB 0]) (b := emit c 2 0) (Block.whole _))

theorem alternate_at (c : Cmd) :
    Block.At (alternate c) 2 (emit c 2 0) := by
  simpa [alternate] using (Block.right (p := alternate c)
    (i := 0) (a := [.incB, .decB 0]) (b := emit c 2 0) (Block.whole _))

theorem run_zero {p : List Instr} {s : Config} (hs : s.pc ≤ p.length) :
    Machine.run p s 0 = s := by
  simp [Machine.run, Machine.normalize, Machine.clip, Nat.min_eq_left hs]

theorem run_later {p : List Instr} {s t : Config} {k : Nat}
    (h : Machine.run p s k = t) (ht : t.pc ≤ p.length) (i : Nat) :
    Machine.run p s (k + i) = Machine.run p t i := by
  induction i with
  | zero =>
    simpa [Machine.run, Machine.normalize, Machine.clip, Nat.min_eq_left ht] using h
  | succ i ih =>
    rw [Nat.add_succ, Machine.run, ih, Machine.run]

theorem alternate_zero_step (c : Cmd) (a b : Nat) :
    Machine.machineStep (alternate c) ⟨0, a, b⟩ = ⟨1, a, b + 1⟩ := by
  simp [Machine.machineStep, alternate, Machine.clip]

theorem alternate_one_step (c : Cmd) (a b : Nat) :
    Machine.machineStep (alternate c) ⟨1, a, b + 1⟩ = ⟨0, a, b⟩ := by
  simp [Machine.machineStep, alternate, Machine.clip]

theorem alternate_cycle_cases (c : Cmd) {a b : Nat} (n : Nat) :
    Machine.run (alternate c) ⟨0, a, b⟩ n = ⟨0, a, b⟩ ∨
      Machine.run (alternate c) ⟨0, a, b⟩ n = ⟨1, a, b + 1⟩ := by
  induction n with
  | zero => left; exact run_zero (by simp [alternate])
  | succ n ih =>
    rcases ih with h | h
    · right
      rw [Machine.run, h]
      exact alternate_zero_step c a b
    · left
      rw [Machine.run, h]
      exact alternate_one_step c a b

theorem alternate_cycle_at_zero (c : Cmd) {x : Config} (hx : x.pc = 0) (n : Nat) :
    Machine.run (alternate c) x n = x ∨
      Machine.run (alternate c) x n = ⟨1, x.a, x.b + 1⟩ := by
  cases x with
  | mk pc a b =>
    cases hx
    exact alternate_cycle_cases c n

theorem first_hit (P : Nat → Prop) (hzero : ¬ P 0) {m : Nat} (hm : P m) :
    ∃ k, 0 < k ∧ k ≤ m ∧ P k ∧ ∀ j, 0 < j → j < k → ¬ P j := by
  classical
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => exact (hzero hm).elim
    | succ m =>
      by_cases hex : ∃ j, 0 < j ∧ j ≤ m ∧ P j
      · obtain ⟨j, hj, hjm, hjP⟩ := hex
        obtain ⟨k, hk, hkj, hkP, hmin⟩ := ih j (by omega) hjP
        exact ⟨k, hk, by omega, hkP, hmin⟩
      · refine ⟨m + 1, by omega, by omega, hm, ?_⟩
        intro j hj hlt hPj
        exact hex ⟨j, hj, by omega, hPj⟩

theorem alternate_first_eq (c : Cmd) {x y : Config} {m : Nat}
    (hzero : (Machine.run (alternate c) x 0).pc ≠ 0)
    (hend : Machine.run (alternate c) x m = y) (hy : y.pc = 0) :
    ∃ k, 0 < k ∧ Machine.run (alternate c) x k = y ∧
      ∀ j, 0 < j → j < k → (Machine.run (alternate c) x j).pc ≠ 0 := by
  let P : Nat → Prop := fun j => (Machine.run (alternate c) x j).pc = 0
  have hPm : P m := by simpa [P, hend, hy]
  obtain ⟨k, hk, hkm, hPk, hbefore⟩ := first_hit P hzero hPm
  let q := Machine.run (alternate c) x k
  have hq : Machine.run (alternate c) x k = q := rfl
  have hqpc : q.pc = 0 := by simpa [q, P] using hPk
  have hqbound : q.pc ≤ (alternate c).length := by simp [hqpc]
  have hlater := run_later hq hqbound (m - k)
  rw [Nat.add_sub_of_le hkm] at hlater
  have hcycle := alternate_cycle_at_zero c hqpc (m - k)
  have hqend : q = y := by
    rcases hcycle with hsame | hnext
    · exact ((hend.symm.trans hlater).trans hsame).symm
    · have hpc : y.pc = 1 := by
        rw [← hend, hlater, hnext]
      omega
  refine ⟨k, hk, ?_, ?_⟩
  · exact hqend ▸ hq.symm
  · intro j hj hjk hbad
    exact hbefore j hj hjk (by simpa [P] using hbad)

theorem same_step (c : Cmd) {x : Config} (hx : x.pc ≠ 0) :
    Machine.machineStep (program c) x = Machine.machineStep (alternate c) x := by
  cases x with
  | mk pc a b =>
    cases pc with
    | zero => exact (hx rfl).elim
    | succ pc =>
      simp [program, alternate, Machine.machineStep, Machine.clip]

theorem runs_agree_before (c : Cmd) {x : Config} {n : Nat}
    (hbefore : ∀ j, j < n → (Machine.run (alternate c) x j).pc ≠ 0) :
    Machine.run (program c) x n = Machine.run (alternate c) x n := by
  induction n with
  | zero =>
    have hlen : (program c).length = (alternate c).length := by
      simp [program, alternate]
    simp [Machine.run, Machine.normalize, Machine.clip, hlen]
  | succ n ih =>
    have ih' := ih (fun j hj => hbefore j (by omega))
    have hpc := hbefore n (by omega)
    rw [Machine.run, Machine.run, ih', same_step c hpc]

theorem start_prefix (c : Cmd) (s : Store) :
    Machine.run (program c) (mark 0 s) 2 = mark 2 s := by
  simp [program, mark, Machine.run, Machine.normalize, Machine.machineStep,
    Machine.clip]

theorem step_source_lt {p : List Instr} {s t : Config}
    (h : ReductionSource.step p s = some t) : s.pc < p.length := by
  by_cases hp : s.pc < p.length
  · exact hp
  · unfold ReductionSource.step at h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hp)] at h
    cases h

theorem pos_source_lt {p : List Instr} {s t : Config}
    (h : Block.Pos p s t) : s.pc < p.length := by
  induction h with
  | @single s' t' h => exact step_source_lt (s := s') (t := t') h
  | @trans s' t' u' h _ ih => exact ih

theorem pos_run {p : List Instr} {s t : Config}
    (h : Block.Pos p s t) (ht : t.pc ≤ p.length) :
    ∃ k, 0 < k ∧ Machine.run p s k = t := by
  induction h with
  | @single s' t' h =>
    have hs : s'.pc < p.length := step_source_lt (s := s') (t := t') h
    have hs' : s'.pc ≤ p.length := Nat.le_of_lt hs
    refine ⟨1, by decide, ?_⟩
    change Machine.machineStep p (Machine.normalize p s') = t'
    rw [ReductionSource.follows h]
    simp [Machine.normalize, Machine.clip, Nat.min_eq_left ht]
  | @trans s' t' u' h₁ h₂ ih₁ ih₂ =>
    have hm : _ := pos_source_lt h₂
    have hm' : _ := Nat.le_of_lt hm
    obtain ⟨k, hk, ek⟩ := ih₁ hm'
    obtain ⟨i, hi, ei⟩ := ih₂ ht
    refine ⟨k + i, Nat.add_pos_left hk _, ?_⟩
    exact (run_later ek hm' i).trans ei

theorem first {c : Cmd} {s t : Store} (h : Eval c s t) :
    ∃ k, 0 < k ∧ Machine.run (program c) (mark 0 s) k = mark 0 t ∧
      ∀ j, 0 < j → j < k →
        (Machine.run (program c) (mark 0 s) j).pc ≠ 0 := by
  have hpath : Block.Pos (alternate c) (mark 2 s) (mark 0 t) :=
    Assembler.run h (alternate_at c)
  have htarget : (mark 0 t).pc ≤ (alternate c).length := by
    simp [mark, alternate]
  obtain ⟨m, hm, hmend⟩ := pos_run hpath htarget
  have hstart :
      (Machine.run (alternate c) (mark 2 s) 0).pc ≠ 0 := by
    rw [run_zero (by simp [mark, alternate])]
    simp [mark]
  obtain ⟨k, hk, hkend, hbefore⟩ :=
    alternate_first_eq c hstart hmend (by simp [mark])
  have hmark : (mark 2 s).pc ≤ (program c).length := by
    simp [mark, program]
  have htransport (r : Nat) :
      Machine.run (program c) (mark 0 s) (2 + r) =
        Machine.run (program c) (mark 2 s) r := by
    exact run_later (start_prefix c s) hmark r
  have hpc_alt {r : Nat} (hr : r < k) :
      (Machine.run (alternate c) (mark 2 s) r).pc ≠ 0 := by
    by_cases rz : r = 0
    · subst r
      rw [run_zero (by simp [mark, alternate])]
      simp [mark]
    · exact hbefore r (by omega) hr
  have hagree {r : Nat} (hr : r ≤ k) :
      Machine.run (program c) (mark 2 s) r =
        Machine.run (alternate c) (mark 2 s) r := by
    apply runs_agree_before c
    intro j hj
    exact hpc_alt (by omega)
  refine ⟨2 + k, by omega, ?_, ?_⟩
  · rw [htransport, hagree (Nat.le_refl k), hkend]
  · intro j hj hjk hz
    have casesj : j = 1 ∨ 2 ≤ j := by omega
    rcases casesj with rfl | hj2
    · simp [program, mark, Machine.run, Machine.normalize, Machine.machineStep,
        Machine.clip] at hz
    · obtain ⟨r, rfl⟩ : ∃ r, j = 2 + r := ⟨j - 2, by omega⟩
      have hr : r < k := by omega
      have heq :
          Machine.run (program c) (mark 0 s) (2 + r) =
            Machine.run (alternate c) (mark 2 s) r :=
        (htransport r).trans (hagree (Nat.le_of_lt hr))
      apply hpc_alt hr
      rw [← heq]
      exact hz

end FrontierResearch.FirstReturn
