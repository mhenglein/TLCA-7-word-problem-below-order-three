import FrontierResearch.Interpreter

/-! A bijection packs an arbitrary program number and its unary input. -/
namespace FrontierResearch.Numbering
open Decoder Machine Interpreter

def pair (e x : Nat) := cell e x - 1

def parts (m : Nat) : Nat × Nat :=
  if m % 2 = 0 then (0,m/2)
  else
    let u := parts (m/2)
    (u.1+1,u.2)
termination_by m
decreasing_by omega

theorem twice (e x : Nat) : cell (e+1) x = 2*cell e x := by
  simp [cell, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

theorem pos (e x : Nat) : 0 < cell e x :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.zero_lt_succ _)

theorem restore (m : Nat) : cell (parts m).1 (parts m).2 = m+1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [parts]
    split
    · simp only [cell, Nat.pow_zero, Nat.one_mul]
      omega
    · have h := ih (m/2) (by omega)
      dsimp only
      rw [twice, h]
      omega

theorem parts_pair (e x : Nat) : parts (pair e x) = (e,x) := by
  induction e with
  | zero =>
    have h : pair 0 x = 2*x := by simp [pair,cell]
    rw [h,parts,if_pos (by omega)]
    congr 1
    omega
  | succ e ih =>
    have p := pos e x
    have a : pair (e+1) x = 2*pair e x+1 := by
      unfold pair
      rw [twice]
      omega
    rw [a,parts,if_neg (by omega),show (2*pair e x+1)/2 = pair e x by omega,ih]

theorem instruction (n : Nat) : ∃ x : Instr, opcode x = n := by
  cases n with
  | zero => exact ⟨.incA,rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨.incB,rfl⟩
    | succ n =>
      by_cases e : n%2 = 0
      · exact ⟨.decA (n/2),by rw [opcode]; omega⟩
      · exact ⟨.decB (n/2),by rw [opcode]; omega⟩

theorem surjective (e : Nat) : ∃ p : List Instr, Interpreter.code p = e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => exact ⟨[],rfl⟩
    | succ m =>
      have h := restore m
      have lt : (parts m).2 < m+1 := by
        rw [← h]
        exact Nat.lt_of_lt_of_le (by omega : (parts m).2 < 2*(parts m).2+1)
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
      obtain ⟨p,q⟩ := ih _ lt
      obtain ⟨x,l⟩ := instruction (parts m).1
      exact ⟨x::p, by rw [Interpreter.code,l,q,h]⟩

theorem small : pair 0 0 = 0 ∧ pair 1 0 = 1 ∧ pair 0 1 = 2 := by decide

end FrontierResearch.Numbering
