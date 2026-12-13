import FrontierResearch.Minsky.Tape
import FrontierResearch.Frame

/-! Decode both the input and the final register. Far blank padding
cannot be observed. Every individual tape cell can be recovered. -/
namespace FrontierResearch.Minsky
open Registers Frame

def bank (t : Tape) : Store :=
  frame t.here.toNat (bits t.left) (bits t.right) 0 0 0 0 0 0 0

theorem pack_bank (t : Tape) : pack (bank t) = encode t := by
  change 2^t.here.toNat * (3^bits t.left * (5^bits t.right * 1)) = _
  rw [Nat.mul_one, ← Nat.mul_assoc]
  rfl

def divisions (d : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | n, fuel+1 => if n % d = 0 then divisions d (n / d) fuel + 1 else 0

def exponent (d n : Nat) := divisions d n n

theorem unpack (r : Reg) (s : Store) : exponent (prime r) (pack s) = s r := by
  have bounded (fuel : Nat) (u : Store) (h : pack u ≤ fuel) :
      divisions (prime r) (pack u) fuel = u r := by
    have pos (v : Store) : 0 < pack v := by
      unfold pack
      dsimp only
      repeat' first | apply Nat.mul_pos | exact Nat.pow_pos (prime_pos _)
    induction fuel generalizing u with
    | zero => have := pos u; omega
    | succ fuel ih =>
      rw [divisions]
      by_cases v : u r = 0
      · rw [if_neg (Registers.zero v),v]
      · have hu := Nat.pos_of_ne_zero v
        obtain ⟨d,q⟩ := decr hu
        have lt := Nat.div_lt_self (pos u) (prime_gt_one r)
        rw [q] at lt
        rw [if_pos d,q,ih _ (by omega)]
        simp [put]
        omega
  exact bounded _ _ (Nat.le_refl _)

theorem recover (t : Tape) :
    exponent 2 (encode t) = t.here.toNat ∧
    exponent 3 (encode t) = bits t.left ∧ exponent 5 (encode t) = bits t.right := by
  rw [← pack_bank]
  exact ⟨unpack 0 (bank t),unpack 1 (bank t),unpack 2 (bank t)⟩

/-- The output convention in §10.4 counts blanks strictly to the right
before the first one. An entirely blank right side has no such output. -/
def Output (a y : Nat) := ∃ r, exponent 5 a = 2^y * (1 + 2*r)

theorem output_iff (t : Tape) (y : Nat) :
    Output (encode t) y ↔ ∃ l, t.right = List.replicate y false ++ true :: l := by
  unfold Output
  rw [(recover t).2.2]
  generalize t.right = w
  induction y generalizing w with
  | zero =>
    cases w with
    | nil => simp [bits]; omega
    | cons b l =>
      cases b
      · simp [bits]
        omega
      · exact ⟨fun _ => ⟨l,rfl⟩, fun _ => ⟨bits l,by rw [Nat.pow_zero,Nat.one_mul]; rfl⟩⟩
  | succ y ih =>
    have twice (r : Nat) : 2^(y+1) * (1+2*r) = 2 * (2^y * (1+2*r)) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^y),Nat.mul_assoc]
    simp only [List.replicate_succ,List.cons_append,twice]
    cases w with
    | nil =>
      have hp (r : Nat) : 0 < 2^y * (1 + 2*r) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      constructor
      · rintro ⟨r,h⟩
        change 0 = _ at h
        have := hp r
        omega
      · rintro ⟨_,h⟩; cases h
    | cons b l =>
      cases b
      · simp only [bits,Bool.toNat_false,Nat.zero_add,List.cons.injEq,true_and,
          Nat.mul_right_inj (by decide : 2 ≠ 0)]
        exact ih l
      · simp only [bits,Bool.toNat_true,List.cons.injEq,Bool.true_eq_false,
          false_and,exists_false,iff_false]
        rintro ⟨r,h⟩
        omega

end FrontierResearch.Minsky
