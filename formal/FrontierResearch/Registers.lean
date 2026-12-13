/-! Ten virtual counters fit in one physical counter. Pairwise coprimality
is enough. No factorization theorem is needed. -/
namespace FrontierResearch.Registers

abbrev Reg := Fin 10
abbrev Store := Reg → Nat

-- Keep the numeral instances used by executable code independent of propext.
scoped instance : NeZero 10 := ⟨fun h => by cases h⟩

def put (s : Store) (r : Reg) (x : Nat) : Store :=
  fun i => if i = r then x else s i

def prime (r : Reg) : Nat := match r.val with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | _ => 29

def pack (s : Store) : Nat :=
  let w := fun i => prime i ^ s i
  w 0 * (w 1 * (w 2 * (w 3 * (w 4 * (w 5 * (w 6 * (w 7 * (w 8 * w 9))))))))

theorem prime_zero : prime 0 = 2 := rfl

theorem prime_gt_one : ∀ r : Reg, 1 < prime r := by decide

theorem prime_pos (r : Reg) : 0 < prime r := Nat.lt_trans (by decide) (prime_gt_one r)

theorem coprime : ∀ i j : Reg, i ≠ j → (prime i).gcd (prime j) = 1 := by decide

theorem inc (s : Store) (r : Reg) :
    pack (put s r (s r + 1)) = pack s * prime r := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
      r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
    simp only [Fin.ext_iff]
    omega
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [pack, put, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem zero {s : Store} {r : Reg} (e : s r = 0) :
    pack s % prime r ≠ 0 := by
  have each (j : Reg) : (prime r).gcd (prime j ^ s j) = 1 := by
    by_cases h : r = j
    · subst j
      simp [e]
    · exact Nat.gcd_pow_right_of_gcd_eq_one (coprime r j h)
  have all : (prime r).gcd (pack s) = 1 := by
    unfold pack
    dsimp only
    repeat rw [Nat.gcd_mul_right_right_of_gcd_eq_one (each _)]
    exact each 9
  intro h
  rw [Nat.gcd_eq_left_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h)] at all
  exact (Nat.ne_of_gt (prime_gt_one r)) all

theorem decr {s : Store} {r : Reg} (e : 0 < s r) :
    pack s % prime r = 0 ∧
      pack s / prime r = pack (put s r (s r - 1)) := by
  let u := put s r (s r - 1)
  have hu : put u r (u r + 1) = s := by
    funext i
    by_cases hi : i = r
    · simp [u, put, hi]
      omega
    · simp [u, put, hi]
  have hi := inc u r
  rw [hu] at hi
  have hd : prime r ∣ pack s := by
    refine ⟨pack u, ?_⟩
    rw [hi]
    exact Nat.mul_comm _ _
  constructor
  · exact Nat.mod_eq_zero_of_dvd hd
  · calc
      pack s / prime r = (prime r * pack u) / prime r := by
        rw [hi]
        exact congrArg (fun x => x / prime r) (Nat.mul_comm _ _)
      _ = pack u := Nat.mul_div_cancel_left _ (prime_pos r)

theorem initial (n : Nat) :
    pack (put (fun _ => 0) 0 n) = 2 ^ n := by
  simp [pack, put, prime_zero]

end FrontierResearch.Registers
