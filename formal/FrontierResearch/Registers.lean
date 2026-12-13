/-! A small prime-exponent store for a future fixed CM2 interpreter.

The ten registers are represented by exponents of the first ten primes.  The
definition is deliberately explicit.  This keeps the later compiler proof
independent of finite-set libraries and makes `prime 0` reduce to `2`.
-/
namespace FrontierResearch.Registers

abbrev Reg := Fin 10
abbrev Store := Reg → Nat

def put (s : Store) (r : Reg) (x : Nat) : Store :=
  fun i => if i = r then x else s i

def prime : Reg → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 11
  | ⟨5, _⟩ => 13
  | ⟨6, _⟩ => 17
  | ⟨7, _⟩ => 19
  | ⟨8, _⟩ => 23
  | ⟨9, _⟩ => 29

def pack (s : Store) : Nat :=
  2 ^ s 0 * (3 ^ s 1 * (5 ^ s 2 * (7 ^ s 3 *
    (11 ^ s 4 * (13 ^ s 5 * (17 ^ s 6 * (19 ^ s 7 *
      (23 ^ s 8 * 29 ^ s 9))))))))

theorem prime_zero : prime (0 : Reg) = 2 := by rfl

theorem prime_pos (r : Reg) : 0 < prime r := by
  have h : ∀ r : Reg, 0 < prime r := by
    intro r
    have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
        r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
        r.val = 8 ∨ r.val = 9 := by omega
    rcases hr with h|h|h|h|h|h|h|h|h|h
    · have he : r = ⟨0, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨1, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨2, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨3, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨4, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨5, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨6, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨7, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨8, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨9, by decide⟩ := Fin.ext h
      subst r
      decide
  exact h r

theorem prime_le (r : Reg) : prime r ≤ 29 := by
  have h : ∀ r : Reg, prime r ≤ 29 := by
    intro r
    have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
        r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
        r.val = 8 ∨ r.val = 9 := by omega
    rcases hr with h|h|h|h|h|h|h|h|h|h
    · have he : r = ⟨0, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨1, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨2, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨3, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨4, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨5, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨6, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨7, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨8, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨9, by decide⟩ := Fin.ext h
      subst r
      decide
  exact h r

theorem prime_gt_one (r : Reg) : 1 < prime r := by
  have h : ∀ r : Reg, 1 < prime r := by
    intro r
    have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
        r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
        r.val = 8 ∨ r.val = 9 := by omega
    rcases hr with h|h|h|h|h|h|h|h|h|h
    · have he : r = ⟨0, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨1, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨2, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨3, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨4, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨5, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨6, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨7, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨8, by decide⟩ := Fin.ext h
      subst r
      decide
    · have he : r = ⟨9, by decide⟩ := Fin.ext h
      subst r
      decide
  exact h r

theorem reg_cases {P : Reg → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) :
    ∀ r, P r := by
  intro r
  have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
      r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨
      r.val = 8 ∨ r.val = 9 := by omega
  rcases hr with h|h|h|h|h|h|h|h|h|h
  · have he : r = ⟨0, by decide⟩ := Fin.ext h
    exact he ▸ h0
  · have he : r = ⟨1, by decide⟩ := Fin.ext h
    exact he ▸ h1
  · have he : r = ⟨2, by decide⟩ := Fin.ext h
    exact he ▸ h2
  · have he : r = ⟨3, by decide⟩ := Fin.ext h
    exact he ▸ h3
  · have he : r = ⟨4, by decide⟩ := Fin.ext h
    exact he ▸ h4
  · have he : r = ⟨5, by decide⟩ := Fin.ext h
    exact he ▸ h5
  · have he : r = ⟨6, by decide⟩ := Fin.ext h
    exact he ▸ h6
  · have he : r = ⟨7, by decide⟩ := Fin.ext h
    exact he ▸ h7
  · have he : r = ⟨8, by decide⟩ := Fin.ext h
    exact he ▸ h8
  · have he : r = ⟨9, by decide⟩ := Fin.ext h
    exact he ▸ h9

theorem prime_mul_nonzero :
    ∀ r : Reg, ∀ a b : Fin 29,
      a.val < prime r → b.val < prime r → a.val ≠ 0 → b.val ≠ 0 →
        (a.val * b.val) % prime r ≠ 0 := by decide

theorem prime_mod_nonzero :
    ∀ r i : Reg, r ≠ i → prime i % prime r ≠ 0 := by decide

theorem pow_mod_nezero {p q : Nat} (hp : 1 < p)
    (hmul : ∀ z : Fin p, z.val ≠ 0 →
      (z.val * (q % p)) % p ≠ 0) :
    ∀ n, q ^ n % p ≠ 0 := by
  intro n
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      exact hmul ⟨q ^ n % p, Nat.mod_lt _ (by omega)⟩ ih

theorem other_pow_mod_nezero (r i : Reg) (h : r ≠ i) :
    ∀ n, prime i ^ n % prime r ≠ 0 := by
  intro n
  induction n with
  | zero =>
      simp [Nat.mod_eq_of_lt (prime_gt_one r)]
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have hp := prime_pos r
      have ha : prime i ^ n % prime r < 29 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) (prime_le r)
      have hb : prime i % prime r < 29 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) (prime_le r)
      exact prime_mul_nonzero r
        ⟨prime i ^ n % prime r, ha⟩ ⟨prime i % prime r, hb⟩
        (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) ih (by
          exact prime_mod_nonzero r i h)

theorem mul_mod_nonzero {r : Reg} {a b : Nat}
    (ha : a % prime r ≠ 0) (hb : b % prime r ≠ 0) :
    (a * b) % prime r ≠ 0 := by
  rw [Nat.mul_mod]
  have hp := prime_pos r
  have ha' : a % prime r < 29 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) (prime_le r)
  have hb' : b % prime r < 29 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) (prime_le r)
  exact prime_mul_nonzero r
    ⟨a % prime r, ha'⟩ ⟨b % prime r, hb'⟩
    (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) ha hb

def rest : Reg → Store → Nat
  | ⟨0, _⟩, s => 3 ^ s 1 * (5 ^ s 2 * (7 ^ s 3 * (11 ^ s 4 *
      (13 ^ s 5 * (17 ^ s 6 * (19 ^ s 7 * (23 ^ s 8 * 29 ^ s 9)))))))
  | ⟨1, _⟩, s => 2 ^ s 0 * (5 ^ s 2 * (7 ^ s 3 * (11 ^ s 4 *
      (13 ^ s 5 * (17 ^ s 6 * (19 ^ s 7 * (23 ^ s 8 * 29 ^ s 9)))))))
  | ⟨2, _⟩, s => 2 ^ s 0 * (3 ^ s 1 * (7 ^ s 3 * (11 ^ s 4 *
      (13 ^ s 5 * (17 ^ s 6 * (19 ^ s 7 * (23 ^ s 8 * 29 ^ s 9)))))))
  | ⟨3, _⟩, s => 2 ^ s 0 * (3 ^ s 1 * (5 ^ s 2 * (11 ^ s 4 *
      (13 ^ s 5 * (17 ^ s 6 * (19 ^ s 7 * (23 ^ s 8 * 29 ^ s 9)))))))
  | ⟨4, _⟩, s => 2 ^ s 0 * (3 ^ s 1 * (5 ^ s 2 * (7 ^ s 3 *
      (13 ^ s 5 * (17 ^ s 6 * (19 ^ s 7 * (23 ^ s 8 * 29 ^ s 9)))))))
  | ⟨5, _⟩, s => 2 ^ s 0 * (3 ^ s 1 * (5 ^ s 2 * (7 ^ s 3 * (11 ^ s 4 *
      (17 ^ s 6 * (19 ^ s 7 * (23 ^ s 8 * 29 ^ s 9)))))))
  | ⟨6, _⟩, s => 2 ^ s 0 * (3 ^ s 1 * (5 ^ s 2 * (7 ^ s 3 * (11 ^ s 4 *
      (13 ^ s 5 * (19 ^ s 7 * (23 ^ s 8 * 29 ^ s 9)))))))
  | ⟨7, _⟩, s => 2 ^ s 0 * (3 ^ s 1 * (5 ^ s 2 * (7 ^ s 3 * (11 ^ s 4 *
      (13 ^ s 5 * (17 ^ s 6 * (23 ^ s 8 * 29 ^ s 9)))))))
  | ⟨8, _⟩, s => 2 ^ s 0 * (3 ^ s 1 * (5 ^ s 2 * (7 ^ s 3 * (11 ^ s 4 *
      (13 ^ s 5 * (17 ^ s 6 * (19 ^ s 7 * 29 ^ s 9)))))))
  | ⟨9, _⟩, s => 2 ^ s 0 * (3 ^ s 1 * (5 ^ s 2 * (7 ^ s 3 * (11 ^ s 4 *
      (13 ^ s 5 * (17 ^ s 6 * (19 ^ s 7 * (23 ^ s 8))))))))

theorem factorization (s : Store) (r : Reg) :
    pack s = prime r ^ s r * rest r s := by
  have h : ∀ r : Reg, pack s = prime r ^ s r * rest r s := by
    apply reg_cases
    all_goals
      simp [pack, rest, prime, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact h r

theorem rest_nonzero (s : Store) (r : Reg) : rest r s % prime r ≠ 0 := by
  have h : ∀ r : Reg, rest r s % prime r ≠ 0 := by
    apply reg_cases
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 0 1 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 0 2 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 0 3 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 0 4 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 0 5 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 0 6 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 0 7 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 0 8 (by decide) _
                    · exact other_pow_mod_nezero 0 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 1 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 1 2 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 1 3 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 1 4 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 1 5 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 1 6 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 1 7 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 1 8 (by decide) _
                    · exact other_pow_mod_nezero 1 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 2 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 2 1 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 2 3 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 2 4 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 2 5 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 2 6 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 2 7 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 2 8 (by decide) _
                    · exact other_pow_mod_nezero 2 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 3 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 3 1 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 3 2 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 3 4 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 3 5 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 3 6 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 3 7 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 3 8 (by decide) _
                    · exact other_pow_mod_nezero 3 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 4 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 4 1 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 4 2 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 4 3 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 4 5 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 4 6 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 4 7 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 4 8 (by decide) _
                    · exact other_pow_mod_nezero 4 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 5 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 5 1 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 5 2 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 5 3 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 5 4 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 5 6 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 5 7 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 5 8 (by decide) _
                    · exact other_pow_mod_nezero 5 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 6 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 6 1 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 6 2 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 6 3 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 6 4 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 6 5 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 6 7 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 6 8 (by decide) _
                    · exact other_pow_mod_nezero 6 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 7 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 7 1 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 7 2 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 7 3 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 7 4 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 7 5 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 7 6 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 7 8 (by decide) _
                    · exact other_pow_mod_nezero 7 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 8 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 8 1 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 8 2 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 8 3 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 8 4 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 8 5 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 8 6 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 8 7 (by decide) _
                    · exact other_pow_mod_nezero 8 9 (by decide) _
    · apply mul_mod_nonzero
      · exact other_pow_mod_nezero 9 0 (by decide) _
      · apply mul_mod_nonzero
        · exact other_pow_mod_nezero 9 1 (by decide) _
        · apply mul_mod_nonzero
          · exact other_pow_mod_nezero 9 2 (by decide) _
          · apply mul_mod_nonzero
            · exact other_pow_mod_nezero 9 3 (by decide) _
            · apply mul_mod_nonzero
              · exact other_pow_mod_nezero 9 4 (by decide) _
              · apply mul_mod_nonzero
                · exact other_pow_mod_nezero 9 5 (by decide) _
                · apply mul_mod_nonzero
                  · exact other_pow_mod_nezero 9 6 (by decide) _
                  · apply mul_mod_nonzero
                    · exact other_pow_mod_nezero 9 7 (by decide) _
                    · exact other_pow_mod_nezero 9 8 (by decide) _
  exact h r

theorem inc (s : Store) (r : Reg) :
    pack (put s r (s r + 1)) = pack s * prime r := by
  have h : ∀ r : Reg,
      pack (put s r (s r + 1)) = pack s * prime r := by
    apply reg_cases
    all_goals
      simp [pack, put, prime, Nat.pow_succ, Nat.mul_assoc,
        Nat.mul_left_comm, Nat.mul_comm]
  exact h r

theorem zero {s : Store} {r : Reg} (e : s r = 0) :
    pack s % prime r ≠ 0 := by
  rw [factorization, e]
  simp only [Nat.pow_zero, Nat.one_mul]
  exact rest_nonzero s r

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
  simp [pack, put, prime]

end FrontierResearch.Registers
