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

end FrontierResearch.Registers
