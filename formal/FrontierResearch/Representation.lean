import FrontierResearch.ReductionOrbit

/-! Representation by an application tree with just one kind of leaf.
No registers, machine instructions or source halting problem occur here. -/
namespace FrontierResearch.Representation
open Heights GateCompiler Head WeakOpen TowerProducts ReductionOrbit Lambda

def High (t : Table) (a : Nat) := ∀ i, limit t ≤ t.orbit a i

def Common (u v : Mix) := ∃ w, Path (closed u) w ∧ Path (closed v) w

/-- Adding back the subtraction shows that the signed affine expression
is exact, even for a negative constant term. -/
theorem arithmetic (t : Table) (n : Nat) (h : limit t ≤ n) :
    let r := t.row (n % 6^t.digits)
    0 < t.step n ∧ t.step n + r.sub = (r.extra+1)*(n/6) + r.add := by
  have room := (reserve h (Nat.le_refl _) _ (Nat.mod_lt n (Nat.pow_pos (by decide)))).1
  dsimp only [Table.step, Row.eval]
  rw [Nat.succ_mul]
  omega

theorem common_iff {t : Table} {a b : Nat} (ha : High t a) (hb : High t b) :
    Common (word t a) (word t b) ↔ Equal (word t a) (word t b) := by
  constructor
  · rintro ⟨_,p,q⟩
    rw [Traces.mixed_iff]
    exact Traces.chain (path p) (Traces.flip (path q))
  · intro h
    obtain ⟨i,j,e⟩ := (orbit_iff ha hb).mp h
    refine ⟨_, advance ha i, ?_⟩
    rw [e]
    exact advance hb j

/-- The very same table determines the pure update, bound and three letters.
Only the first 6^digits rows are consulted. Each orbit must stay above the bound. -/
theorem represent (t : Table) :
    (∀ n, alphabet t (word t n)) ∧
    (∀ n, limit t ≤ n →
      let r := t.row (n % 6^t.digits)
      Path ((compile t).fill W.ap (g n)) (g (t.step n)) ∧
      0 < t.step n ∧ t.step n + r.sub = (r.extra+1)*(n/6) + r.add) ∧
    (∀ a b, High t a → High t b →
      (Common (word t a) (word t b) ↔ Equal (word t a) (word t b)) ∧
      (Equal (word t a) (word t b) ↔ ∃ i j, t.orbit a i = t.orbit b j)) :=
  ⟨word_letters t, fun n h => ⟨compile_ok t n h, arithmetic t n h⟩,
    fun _ _ ha hb => ⟨common_iff ha hb, orbit_iff ha hb⟩⟩

/-- A high starting point need not give a high trajectory. -/
theorem drops : let t : Table := ⟨0, fun _ => ⟨0,0,1⟩⟩
    limit t ≤ 240 ∧ t.step 240 = 39 ∧ ¬ High t 240 := by
  exact ⟨by decide, rfl, fun h => (by decide : ¬ (240:Nat) ≤ 39) (h 1)⟩

/-- The first clock may be strictly ahead of the second. -/
def successor : Table := ⟨1, fun j => ⟨5,j+1,0⟩⟩

theorem count (a i : Nat) : successor.orbit a i = a+i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Table.orbit, ih]
    simp only [Table.step, successor, Row.eval, Nat.pow_one, Nat.sub_zero]
    omega

theorem distinct_times (a : Nat) (h : limit successor ≤ a) :
    Equal (word successor a) (word successor (a+1)) ∧
      ∀ i, successor.orbit a i ≠ successor.orbit (a+1) i := by
  have high (b) (hb : a ≤ b) : High successor b := by
    intro i
    rw [count]
    omega
  rw [orbit_iff (high a (Nat.le_refl a)) (high (a+1) (by omega))]
  exact ⟨⟨1,0,by rw [count, count]⟩, fun i => by rw [count, count]; omega⟩

end FrontierResearch.Representation
