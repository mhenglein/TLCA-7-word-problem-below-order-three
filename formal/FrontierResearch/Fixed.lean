import FrontierResearch.Drain
import FrontierResearch.Reduction

/-! The program alone fixes all letters and the right hand side.
A positive instance reaches that literal word by forward weak steps.
The converse holds even for unrestricted lambda conversion. -/
namespace FrontierResearch.Fixed
open Head Lambda Heights WeakOpen TowerProducts ReductionOrbit Machine Drain ReductionSource

/-- The weak path keeps the same recursive head, including at time zero. -/
theorem advance {t : Table} {a : Nat} (h : ∀ i, GateCompiler.limit t ≤ t.orbit a i) (i : Nat) :
    Path (closed (word t a)) (closed (word t (t.orbit a i))) := by
  let p := program t
  have go (j : Nat) : Path (p.call (closed (seed a)))
      (p.call (p.state j (closed (seed a)))) := by
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      rw [last]
      exact ih.trans (.step (.two p.code p.atom _) (.refl _))
  change Path _ (p.call (closed (seed _)))
  rw [closed_seed]
  exact (go i).trans ((simulate h i).right p.root)

/-- When the right orbit is stationary the second clock disappears. -/
theorem stationary {t : Table} {a b : Nat}
    (ha : ∀ i, GateCompiler.limit t ≤ t.orbit a i)
    (hb : GateCompiler.limit t ≤ b) (fix : t.step b = b) :
    Equal (word t a) (word t b) ↔ ∃ i, t.orbit a i = b := by
  have stay (j) : t.orbit b j = b := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Table.orbit, ih, fix]
  rw [orbit_iff ha (fun j => (stay j).symm ▸ hb)]
  exact ⟨fun ⟨i,j,h⟩ => ⟨i,h.trans (stay j)⟩, fun ⟨i,h⟩ => ⟨i,0,h⟩⟩

def goal (p : List Instr) (cap : Nat) := encode (clean p) cap ⟨finish p, false⟩

def input (p : List Instr) (cap : Nat) (s : Config) :=
  start (clean p) (normalize p s) cap

theorem stays (p : List Instr) (cap : Nat) :
    (table (clean p)).step (goal p cap) = goal p cap := by
  unfold goal
  rw [step_encoded _ _ _ (Nat.le_refl _)]
  simp [eStep, finish]

theorem hit_iff (p : List Instr) (cap : Nat) (s : Config) :
    (∃ i, (table (clean p)).orbit (input p cap s) i = goal p cap) ↔ Terminates p s := by
  let d := clean p
  let u := normalize p s
  let x : EConfig := ⟨normalize d u, false⟩
  have track (i) : (table d).orbit (input p cap s) i = encode d cap (eRun d x i) :=
    orbit_start d u cap false i
  constructor
  · rintro ⟨i,hi⟩
    have addr := encoded_pc_residue d cap (eRun d x i)
      (eRun_pc_le d x (normalize_pc_le d u) i)
    rw [← track i, hi, goal, encoded_pc_residue _ _ _ (Nat.le_refl _)] at addr
    apply reflect
    apply (halts_iff d u).mp
    exact ⟨i, (eRun_cfg d u false i).symm ▸ addr.symm⟩
  · intro h
    obtain ⟨i,hi⟩ := reaches h
    have atEnd : (eRun d x i).cfg = finish p := (eRun_cfg d u false i).trans hi
    refine ⟨i+1, (track _).trans ?_⟩
    rw [eRun, eStep, atEnd, if_pos (show (finish p).pc = d.length from rfl)]
    rfl

/-- The offset is independent of the input. Below we instantiate it by the
compiler limit. Any other proved sufficient offset works too. -/
def Safe (p : List Instr) (cap : Nat) :=
  ∀ x, GateCompiler.limit (table (clean p)) ≤ encode (clean p) cap x

theorem safe (p : List Instr) : Safe p (GateCompiler.limit (table (clean p))) :=
  fun x => encode_ge_cap _ _ x

theorem enough {p cap} (h : Safe p cap) (s : Config) (b : Bool) (i) :
    GateCompiler.limit (table (clean p)) ≤
      (table (clean p)).orbit (input p cap s + b.toNat) i := by
  rw [input, orbit_start]
  exact h _

def W (p : List Instr) := word (table (clean p))

theorem letters (p : List Instr) (n) : alphabet (table (clean p)) (W p n) := word_letters _ _

theorem fixed_iff {p cap} (h : Safe p cap) (s : Config) :
    Equal (W p (input p cap s)) (W p (goal p cap)) ↔ Terminates p s :=
  (stationary (enough h s false) (h _) (stays p cap)).trans (hit_iff p cap s)

theorem forward_iff {p cap} (h : Safe p cap) (s : Config) :
    Path (closed (W p (input p cap s))) (closed (W p (goal p cap))) ↔ Terminates p s := by
  constructor
  · exact fun q => (fixed_iff h s).mp ((Traces.mixed_iff _ _).mpr (Separate.path q))
  · intro e
    obtain ⟨i,hi⟩ := (hit_iff p cap s).mpr e
    rw [← hi]
    exact advance (enough h s false) i

theorem adjacent_iff {p cap} (h : Safe p cap) (s : Config) :
    Equal (W p (input p cap s)) (W p (input p cap s + 1)) ↔ Terminates p s :=
  (orbit_iff (enough h s false) (enough h s true)).trans
    ((meets_iff _ _ cap).trans ((halts_iff _ _).trans (clean_iff p s)))

def N (p : List Instr) := GateCompiler.limit (table (clean p))

/-- No premises on the source program, addresses or counters. -/
theorem reduction (p : List Instr) (s : Config) :
    let n := input p (N p) s
    let z := goal p (N p)
    (Equal (W p n) (W p z) ↔ Terminates p s) ∧
    (Path (closed (W p n)) (closed (W p z)) ↔ Terminates p s) ∧
    (Equal (W p n) (W p (n+1)) ↔ Terminates p s) :=
  ⟨fixed_iff (safe p) s, forward_iff (safe p) s, adjacent_iff (safe p) s⟩

theorem overshoot :
    let p := [Instr.incA, .decB 8]
    Path (closed (W p (input p (N p) ⟨1,4,1⟩))) (closed (W p (goal p (N p)))) :=
  (forward_iff (safe _) _).mpr beyond_end

theorem initially_missing :
    Equal (W [] (input [] (N []) ⟨7,4,1⟩)) (W [] (goal [] (N []))) :=
  (fixed_iff (safe _) _).mpr missing_at_start

theorem divergent :
    let p := [Instr.incA, .decA 0]
    ¬ Equal (W p (input p (N p) ⟨0,0,0⟩)) (W p (goal p (N p))) :=
  fun e => looping_example ((fixed_iff (safe _) _).mp e)

end FrontierResearch.Fixed
