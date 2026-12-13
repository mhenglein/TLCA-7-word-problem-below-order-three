import FrontierResearch.GateCompiler
import FrontierResearch.TowerForms
import FrontierResearch.Orbit

/-! From two high table orbits to one equation. The necessary direction
uses the full lambda criterion, including arbitrary eta steps. -/
namespace FrontierResearch.ReductionOrbit
open Lambda Head WeakOpen Heights TowerProducts TowerForms

def program (t : Table) : Orbit.Program :=
  ⟨(GateCompiler.compile t).fill Body.fork .y, []⟩

def word (t : Table) (n : Nat) := (program t).input (seed n)

theorem substitute (a : Shape) (f s : W) :
    body f s (a.fill Body.fork .y) = a.fill W.ap s := by
  induction a with
  | x => rfl
  | fork _ _ l r => simp only [Shape.fill, body, l, r]

theorem last (p : Orbit.Program) (s : W) (i : Nat) :
    p.state (i+1) s = p.next (p.state i s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih (p.next s)

theorem simulate {t : Table} {n : Nat} (h : ∀ i, GateCompiler.limit t ≤ t.orbit n i) (i : Nat) :
    Path ((program t).state i (closed (seed n))) (g (t.orbit n i)) := by
  induction i with
  | zero =>
    rw [closed_seed]
    exact .refl _
  | succ i ih =>
    rw [last, Table.orbit]
    unfold Orbit.Program.next
    rw [show (program t).update = (GateCompiler.compile t).fill Body.fork .y from rfl, substitute]
    exact (ih.fill _).trans (GateCompiler.compile_ok _ _ (h i))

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

/-- Arbitrary intermediate lambda terms, and two independent iteration counts. -/
theorem orbit_iff {t : Table} {a b : Nat}
    (ha : ∀ i, GateCompiler.limit t ≤ t.orbit a i) (hb : ∀ j, GateCompiler.limit t ≤ t.orbit b j) :
    Equal (word t a) (word t b) ↔ ∃ i j, t.orbit a i = t.orbit b j := by
  rw [Traces.mixed_iff]
  change J ((program t).call (closed (seed a))) ((program t).call (closed (seed b))) ↔ _
  rw [(program t).empty_iff rfl]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  have l := WeakOpen.path (simulate ha i)
  have r := WeakOpen.path (simulate hb j)
  rw [← heights]
  exact ⟨fun h => Traces.chain (Traces.flip l) (Traces.chain h r),
    fun h => Traces.chain l (Traces.chain h (Traces.flip r))⟩

/-- Every leaf in a word is one of three binary letters with both
formal arguments present. Check variable occurrence in the actual body. -/
def occurs (first : Bool) : Body → Bool
  | .x => first
  | .y => !first
  | .fork l r => occurs first l || occurs first r

def alphabet (t : Table) : Mix → Prop
  | .unary _ => False
  | .binary c => (c = reverseBody ∨ c = sevenBody ∨ c = (program t).code) ∧
      occurs true c = true ∧ occurs false c = true
  | .app l r => alphabet t l ∧ alphabet t r

theorem data_letters (t : Table) (n : Nat) : alphabet t (seed n) := by
  have rev : alphabet t (.binary reverseBody) := ⟨.inl rfl, rfl, rfl⟩
  induction n with
  | zero => exact ⟨⟨.inr (.inl rfl), rfl, rfl⟩, rev⟩
  | succ n ih => exact ⟨rev, ih⟩

theorem word_letters (t : Table) (n : Nat) : alphabet t (word t n) := by
  have uses (a : Shape) : occurs false (a.fill Body.fork .y) = true := by
    induction a with
    | x => rfl
    | fork _ _ l _ => simp only [Shape.fill, occurs, l, Bool.true_or]
  have p : alphabet t (.binary (program t).code) :=
    ⟨.inr (.inr rfl), rfl, uses (GateCompiler.compile t)⟩
  exact ⟨⟨p,p⟩, data_letters t n⟩

end FrontierResearch.ReductionOrbit
