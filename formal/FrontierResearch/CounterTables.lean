import FrontierResearch.Counter
import FrontierResearch.Two
import FrontierResearch.Three

/-! No finite table, even one picked after the inputs are fixed, can
separate the resulting head orbit from the target's weak predecessors. -/
namespace FrontierResearch.CounterTables
open Lambda Counter Counter.Tree

/-- All four leaf states and every entry of the operation are unconstrained. -/
structure Table (n : Nat) where
  t : Fin n
  k : Fin n
  b : Fin n
  p : Fin n
  op : Fin n → Fin n → Fin n

def Table.read (q : Table n) : Tree → Fin n
  | .t => q.t
  | .k => q.k
  | .b => q.b
  | .p => q.p
  | .fork x y => q.op (q.read x) (q.read y)

def left := call h
def right := call v
def stage (i : Nat) := call (iter h i)

inductive Heads : Tree → Tree → Prop where
  | refl (x : Tree) : Heads x x
  | more : Heads x y → Head.Move (Head.closed y.mix) (Head.closed z.mix) → Heads x z

theorem stages (i : Nat) : Heads left (stage i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact ih.more (advance i)

theorem stages_weak (i : Nat) : Goes left (stage i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    apply ih.trans
    exact Origins.Path.step (.two _ _ _) (.refl _)

theorem same_state (q : Table n) (collision : q.read (iter h i) = q.read (iter h j)) :
    q.read (stage (i+2)) = q.read (call (altered i j)) := by
  have e : q.read (iter h (i+1)) = q.read (changed i j) := by
    change q.op (q.op (q.read (iter h i)) (q.read (iter h i))) (q.read (iter h i)) = _
    rw [changed, Table.read, Table.read, ← collision]
  apply congrArg (q.op (q.read root))
  exact congrArg (q.op (q.read (fork (iter h (i+1)) (iter h (i+1))))) e

/-- The same two closed inputs defeat every finite automaton. No assumption
relates the state of a term to that of any of its reducts. -/
theorem inseparable (q : Table n) :
    ¬ Equal left.mix right.mix ∧
    ∃ x y, Heads left x ∧ Goes left x ∧ Goes y right ∧ q.read x = q.read y := by
  obtain ⟨i, j, lt, same⟩ := FiniteBalance.collide (fun m => q.read (iter h (m+1)))
  exact ⟨unequal, _, _, stages _, stages_weak _,
    altered_call (Nat.zero_lt_succ i) (Nat.succ_lt_succ lt), same_state q same⟩

/-- A language containing all head reducts and excluding every equal
predecessor cannot be read by a finite bottom-up table. -/
theorem no_barrier (q : Table n) (bad : Fin n → Prop)
    (start : bad (q.read left))
    (move : ∀ {x y}, bad (q.read x) →
      Head.Move (Head.closed x.mix) (Head.closed y.mix) → bad (q.read y))
    (safe : ∀ x : Tree, Equal x.mix right.mix → ¬ bad (q.read x)) : False := by
  obtain ⟨_, x, y, path, _, goes, same⟩ := inseparable q
  have lift {a d} (steps : Heads a d) (ha : bad (q.read a)) : bad (q.read d) := by
    induction steps with
    | refl => exact ha
    | more _ m ih => exact move ih m
  apply safe y (.path goes.steps)
  rw [← same]
  exact lift path start

theorem no_separator (q : Table n) (accept : Fin n → Prop)
    (yes : ∀ x : Tree, Equal left.mix x.mix → accept (q.read x))
    (no : ∀ y : Tree, Equal y.mix right.mix → ¬ accept (q.read y)) : False := by
  obtain ⟨_, x, y, _, a, b, e⟩ := inseparable q
  exact no y (.path b.steps) (e ▸ yes x (.path a.steps))

/-- Only the column for the fixed right word, restricted to the four
letters, must be read by q. No restriction is placed on open inputs. -/
def Column (q : Table n) (bad : Fin n → Prop) (F : Head.W → Head.W → Prop) :=
  ∀ x : Tree, F (Head.closed x.mix) (Head.closed right.mix) ↔ bad (q.read x)

theorem no_trace_table (q : Table n) (bad : Fin n → Prop)
    (b : Traces.Blocks F) (col : Column q bad F) :
    ¬ F (Head.closed left.mix) (Head.closed right.mix) := by
  intro start
  apply no_barrier q bad ((col left).mp start)
  · exact fun {x y} hx m => (col y).mp (b.first ((col x).mpr hx) m)
  · exact fun x eq hx => b.excludes ((Traces.mixed_iff _ _).mp eq) ((col x).mpr hx)

theorem no_two_table (q : Table n) (bad : Fin n → Prop)
    (b : Two.Blocks N F) (col : Column q bad F) :
    ¬ F (Head.closed left.mix) (Head.closed right.mix) := by
  intro start
  apply no_barrier q bad ((col left).mp start)
  · exact fun {x y} hx m => (col y).mp (b.first ((col x).mpr hx) m)
  · exact fun x eq hx => b.excludes ((Two.mixed_iff _ _).mp eq) ((col x).mpr hx)

/-- Both unrestricted proof systems do have failure witnesses here. -/
theorem witnesses :
    (∃ F, Traces.Blocks F ∧ F (Head.closed left.mix) (Head.closed right.mix)) ∧
    ∃ N F, Two.Blocks N F ∧ F (Head.closed left.mix) (Head.closed right.mix) := by
  refine ⟨?_, (Two.blocked_iff left.mix right.mix).mp unequal⟩
  rw [Traces.blocked_iff, Head.closed_term, Head.closed_term]
  exact unequal

/-- Changing the ready rule to three tests also leaves the obstruction intact. -/
theorem no_three_table (q : Table n) (bad : Fin n → Prop)
    (b : Three.Blocks F) (col : Column q bad F) :
    ¬ F (Head.closed left.mix) (Head.closed right.mix) := by
  intro start
  apply no_barrier q bad ((col left).mp start)
  · exact fun {x y} hx m => (col y).mp (b.first ((col x).mpr hx) m)
  · exact fun x eq hx => b.excludes ((Three.mixed_iff _ _).mp eq) ((col x).mpr hx)

end FrontierResearch.CounterTables
