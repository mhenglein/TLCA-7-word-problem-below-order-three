import FrontierResearch.Reflection
import FrontierResearch.PairSwitch
import FrontierResearch.ReductionOrbit

/-! Words over exactly the two binary bodies and separation of the data.
The constant 100 is part of the fixed input context. -/
namespace FrontierResearch.PairOrbit
open Lambda Head WeakOpen Heights Dual PairSwitch Traces
open TowerProducts (T reverseBody turn)
open ReductionOrbit (occurs)

def seed (m : Body) : Nat → Mix
  | 0 => .app (.binary (letter m)) (.binary reverseBody)
  | i+1 => .app (.binary reverseBody) (seed m i)

def word (m : Body) (n : Nat) : Mix :=
  .app (.app (.binary (letter m)) (.binary (letter m))) (seed m (n+100))

def alphabet (m : Body) : Mix → Prop
  | .unary _ => False
  | .binary c => (c = reverseBody ∨ c = letter m) ∧
      occurs true c = true ∧ occurs false c = true
  | .app l r => alphabet m l ∧ alphabet m r

theorem different (m : Body) : reverseBody ≠ letter m := by
  intro h
  cases h

theorem letters (m : Body) (n : Nat) : alphabet m (word m n) := by
  have rev : alphabet m (.binary reverseBody) := ⟨.inl rfl,rfl,rfl⟩
  have both : alphabet m (.binary (letter m)) := by
    refine ⟨.inr rfl,rfl,?_⟩
    simp only [letter,TowerProducts.nest,switch,wire,occurs,Bool.false_or,Bool.not_false,Bool.or_true,
      Bool.true_or]
  have data (i : Nat) : alphabet m (seed m i) := by
    induction i with
    | zero => exact ⟨both,rev⟩
    | succ i ih => exact ⟨rev,ih⟩
  exact ⟨⟨both,both⟩,data _⟩

theorem closed_seed (m : Body) (n : Nat) : closed (seed m n) = g m n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (W.ap T) ih

theorem distinct (m : Body) (x : W) : ¬ J (G m) (.ap T x) := by
  intro h
  have q := J.split (J.split h (.var 0)) (.var 1)
  have l := ((unfoldG m (.var 0)).left (.var 1)).trans (turn _ _)
  have r := (turn x (.var 0)).left (.var 1)
  exact TowerForms.heads (chain (Traces.flip (path l)) (chain q (path r)))

theorem heights (m : Body) (i j : Nat) : J (g m i) (g m j) ↔ i = j := by
  refine ⟨?_, by rintro rfl; exact same _⟩
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact fun _ => rfl
    | succ j => exact fun h => (distinct m (g m j) h).elim
  | succ i ih =>
    cases j with
    | zero => exact fun h => (distinct m (g m i) (Traces.flip h)).elim
    | succ j => exact fun h => congrArg Nat.succ (ih j (TowerForms.cancelT h))

variable {m : Body} {tab : Table} {a b : Nat}

def High (tab : Table) (a : Nat) := ∀ i, GateCompiler.limit tab ≤ tab.orbit a i

theorem word_eq (m : Body) (a : Nat) :
    closed (word m a) = Wrapped.call (switch m) (g m (a+100)) := by
  unfold word
  rw [closed,closed_seed]
  rfl

theorem trajectory (e : Codes m tab) (ha : High tab a) (i : Nat) :
    Path (Wrapped.iter (switch m) i (g m (a+100))) (g m (tab.orbit a i+100)) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    exact ((Path.refl (X m)).body ih (switch m)).trans (update e (ha i))

theorem compareStates (e : Codes m tab) (ha : High tab a) (hb : High tab b) (i j : Nat) :
    J (Wrapped.iter (switch m) i (g m (a+100))) (Wrapped.iter (switch m) j (g m (b+100)))
      ↔ tab.orbit a i = tab.orbit b j := by
  have l := path (trajectory e ha i)
  have r := path (trajectory e hb j)
  constructor
  · intro q
    exact Nat.add_right_cancel ((heights m _ _).mp (chain (Traces.flip l) (chain q r)))
  · intro q
    rw [q] at l
    exact chain l (Traces.flip r)

/-- Equal clocks suffice. This implication needs no reflection theorem. -/
theorem sufficient (e : Codes m tab) (ha : High tab a) (hb : High tab b)
    (h : ∃ i, tab.orbit a i = tab.orbit b i) : Equal (word m a) (word m b) := by
  obtain ⟨i,eq⟩ := h
  rw [mixed_iff,word_eq,word_eq]
  exact Wrapped.synchronized ((compareStates e ha hb i i).mpr eq)

theorem necessary (e : Codes m tab) (ha : High tab a) (hb : High tab b)
    (h : Equal (word m a) (word m b)) : ∃ i j, tab.orbit a i = tab.orbit b j := by
  rw [mixed_iff,word_eq,word_eq] at h
  obtain ⟨i,j,p⟩ := Reflection.reflection h
  exact ⟨i,j,(compareStates e ha hb i j).mp p⟩

end FrontierResearch.PairOrbit
