import FrontierResearch.Packed

/-! A computably enumerable equivalence relation is given by a recognizer
of the paired graph. A fair schedule tries one candidate at each stage. -/
namespace FrontierResearch.Ceer
open Machine ReductionSource Hardness Numbering

def accepts (p : List Instr) : Nat → Config → Bool
  | 0, _ => false
  | t+1, s => match step p s with
    | none => true
    | some u => accepts p t u

variable {p : List Instr} {s : Config} {R : Nat → Nat → Prop}

theorem sound {t : Nat} (h : accepts p t s = true) : Terminates p s := by
  induction t generalizing s with
  | zero => cases h
  | succ t ih =>
    rw [accepts] at h
    cases e : step p s with
    | none => exact .done e
    | some u =>
      rw [e] at h
      exact .more e (ih h)

theorem eventual (h : Terminates p s) :
    ∃ N, ∀ t, N ≤ t → accepts p t s = true := by
  induction h with
  | done e =>
    refine ⟨1,fun t ht => ?_⟩
    cases t with
    | zero => omega
    | succ => simp only [accepts,e]
  | more e _ ih =>
    obtain ⟨N,v⟩ := ih
    refine ⟨N+1,fun t ht => ?_⟩
    cases t with
    | zero => omega
    | succ t => simpa only [accepts,e] using v t (by omega)

def trial (p : List Instr) (t x y : Nat) :=
  if accepts p t (unary (pair x y)) then min x y else x

def next (p : List Instr) (t x : Nat) := trial p t x (parts t).1

def advance (p : List Instr) (m : Nat) :=
  pair ((parts m).1+1) (next p (parts m).1 (parts m).2)

def value (p : List Instr) (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => next p t (value p x t)

theorem track (p : List Instr) (x t : Nat) :
    Nat.repeat (advance p) t (pair 0 x) = pair t (value p x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.repeat, ih, advance, parts_pair]; rfl

/-- Enumeration is fair even if the run time is unknown. -/
theorem fair (y N : Nat) : ∃ t, N ≤ t ∧ (parts t).1 = y := by
  refine ⟨pair y N,?_,by rw [parts_pair]⟩
  have := Nat.le_mul_of_pos_left (2*N+1) (Nat.pow_pos (by decide : 0 < 2) (n:=y))
  unfold pair Decoder.cell
  omega

theorem stable (p : List Instr) (x : Nat) :
    ∃ k, ∀ n, k ≤ n → value p x n = value p x k := by
  have down (i j : Nat) (le : i ≤ j) : value p x j ≤ value p x i := by
    induction j with
    | zero =>
      have : i = 0 := by omega
      rw [this]
      exact Nat.le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · exact e ▸ Nat.le_refl _
      have h := ih (by omega)
      rw [value,next,trial]
      split <;> omega
  suffices ∀ m b, value p x b = m → ∃ k, ∀ n, k ≤ n → value p x n = value p x k from
    this _ 0 rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro b e
    by_cases h : ∀ n, b ≤ n → value p x n = value p x b
    · exact ⟨b,h⟩
    apply Classical.byContradiction
    intro bad
    apply h
    intro n hn
    have := down b n hn
    by_cases a : value p x n = value p x b
    · exact a
    exact (bad (ih _ (show value p x n < m by omega) n rfl)).elim

def graph (R : Nat → Nat → Prop) (n : Nat) := R (parts n).1 (parts n).2

def Represents (p : List Instr) (R : Nat → Nat → Prop) :=
  ∀ n, graph R n ↔ Terminates p (unary n)

theorem pair_iff (hp : Represents p R) (x y : Nat) :
    R x y ↔ Terminates p (unary (pair x y)) := by
  simpa only [graph,parts_pair] using hp (pair x y)

theorem belongs (h : Equivalence R) (hp : Represents p R) (x t) : R x (value p x t) := by
  induction t with
  | zero => exact h.refl _
  | succ t ih =>
    rw [value,next,trial]
    split
    · rename_i ok
      have a := (pair_iff hp _ _).mpr (sound ok)
      cases Nat.le_total (value p x t) (parts t).1 with
      | inl e => rwa [Nat.min_eq_left e]
      | inr e => rw [Nat.min_eq_right e]; exact h.trans ih a
    · exact ih

theorem least (hp : Represents p R) {x k y : Nat}
    (stay : ∀ n, k ≤ n → value p x n = value p x k)
    (r : R (value p x k) y) : value p x k ≤ y := by
  obtain ⟨N,e⟩ := eventual ((pair_iff hp _ _).mp r)
  obtain ⟨t,ht,v⟩ := fair y (N+k)
  have a := stay (t+1) (by omega)
  rw [value,next,stay t (by omega),v,trial,if_pos (e t (by omega))] at a
  omega

theorem meeting (h : Equivalence R) (hp : Represents p R) (x y) :
    R x y ↔ ∃ i j, Nat.repeat (advance p) i (pair 0 x) =
                     Nat.repeat (advance p) j (pair 0 y) := by
  have rel (a b) := belongs h hp a b
  constructor
  · intro r
    obtain ⟨k,u⟩ := stable p x
    obtain ⟨l,v⟩ := stable p y
    have r' := h.trans (h.symm (rel x k)) (h.trans r (rel y l))
    have eq := Nat.le_antisymm (least hp u r') (least hp v (h.symm r'))
    exact ⟨k+l,k+l,by rw [track,track,u _ (by omega),v _ (by omega),eq]⟩
  · rintro ⟨i,j,e⟩
    rw [track,track] at e
    have a := congrArg parts e
    rw [parts_pair,parts_pair] at a
    have b : value p x i = value p y j := congrArg Prod.snd a
    exact h.trans (rel x i) (h.symm (b.symm ▸ rel y j))

theorem controls :
    accepts [] 0 (unary 0) = false ∧ accepts [] 1 (unary 0) = true ∧
    accepts [.incA,.decA 0] 10 (unary 0) = false := by decide

end FrontierResearch.Ceer
