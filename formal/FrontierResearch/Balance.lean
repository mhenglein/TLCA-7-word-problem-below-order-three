import FrontierResearch.ChurchRosser

/-! βη equality on pairs of right-associated reversal stacks, with a
divergent product at zero. All conversions use the full untyped syntax. -/
namespace FrontierResearch.Balance
open Lambda Mix Tm ChurchRosser

def T := binary (.fork .y .x)
def P := binary (.fork (.fork .x (.fork .y .y)) .x)

/-- n copies of T above a tail. -/
def tower (a : Mix) : Nat → Mix
  | 0 => a
  | n+1 => app T (tower a n)

def input (i j : Nat) := app (tower P i) (tower P j)
def residual (i j : Nat) := if i ≤ j then j-i else i-j-1
def core (n : Nat) := (app P (tower P n)).term
def Normal (t : Tm) := ∀ u, ¬ Step t u
def Normalizes (s : Mix) := ∃ t, Steps s.term t ∧ Normal t

private theorem reverse (a b : Tm) :
    Steps (ap (ap T.term a) b) (ap b a) := by
  refine .more (.left (.beta _ _)) (.more (.beta _ _) ?_)
  change Steps (ap b (subst 0 b (lift 0 a))) _
  rw [Substitution.cancel]
  exact .refl _

/-- Each two steps of the combinator rules remove one T on each side. -/
theorem cancel_towers (i j : Nat) : Steps (input i j).term (core (residual i j)) := by
  induction i generalizing j with
  | zero =>
    simp only [residual, Nat.zero_le, if_true, Nat.sub_zero]
    exact .refl _
  | succ i ih =>
    cases j with
    | zero =>
      rw [show residual (i+1) 0 = i by unfold residual; split <;> omega]
      exact reverse _ _
    | succ j =>
      rw [show residual (i+1) (j+1) = residual i j by unfold residual; split <;> split <;> omega]
      exact (reverse _ _).trans ((reverse _ _).trans (ih j))

private def zz := ap (var 0) (var 0)
private def wrap (s : Tm) := lam (ap (ap zz s) zz)

private theorem unfold_zero : Steps (core 0) (wrap (core 0)) :=
  .more (.beta _ _) (.more (.under (.left (.beta _ _)))
    (.more (.under (.beta _ _)) (.refl _)))

private theorem wrap_step (h : Step (wrap s) t) :
    ∃ r, t = wrap r ∧ Step s r := by
  unfold wrap at h
  generalize e : ap zz s = f at h
  cases h with
  | under h =>
    subst f
    unfold zz at h
    cases h with
    | left h =>
      cases h with
      | left h => cases h <;> rename_i h <;> cases h
      | right h => exact ⟨_, rfl, h⟩
    | right h => cases h <;> rename_i h <;> cases h

private theorem wrap_path (h : Steps (wrap s) t) :
    ∃ r, t = wrap r ∧ Steps s r := by
  generalize e : wrap s = a at h
  induction h generalizing s with
  | refl => exact ⟨_, e.symm, .refl _⟩
  | more m _ ih =>
    subst_vars
    obtain ⟨r, er, g⟩ := wrap_step m
    obtain ⟨u, eu, p⟩ := ih er.symm
    exact ⟨_, eu, .more g p⟩

private theorem fixed (h : Normal s) (p : Steps s t) : s = t := by
  cases p with
  | refl => rfl
  | more m => exact (h _ m).elim

/-- In a purported normal form, the same computation would have a
strictly smaller normal form. This uses confluence, not a strategy. -/
theorem zero_diverges (p : Steps (core 0) u) (h : Normal u) : False := by
  induction u using (measure weight).wf.induction with
  | h u ih =>
    obtain ⟨v, l, r⟩ := confluence p unfold_zero
    cases fixed h l
    obtain ⟨t, rfl, path⟩ := wrap_path r
    have nt : Normal t := fun _ m => h _ (.under (.left (.right m)))
    exact ih t (by change weight t < weight (wrap t); simp [wrap, weight]; omega) path nt

/-- The normal forms of the individual stacks. -/
def chain : Nat → Tm
  | 0 => P.term
  | n+1 => lam (ap (var 0) (chain n))

def result (n : Nat) := lam (ap (ap zz (chain n)) (chain (n+1)))

private theorem tower_closed (n : Nat) : lift 0 (tower P n).term = (tower P n).term := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ap T.term (lift 0 (tower P n).term) = _
    rw [ih]
    rfl

theorem stack_form (n : Nat) : Steps (tower P n).term (chain n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    refine .more (.beta _ _) ?_
    change Steps (lam (ap (var 0) (lift 0 (tower P n).term))) _
    rw [tower_closed]
    exact under_steps ((Steps.refl _).app ih)

theorem positive_form (n : Nat) : Steps (core (n+1)) (result n) := by
  refine .more (.beta _ _) ?_
  change Steps (lam (ap (ap (lift 0 (tower P (n+1)).term) zz)
    (lift 0 (tower P (n+1)).term))) _
  rw [tower_closed]
  apply under_steps
  exact ((reverse _ _).trans ((Steps.refl _).app (stack_form n))).app (stack_form (n+1))

private theorem chain_lam (n : Nat) : ∃ t, chain n = lam t := by
  cases n <;> exact ⟨_, rfl⟩

private theorem p_normal : Normal P.term := by
  intro t h
  change Step (lam (lam (ap (ap (var 1) (ap (var 0) (var 0))) (var 1)))) t at h
  cases h with
  | under h =>
    generalize e : ap (var 1) (ap (var 0) (var 0)) = f at h
    cases h with
    | under h =>
      subst f
      repeat (first | cases h <;> rename_i h | contradiction)

private theorem chain_normal (n : Nat) : Normal (chain n) := by
  induction n with
  | zero => exact p_normal
  | succ n ih =>
    intro t h
    obtain ⟨r, e⟩ := chain_lam n
    rw [chain, e] at h
    generalize eq : var 0 = f at h
    cases h with
    | under h =>
      subst f
      cases h with
      | left h => cases h
      | right h => rw [e] at ih; exact ih _ h

theorem result_normal (n : Nat) : Normal (result n) := by
  intro t h
  unfold result at h
  rw [chain] at h
  generalize e : ap zz (chain n) = f at h
  cases h with
  | under h =>
    subst f
    cases h with
    | right h => exact chain_normal (n+1) _ h
    | left h =>
      cases h with
      | right h => exact chain_normal n _ h
      | left h => cases h <;> rename_i h <;> cases h

private theorem chain_inj (h : chain i = chain j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> cases h; rfl
  | succ i ih =>
    cases j with
    | zero => cases h
    | succ j => exact congrArg Nat.succ (ih (Tm.ap.inj (Tm.lam.inj h)).2)

theorem result_inj (h : result i = result j) : i = j :=
  chain_inj (Tm.ap.inj (Tm.ap.inj (Tm.lam.inj h)).1).2

private theorem core_inj (c : Convert (core i) (core j)) : i = j := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have eq := c.trans (.path (positive_form j))
      obtain ⟨_, left, right⟩ := (convert_iff_join _ _).mp eq
      cases fixed (result_normal j) right
      exact (zero_diverges left (result_normal j)).elim
  | succ i =>
    cases j with
    | zero =>
      have eq := c.symm.trans (.path (positive_form i))
      obtain ⟨_, left, right⟩ := (convert_iff_join _ _).mp eq
      cases fixed (result_normal i) right
      exact (zero_diverges left (result_normal i)).elim
    | succ j =>
      have eq := (Convert.path (positive_form i)).symm.trans (c.trans (.path (positive_form j)))
      obtain ⟨_, left, right⟩ := (convert_iff_join _ _).mp eq
      exact congrArg Nat.succ (result_inj ((fixed (result_normal i) left).trans
        (fixed (result_normal j) right).symm))

/-- A test for all four independently given exponents. -/
theorem equal_iff (i j k l : Nat) :
    Equal (input i j) (input k l) ↔ residual i j = residual k l := by
  constructor
  · intro h
    exact core_inj ((Convert.path (cancel_towers i j)).symm.trans
      (h.trans (.path (cancel_towers k l))))
  · intro h
    apply Join.convert
    exact ⟨_, cancel_towers i j, h.symm ▸ cancel_towers k l⟩

def equal (i j k l : Nat) : Bool := decide (residual i j = residual k l)

theorem decide_iff (i j k l : Nat) :
    equal i j k l = true ↔ Equal (input i j) (input k l) := by
  rw [equal_iff, equal, decide_eq_true_eq]

theorem target_iff (i j : Nat) :
    Equal (input i j) (app P P) ↔ i = j ∨ i = j+1 := by
  change Equal (input i j) (input 0 0) ↔ _
  rw [equal_iff, show residual 0 0 = 0 by rfl]
  unfold residual
  split <;> omega

theorem normalizes_iff (i j : Nat) :
    Normalizes (input i j) ↔ residual i j ≠ 0 := by
  have p := cancel_towers i j
  constructor
  · rintro ⟨t, q, ht⟩ e
    rw [e] at p
    obtain ⟨_, l, r⟩ := confluence q p
    cases fixed ht l
    exact zero_diverges r ht
  · intro h
    generalize e : residual i j = m at p h
    cases m with
    | zero => exact (h rfl).elim
    | succ n => exact ⟨_, p.trans (positive_form n), result_normal n⟩

theorem adjacent : Equal (input 13 12) (input 7 7) ∧ ¬ Normalizes (input 13 12) := by
  rw [equal_iff, normalizes_iff]
  decide

theorem different : ¬ Equal (input 11 12) (input 12 12) := by
  rw [equal_iff]
  decide

theorem opposite : Equal (input 5 9) (input 8 3) ∧ Normalizes (input 5 9) := by
  rw [equal_iff, normalizes_iff]
  decide

end FrontierResearch.Balance
