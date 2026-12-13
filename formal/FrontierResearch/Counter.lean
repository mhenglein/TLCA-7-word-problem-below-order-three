import FrontierResearch.FiniteBalance
import FrontierResearch.Orbit

/-! A fixed pair of unequal closed words. The four letters have order two.
Literal copies of an iterate must be distinguished from its weak reduct. -/
namespace FrontierResearch.Counter
open Lambda Origins Head ChurchRosser

inductive Tree where
  | t | k | b | p
  | fork (f x : Tree)
  deriving DecidableEq

open Tree

def program : Orbit.Program := ⟨.fork (.fork .y .y) .y, []⟩

def Tree.mix : Tree → Mix
  | t => Balance.T
  | k => Lambda.K
  | b => .binary (.fork (.fork .y .x) .x)
  | p => .binary (.fork (.fork .x .x) (.fork (.fork .y .y) .y))
  | fork a d => .app a.mix d.mix

def Tree.term (a : Tree) := a.mix.term
def c := fork k t
def h := fork b c
def v := fork t t
def root := fork p p
def call := fork root
def next (a : Tree) := fork (fork a a) a

def iter (a : Tree) : Nat → Tree
  | 0 => a
  | n+1 => next (iter a n)

def g : Nat → Tree
  | 0 => h
  | n+1 => fork t (g n)

/-- Use the original weak rules for every directed path. -/
def Goes (a d : Tree) := Origins.Path a.mix d.mix

private theorem concat (l : Origins.Path a d) (r : Origins.Path d u) :
    Origins.Path a u := by
  induction l with
  | refl => exact r
  | step s _ ih => exact .step s (ih r)

private theorem on_left (l : Origins.Path a d) (u) :
    Origins.Path (.app a u) (.app d u) := by
  induction l with
  | refl => exact .refl _
  | step s _ ih => exact .step (.left s) ih

theorem Goes.refl (a : Tree) : Goes a a := Origins.Path.refl _
theorem Goes.trans (l : Goes a d) (r : Goes d u) : Goes a u := concat l r

theorem Goes.ap (l : Goes a d) (r : Goes x y) :
    Goes (fork a x) (fork d y) :=
  concat (on_left l _) (Origins.Path.right r _)

private theorem turn (a d : Tree) : Goes (fork (fork t a) d) (fork d a) :=
  Origins.Path.step (.two _ _ _) (.refl _)

private theorem drop (a : Tree) : Goes (fork c a) t :=
  Origins.Path.step (.two _ _ _) (.refl _)

private theorem act (a : Tree) : Goes (fork h a) (fork (fork a c) c) :=
  Origins.Path.step (.two _ _ _) (.refl _)

theorem seed : Goes (fork h h) t :=
  (act h).trans (((act c).ap (.refl c)).trans
    ((((drop c).ap (.refl c)).ap (.refl c)).trans ((turn c c).trans (drop c))))

private theorem cancel_pair (a d : Tree) :
    Goes (fork (fork t a) (fork t d)) (fork a d) :=
  (turn _ _).trans (turn _ _)

theorem diagonal (n : Nat) : Goes (fork (g n) (g n)) t := by
  induction n with
  | zero => exact seed
  | succ n ih => exact (cancel_pair (g n) (g n)).trans ih

/-- The other answer used in the change of a single copy. -/
theorem off_diagonal (lt : i < j) : Goes (fork (g i) (g j)) (fork t c) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      refine (act (g (j+1))).trans ?_
      exact (((turn (g j) c).trans (drop _)).ap (.refl c))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact (cancel_pair (g i) (g j)).trans (ih (by omega))

theorem growing (n : Nat) : Goes (iter h n) (g n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact ((ih.ap ih).trans (diagonal n)).ap ih

theorem stationary (n : Nat) : Goes (iter v n) v := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact (((ih.ap ih).trans (cancel_pair t t)).ap ih).trans (cancel_pair t t)

private theorem from_weak (m : Origins.Weak a d) : Steps a.term d.term := by
  induction m with
  | one s x =>
    have e : (s.fill Mix.app x).term = (s.fill W.ap (Head.closed x)).term := by
      induction s with
      | x => exact (closed_term _).symm
      | fork _ _ l r => simp only [Shape.fill, Mix.term, W.term, l, r]
    rw [e, ← closed_term (.app _ _)]
    exact (Move.one s (Head.closed x)).steps
  | two s x y =>
    have e : (BodySub x y s).term = (body (Head.closed x) (Head.closed y) s).term := by
      induction s with
      | x | y => exact (closed_term _).symm
      | fork _ _ l r => simp only [BodySub, body, Mix.term, W.term, l, r]
    rw [e, ← closed_term (.app _ _)]
    exact (Move.two s (Head.closed x) (Head.closed y)).steps
  | left _ ih => exact ih.app (.refl _)
  | right _ ih => exact (Steps.refl _).app ih

private theorem from_path (m : Origins.Path a d) : Steps a.term d.term := by
  induction m with
  | refl => exact .refl _
  | step s _ ih => exact (from_weak s).trans ih

theorem Goes.steps (m : Goes a d) : Steps a.term d.term := from_path m

open Tm

def cForm := lam t.term
def hForm := lam (ap (ap (var 0) cForm) cForm)
def vForm := lam (ap (var 0) t.term)
def gForm : Nat → Tm
  | 0 => hForm
  | n+1 => lam (ap (var 0) (gForm n))

private theorem c_path : Steps c.term cForm := .more (.beta _ _) (.refl _)
private theorem v_path : Steps v.term vForm := .more (.beta _ _) (.refl _)

private theorem g_closed (n : Nat) : lift 0 (g n).term = (g n).term := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ap t.term (lift 0 (g n).term) = _
    rw [ih]
    rfl

theorem g_path (n : Nat) : Steps (g n).term (gForm n) := by
  induction n with
  | zero =>
    exact .more (.beta _ _) (under_steps (((Steps.refl (var 0)).app c_path).app c_path))
  | succ n ih =>
    refine .more (.beta _ _) ?_
    change Steps (lam (ap (var 0) (lift 0 (g n).term))) _
    rw [g_closed]
    exact under_steps ((Steps.refl _).app ih)

private theorem t_normal : Balance.Normal t.term := by
  intro r m
  change Step (lam (lam (ap (var 0) (var 1)))) _ at m
  cases m with
  | under m =>
    generalize eq : var 0 = f at m
    cases m with
    | under m =>
      subst f
      cases m <;> rename_i m <;> cases m

private theorem prepend_normal (a : Tm) (ha : Balance.Normal (lam a)) :
    Balance.Normal (lam (ap (var 0) (lam a))) := by
  intro r m
  generalize eq : var 0 = f at m
  cases m with
  | under m =>
    subst f
    cases m with
    | left m => cases m
    | right m => exact ha _ m

theorem v_normal : Balance.Normal vForm := prepend_normal _ t_normal

private theorem c_normal : Balance.Normal cForm := by
  intro r m
  cases m with
  | under m => exact t_normal _ m

theorem g_normal (n : Nat) : Balance.Normal (gForm n) := by
  induction n with
  | zero =>
    intro r m
    rw [gForm, hForm] at m
    generalize e : ap (var 0) cForm = f at m
    cases m with
    | under m =>
      subst f
      cases m with
      | right m => exact c_normal _ m
      | left m =>
        cases m with
        | left m => cases m
        | right m => exact c_normal _ m
  | succ n ih =>
    obtain ⟨a, ea⟩ : ∃ a, gForm n = lam a := by cases n <;> exact ⟨_, rfl⟩
    rw [gForm, ea]
    rw [ea] at ih
    exact prepend_normal a ih

theorem forms_differ (n : Nat) : gForm n ≠ vForm := by
  intro eq
  cases n with
  | zero => cases eq
  | succ n => cases n <;> cases eq

private theorem reached (nx : Balance.Normal a) (px : Steps u a)
    (ny : Balance.Normal d) (py : Steps v' d) (e : Convert u v') : a = d := by
  have c := (Convert.path px).symm.trans (e.trans (.path py))
  obtain ⟨_, x, y⟩ := (convert_iff_join _ _).mp c
  cases x with
  | more m => exact (nx _ m).elim
  | refl =>
    cases y with
    | more m => exact (ny _ m).elim
    | refl => rfl

theorem separated (i j : Nat) : ¬ Equal (iter h i).mix (iter v j).mix := by
  intro e
  exact forms_differ i (reached (g_normal i) ((growing i).steps.trans (g_path i))
    v_normal ((stationary j).steps.trans v_path) e)

private theorem iter_next (a : Tree) (i : Nat) : iter (next a) i = iter a (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg next ih

theorem state (a : Tree) (i : Nat) :
    program.state i (Head.closed a.mix) = Head.closed (iter a i).mix := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [Orbit.Program.state, ← iter_next]
    exact ih (next a)

/-- Neither count is bounded or required to match the other. -/
theorem unequal : ¬ Equal (call h).mix (call v).mix := by
  change ¬ Equal (program.input h.mix) (program.input v.mix)
  rw [program.independent_mixed rfl]
  rintro ⟨i, j, e⟩
  rw [state, state, closed_term, closed_term] at e
  exact separated i j e

/-- The literal left orbit, before any inner reductions. -/
theorem advance (i : Nat) :
    Move (Head.closed (call (iter h i)).mix) (Head.closed (call (iter h (i+1))).mix) :=
  program.empty_step rfl _

def changed (i j : Nat) := fork (fork (iter h i) (iter h j)) (iter h i)
def altered (i j : Nat) := fork (fork (iter h (i+1)) (iter h (i+1))) (changed i j)

theorem changed_path (pos : 0 < i) (lt : i < j) : Goes (changed i j) t := by
  have left := ((growing i).ap (growing j)).trans (off_diagonal lt)
  refine (left.ap (growing i)).trans ((turn _ _).trans ?_)
  cases i with
  | zero => omega
  | succ i => exact (turn (g i) c).trans (drop _)

theorem altered_path (pos : 0 < i) (lt : i < j) : Goes (altered i j) v :=
  (((growing (i+1)).ap (growing (i+1))).trans (diagonal (i+1))).ap (changed_path pos lt)

theorem altered_call (pos : 0 < i) (lt : i < j) :
    Goes (call (altered i j)) (call v) :=
  (Goes.refl root).ap (altered_path pos lt)

theorem altered_control : Equal (call (altered 1 2)).mix (call v).mix :=
  .path (altered_call (i := 1) (j := 2) (by decide) (by decide)).steps

theorem unchanged_control : altered i i = iter h (i+2) := rfl

end FrontierResearch.Counter
