import FrontierResearch.TowerForms

/-! On the grammar X ::= T | D T | X X, unrestricted conversion is
decidable. The result allows arbitrary trees, but no other use of D. -/
namespace FrontierResearch.DataWords
open Lambda Head WeakOpen TowerProducts TowerForms Traces

inductive Expr where
  | rev | data | app (l r : Expr)

def word : Expr → Mix
  | .rev => .binary reverseBody
  | .data => .app (.binary sevenBody) (.binary reverseBody)
  | .app l r => .app (word l) (word r)

inductive End where
  | rev | data
  deriving DecidableEq

def bottom : End → W
  | .rev => T
  | .data => G

structure Stack where
  base : End
  height : Nat
  deriving DecidableEq

def read (x : Stack) := tower x.height (bottom x.base)

def short (n : Nat) : Stack :=
  if s n > n+6 then ⟨.rev, d (s n - (n+6) - 1) + 7⟩
  else ⟨.data, n+6-s n+1+7⟩

def raise (x : Stack) : Stack := ⟨x.base,x.height+7⟩

/-- Each non-boundary step removes six. Initial fuel n always suffices. -/
def evalF : Nat → Nat → Stack
  | 0, n => short n
  | k+1, n => if n ≤ 7 then short n else raise (evalF k (n-6))

theorem short_ok {n} (h : n ≤ 7) : Path (F n) (read (short n)) := by
  have q := small h
  unfold short
  unfold boundary at q
  split
  · rw [if_pos (by assumption)] at q; exact q
  · rw [if_neg (by assumption)] at q; exact q

theorem evalF_ok {k n} (h : n ≤ k) : Path (F n) (read (evalF k n)) := by
  induction k generalizing n with
  | zero => exact short_ok (by omega)
  | succ k ih =>
    rw [evalF]
    split
    · exact short_ok (by assumption)
    · have q := recurTo (by omega : 2 ≤ n-6) (ih (n := n-6) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 6 ≤ n)] at q

def combine : Stack → Stack → Stack
  | ⟨.rev,i⟩, ⟨.rev,j⟩ => ⟨.rev,mul i j⟩
  | ⟨.rev,i⟩, ⟨.data,j⟩ =>
      if i ≤ j then ⟨.data,j-i+1⟩ else ⟨.rev,d (i-j-1)⟩
  | ⟨.data,i⟩, ⟨.rev,j⟩ =>
      if i ≤ j then ⟨.rev,d (j-i)⟩ else ⟨.data,i-j⟩
  | ⟨.data,i⟩, ⟨.data,j⟩ =>
      if i ≤ j then evalF (j-i) (j-i) else evalF (i-j-1) (i-j-1)

theorem combine_ok (x y : Stack) :
    Path (.ap (read x) (read y)) (read (combine x y)) := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  cases a <;> cases b <;> rw [combine]
  · exact tt i j
  · split
    · exact tg (by assumption)
    · exact tgPast (by omega : j < i)
  · split
    · exact gt (by assumption)
    · exact gtPast (by omega : j < i)
  · split
    · exact (gg (by assumption : i ≤ j)).trans (evalF_ok (Nat.le_refl _))
    · exact (past G G (by omega : j < i)).trans (evalF_ok (Nat.le_refl _))

def eval : Expr → Stack
  | .rev => ⟨.rev,0⟩
  | .data => ⟨.data,0⟩
  | .app l r => combine (eval l) (eval r)

theorem eval_ok (x) : Path (closed (word x)) (read (eval x)) := by
  induction x with
  | rev | data => exact .refl _
  | app l r p q => exact ((p.left _).trans (q.right _)).trans (combine_ok _ _)

theorem bare (b : End) (x : W) : ¬ J (bottom b) (.ap T x) := by
  cases b with
  | data => exact distinct x
  | rev =>
    intro h
    have p := J.split (J.split h (.var 0)) (.var 1)
    exact heads (chain (Traces.flip (path (turn _ _)))
      (chain p (path ((turn _ _).left _))))

/-- The heads of G a b and T a b agree. Probe the argument they give b. -/
theorem different : ¬ J G T := by
  intro h
  have q := chain (Traces.flip (path (unfoldG (.var 0)))) (J.split h (.var 0))
  have a := J.split (cancelT q) (.var 1)
  have b := chain (Traces.flip (path (turn _ _))) a
  cases b with
  | split l _ => cases l with
    | first m | second m => cases m
    | test r => cases r <;> rename_i s <;> cases s
  | first m | second m => cases m with | left l => cases l
  | test r => cases r <;> rename_i s <;> cases s

theorem unique (x y) (h : J (read x) (read y)) : x = y := by
  obtain ⟨b,i⟩ := x
  obtain ⟨c,j⟩ := y
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      cases b <;> cases c
      · rfl
      · exact (different (Traces.flip h)).elim
      · exact (different h).elim
      · rfl
    | succ j => exact (bare b _ h).elim
  | succ i ih =>
    cases j with
    | zero => exact (bare c _ (Traces.flip h)).elim
    | succ j =>
      have eq := ih j (cancelT h)
      cases eq
      rfl

def compare (x y) := decide (eval x = eval y)

theorem compare_iff (x y) : compare x y = true ↔ Equal (word x) (word y) := by
  rw [compare, decide_eq_true_eq, mixed_iff]
  have a := path (eval_ok x)
  have b := path (eval_ok y)
  exact ⟨fun e => chain a (Traces.flip (e.symm ▸ b)),
    fun h => unique _ _ (chain (Traces.flip a) (chain h b))⟩

theorem boundary_eight : evalF 8 8 = ⟨.rev,30⟩ := by decide

theorem separated : ¬ Equal (word .rev) (word .data) :=
  fun h => different (Traces.flip ((mixed_iff _ _).mp h))

def prefixT : Nat → Expr
  | 0 => .rev
  | i+1 => .app .rev (prefixT i)

theorem collision : Equal (word (.app .data .data)) (word (prefixT 25)) :=
  (compare_iff _ _).mp (by decide)

end FrontierResearch.DataWords
