import FrontierResearch.ChurchRosser
import FrontierResearch.Origins

/-! A direct obstruction to equality with I, with no normalization hypothesis. -/
namespace FrontierResearch.Nonlinear
open Lambda Tm Substitution ChurchRosser

/-- An occurrence reachable from the root through applications only. -/
inductive Has (i : Nat) : Tm → Prop where
  | here : Has i (var i)
  | left : Has i s → Has i (ap s t)
  | right : Has i t → Has i (ap s t)

/-- A body either contains a lambda or repeats a variable. -/
inductive Rich : Tm → Prop where
  | lam : Rich (Tm.lam s)
  | left : Rich s → Rich (ap s t)
  | right : Rich t → Rich (ap s t)
  | twice : Has i s → Has i t → Rich (ap s t)

/-- Every innermost lambda has a repeated variable in its body.
The variable may be bound farther out, or free. -/
inductive Safe : Tm → Prop where
  | var : Safe (Tm.var i)
  | ap : Safe s → Safe t → Safe (Tm.ap s t)
  | lam : Safe t → Rich t → Safe (Tm.lam t)

theorem variable_or_rich (t : Tm) : (∃ i, Has i t) ∨ Rich t := by
  induction t with
  | var i => exact .inl ⟨i, .here⟩
  | lam => exact .inr .lam
  | ap _ _ ih _ =>
    rcases ih with ⟨i, h⟩ | h
    · exact .inl ⟨i, .left h⟩
    · exact .inr (.left h)

theorem Has.lifting (h : Has i t) (k : Nat) :
    Has (if i < k then i else i+1) (lift k t) := by
  induction h with
  | here => exact .here
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Rich.lifting (h : Rich t) (k : Nat) : Rich (lift k t) := by
  induction h with
  | lam => exact .lam
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | twice l r => exact .twice (l.lifting k) (r.lifting k)

theorem Safe.lifting (h : Safe t) (k : Nat) : Safe (lift k t) := by
  induction h generalizing k with
  | var => exact .var
  | ap _ _ l r => exact .ap (l k) (r k)
  | lam _ b ih => exact .lam (ih _) (b.lifting _)

/-- Follow a single source occurrence through substitution. -/
theorem Has.transport (h : Has i t) (k : Nat) (u : Tm)
    (p : Has j (subst k u (.var i))) : Has j (subst k u t) := by
  induction h with
  | here => exact p
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Has.rich (h : Has i t) (k : Nat) (u : Tm)
    (p : Rich (subst k u (.var i))) : Rich (subst k u t) := by
  induction h with
  | here => exact p
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Rich.substituting (h : Rich t) (k : Nat) (u : Tm) : Rich (subst k u t) := by
  induction h with
  | lam => exact .lam
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | @twice i s t l r =>
    rcases variable_or_rich (subst k u (.var i)) with ⟨j, p⟩ | p
    · exact .twice (l.transport k u p) (r.transport k u p)
    · exact .left (l.rich k u p)

theorem Safe.substituting (h : Safe t) (k : Nat) (v : Safe u) :
    Safe (subst k u t) := by
  induction h generalizing u k with
  | var =>
    simp only [subst]
    split
    · exact v
    · exact .var
  | ap _ _ l r => exact .ap (l k v) (r k v)
  | lam _ b ih => exact .lam (ih _ (v.lifting _)) (b.substituting _ _)

theorem Has.nonzero (h : Has 0 (lift 0 t)) : False := by
  induction t with
  | var i => simp [lift] at h; cases h
  | lam => cases h
  | ap _ _ l r =>
    cases h with
    | left p => exact l p
    | right p => exact r p

theorem Rich.eta (h : Rich (ap (lift 0 t) (var 0))) : Rich t := by
  cases h with
  | left p => simpa only [cancel] using p.substituting 0 (var 0)
  | right p => cases p
  | twice p q => cases q; exact p.nonzero.elim

/-- A step within a child of an application already leaves that child rich:
the redex itself is rich after contraction. -/
theorem preserve (r : Step s t) (h : Safe s) : Safe t ∧ Rich t := by
  induction r with
  | beta m u =>
    cases h with
    | ap a b =>
      cases a with
      | lam p q => exact ⟨p.substituting 0 b, q.substituting 0 u⟩
  | eta m =>
    cases h with
    | lam p q =>
      cases p with
      | ap a _ =>
        have w : Safe m := by simpa only [cancel] using a.substituting 0 (Safe.var (i := 0))
        exact ⟨w, q.eta⟩
  | left _ ih =>
    cases h with
    | ap l r => exact ⟨.ap (ih l).1 r, .left (ih l).2⟩
  | right _ ih =>
    cases h with
    | ap l r => exact ⟨.ap l (ih r).1, .right (ih r).2⟩
  | under _ ih =>
    cases h with
    | lam a _ => exact ⟨.lam (ih a).1 (ih a).2, .lam⟩

theorem Safe.steps (h : Safe s) (r : Steps s t) : Safe t := by
  induction r with
  | refl => exact h
  | more a _ ih => exact ih (preserve a h).1

theorem not_identity (h : Safe t) : ¬ Convert t I.term := by
  intro e
  obtain ⟨u, l, r⟩ := (convert_iff_join _ _).mp e
  cases r with
  | refl =>
    have i : Safe (lam (var 0)) := h.steps l
    cases i with
    | lam _ p => cases p
  | more a _ => exact (atom_stuck .x a).elim

/-! A stack may have linear or erasing outer prefixes. Only the terminal
body must duplicate a variable. Each prefix must keep its first argument. -/

inductive UsesFirst : Body → Prop where
  | x : UsesFirst .x
  | left : UsesFirst a → UsesFirst (.fork a b)
  | right : UsesFirst b → UsesFirst (.fork a b)

inductive Stack : Mix → Prop where
  | base (b : Body) : Rich (b.atArgs (var 1) (var 0)) → Stack (.binary b)
  | push (b : Body) : UsesFirst b → Stack t → Stack (.app (.binary b) t)

theorem safe_body (b : Body) (s : Safe u) (t : Safe v) : Safe (b.atArgs u v) := by
  induction b with
  | x => exact s
  | y => exact t
  | fork _ _ l r => exact .ap l r

theorem UsesFirst.rich (p : UsesFirst b) (h : Rich s) : Rich (b.atArgs s t) := by
  induction p with
  | x => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem first_body (b : Body) (t : Tm) :
    subst 1 (lift 0 t) (b.atArgs (var 1) (var 0)) = b.atArgs (lift 0 t) (var 0) := by
  induction b with
  | x | y => rfl
  | fork _ _ l r => simp only [Body.atArgs, subst, l, r]

theorem Stack.reduce (h : Stack s) :
    ∃ t, Steps s.term t ∧ Safe t ∧ Rich t := by
  induction h with
  | base b p =>
    exact ⟨_, .refl _, .lam (.lam (safe_body b .var .var) p) .lam, .lam⟩
  | push b p _ ih =>
    obtain ⟨t, r, u, v⟩ := ih
    refine ⟨lam (b.atArgs (lift 0 t) (var 0)), ?_, .lam (safe_body b (u.lifting _) .var)
      (p.rich (v.lifting _)), .lam⟩
    refine ((Steps.refl (Mix.binary b).term).app r).trans (.more (.beta _ _) ?_)
    simp only [subst, Nat.zero_add, first_body]
    exact .refl _

/-- The same conclusion holds for any number of copies of any generator
convertible to such a stack, in any parenthesization. -/
theorem stack_excludes_identity (h : Stack s) (e : Equal g s)
    (w : Origins.Built (· = g) t) : ¬ Equal t I := by
  obtain ⟨v, r, a, _⟩ := h.reduce
  have hs : ∃ u, Convert t.term u ∧ Safe u := by
    induction w with
    | leaf p =>
      cases p
      exact ⟨v, .trans e (.path r), a⟩
    | fork _ _ l q =>
      obtain ⟨x, hx, sx⟩ := l
      obtain ⟨y, hy, sy⟩ := q
      obtain ⟨_, lx, rx⟩ := (convert_iff_join _ _).mp hx
      obtain ⟨_, ly, ry⟩ := (convert_iff_join _ _).mp hy
      exact ⟨ap x y, Join.convert ⟨_, lx.app ly, rx.app ry⟩, .ap sx sy⟩
  obtain ⟨u, a, b⟩ := hs
  exact fun f => not_identity b (.trans a.symm f)

/-- W x y = x y y. K retains W and ignores the second input. -/
def W := Mix.binary (.fork (.fork .x .y) .y)

theorem inhabited_stack : Stack (.app K W) :=
  .push .x .x (.base (.fork (.fork .x .y) .y) (.twice (.right .here) .here))

theorem double_example : ¬ Equal (.app (.app K W) (.app K W)) I :=
  stack_excludes_identity inhabited_stack (.path (.refl _)) (.fork (.leaf rfl) (.leaf rfl))

/-- Dropping the first input instead really can erase the terminal atom. -/
theorem dropping_example : Equal (.app (.binary .y) W) I :=
  .path (.more (.beta _ _) (.refl _))

end FrontierResearch.Nonlinear
