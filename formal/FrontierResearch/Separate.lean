import FrontierResearch.ReadyBound
import FrontierResearch.Shift

/-! A renaming may identify arbitrarily many names if every name
on one side has a singleton fiber. A preliminary weak reduction on
that side is allowed. -/
namespace FrontierResearch.Separate
open Head ReadyBound WeakOpen Shift

def SafeAt (f : Nat → Nat) (i : Nat) := ∀ j, f i = f j → i = j

def extend (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + 1

private theorem app_eq {a b c d : W} (l : a = b) (r : c = d) : W.ap a c = .ap b d := by
  rw [l,r]

theorem compose (f k : Nat → Nat) (s : W) :
    rename f (rename k s) = rename (f ∘ k) s := by
  induction s with
  | var | one | two => rfl
  | ap _ _ l r => exact app_eq l r

theorem rename_probe (f) (s : W) : rename (extend f) (probe s) = probe (rename f s) := by
  suffices h : rename (extend f) (s.up 0) = (rename f s).up 0 from app_eq h (rfl : W.var 0 = .var 0)
  induction s with
  | var | one | two => rfl
  | ap _ _ l r => exact app_eq l r

theorem safe_probe (h : Uses (SafeAt f) s) : Uses (SafeAt (extend f)) (probe s) := by
  constructor
  · induction s with
    | one | two => trivial
    | var i =>
      change SafeAt (extend f) (i+1)
      intro j e
      cases j with
      | zero => cases e
      | succ j => exact congrArg Nat.succ (h j (Nat.succ.inj e))
    | ap _ _ l r => exact ⟨l h.1, r h.2⟩
  · change SafeAt (extend f) 0
    intro j e
    cases j with
    | zero => rfl
    | succ => cases e

theorem ready (r : Ready u) (e : rename f s = u) : Ready s := by
  cases r with
  | one => cases s <;> cases e; exact .one _
  | two => cases s <;> cases e; exact .two _
  | partialTwo =>
    cases s with
    | ap l r =>
      obtain ⟨el,_⟩ := W.ap.inj e
      cases l <;> cases el
      exact .partialTwo _ _
    | var | one | two => cases e

theorem move (m : Move u v) (e : rename f s = u) : ∃ z, Move s z ∧ rename f z = v := by
  suffices h : ∃ z, Move s z by
    obtain ⟨z,p⟩ := h
    subst u
    exact ⟨z,p,(p.map _).deterministic m⟩
  induction m generalizing s with
  | one =>
    cases s with
    | ap l r =>
      obtain ⟨el,_⟩ := W.ap.inj e
      cases l <;> cases el
      exact ⟨_,.one _ _⟩
    | var | one | two => cases e
  | two =>
    cases s with
    | ap l r =>
      obtain ⟨el,_⟩ := W.ap.inj e
      cases l with
      | ap a b =>
        obtain ⟨ea,_⟩ := W.ap.inj el
        cases a <;> cases ea
        exact ⟨_,.two _ _ _⟩
      | var | one | two => cases el
    | var | one | two => cases e
  | left _ ih =>
    cases s with
    | ap l r =>
      obtain ⟨p,m⟩ := ih (s := l) (W.ap.inj e).1
      exact ⟨_,.left m⟩
    | var | one | two => cases e

/-- Restore the original names along a finite proof. The fresh variable
at every test is separate even when the old map was many-to-one. -/
theorem lift (p : J a b) (l : rename f s = a) (r : rename f t = b)
    (h : Uses (SafeAt f) s) : J s t := by
  induction p generalizing s t f with
  | var =>
    cases s with
    | var i =>
      cases t with
      | var j =>
        have eq := h j (W.var.inj (l.trans r.symm))
        cases eq
        exact .var _
      | one | two | ap => cases r
    | one | two | ap => cases l
  | split _ _ il ir =>
    cases s with
    | ap x y =>
      cases t with
      | ap u v =>
        obtain ⟨lx,ly⟩ := W.ap.inj l
        obtain ⟨ru,rv⟩ := W.ap.inj r
        exact .split (il lx ru h.1) (ir ly rv h.2)
      | var | one | two => cases r
    | var | one | two => cases l
  | first m _ ih =>
    obtain ⟨z,k,e⟩ := move m l
    exact .first k (ih e r (h.step (move_weak k)))
  | second m _ ih =>
    obtain ⟨z,k,e⟩ := move m r
    exact .second k (ih l e h)
  | test guard _ ih =>
    refine .test (guard.imp (fun x => ready x l) (fun y => ready y r)) ?_
    exact ih ((rename_probe f s).trans (congrArg probe l))
      ((rename_probe f t).trans (congrArg probe r)) (safe_probe h)

theorem weak (m : Weak s t) : J s t := by
  induction m with
  | one => exact .first (.one _ _) (same _)
  | two => exact .first (.two _ _ _) (same _)
  | left _ ih => exact .split ih (same _)
  | right _ ih => exact .split (same _) ih

theorem path (p : Path s t) : J s t := by
  induction p with
  | refl => exact same _
  | step m _ ih => exact chain (weak m) ih

theorem after (p : Path s u) (h : Uses (SafeAt f) u)
    (e : J (rename f s) (rename f t)) : J s t := by
  have q : Path (rename f s) (rename f u) := by
    clear h e
    induction p with
    | refl => exact .refl _
    | step m _ ih => exact .step (map_weak m _) ih
  exact chain (path p) (lift (chain (flip (path q)) e) rfl rfl h)

end FrontierResearch.Separate
