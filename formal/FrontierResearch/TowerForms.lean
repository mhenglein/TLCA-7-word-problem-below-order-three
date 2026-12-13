import FrontierResearch.TowerProducts
import FrontierResearch.Separate

/-! Distinguish stack heights against *all* lambda conversions. A test
variable makes the argument visible even if it has no normal form. -/
namespace FrontierResearch.TowerForms
open Lambda Head Traces Shift TowerProducts

private theorem cancelT {a b} (h : J (.ap T a) (.ap T b)) : J a b := by
  have p := J.split h (.var 0)
  have q : J (.ap (.var 0) a) (.ap (.var 0) b) :=
    chain (Shift.flip (Separate.path (turn a (.var 0))))
      (chain p (Separate.path (turn b (.var 0))))
  cases q with
  | split _ e => exact e
  | first m | second m => cases m with | left l => cases l
  | test r => cases r <;> rename_i s <;> cases s

private theorem heads {x y} :
    ¬ J (.ap (.var 1) y) (.ap (.ap (.var 0) x) (.var 1)) := by
  intro h
  cases h with
  | first m => cases m with | left l => cases l
  | second m => cases m with | left l => cases l with | left a => cases a
  | test r => cases r <;> rename_i s <;> cases s
  | split f _ =>
    cases f with
    | first m => cases m
    | second m => cases m with | left l => cases l
    | test r => cases r <;> rename_i s <;> cases s

/-- G a b has head b. T x a b has head a. -/
theorem distinct (x) : ¬ J G (.ap T x) := by
  intro h
  have p := J.split (J.split h (.var 0)) (.var 1)
  have left := ((unfoldG (.var 0)).left (.var 1)).trans (turn _ _)
  have right := (turn x (.var 0)).left (.var 1)
  exact heads (chain (Shift.flip (Separate.path left)) (chain p (Separate.path right)))

theorem heights (i j) : J (g i) (g j) ↔ i = j := by
  refine ⟨?_, by rintro rfl; exact same _⟩
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact fun _ => rfl
    | succ j => exact fun h => (distinct (g j) h).elim
  | succ i ih =>
    cases j with
    | zero => exact fun h => (distinct (g i) (Shift.flip h)).elim
    | succ j => exact fun h => congrArg Nat.succ (ih j (cancelT h))

theorem seed_iff (i j) : Equal (seed i) (seed j) ↔ i = j := by
  rw [mixed_iff, closed_seed, closed_seed, heights]

end FrontierResearch.TowerForms
