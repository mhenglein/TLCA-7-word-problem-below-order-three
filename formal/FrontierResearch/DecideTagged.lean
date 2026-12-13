import FrontierResearch.Describe

/-! Decide full conversion on the counted binary family.
Align extra arguments one at a time. When one list runs out, a single
real head step supplies a new argument on that side. -/
namespace FrontierResearch.DecideTagged
open Lambda Head Traces Shift Tagged Diagonal Describe

def copy (i : Nat) (a : Arg k) : Arg k :=
  ⟨.leaf i,0,Nat.le_trans a.base.positive a.small⟩

/-- Lists are outermost first. The state is inspected only when both
lists are exhausted. -/
def lists (cmp : Arg k → Arg l → Bool) (i : Nat) (a : Arg k) (xs : List (Arg k))
    (j : Nat) (b : Arg l) (ys : List (Arg l)) : Bool :=
  match xs, ys with
  | [], [] => i == j && cmp a b
  | x :: us, y :: vs => cmp x y && lists cmp i a us j b vs
  | x :: us, [] => cmp x (copy j b) && lists cmp i a us j (b.raise j) []
  | [], y :: vs => cmp (copy i a) y && lists cmp i (a.raise i) [] j b vs
termination_by xs.length + ys.length

private theorem congr_iff (e : J a b) (f : J x y) : J a x ↔ J b y :=
  ⟨fun h => chain (flip e) (chain h f),fun h => chain e (chain h (flip f))⟩

private theorem strip (r : Call a) (s : Call b) :
    J (.ap a x) (.ap b y) ↔ J x y ∧ J a b :=
  ⟨fun e => (cancel r s e).symm,fun h => .split h.2 h.1⟩

private theorem start (i) (a : Arg k) :
    J (Args i a []) (.ap (Args i (a.raise i) []) (copy i a).value) := by
  change J (core i a.value) (.ap (core i (a.raise i).value) (atom i))
  rw [Arg.raised]
  exact .first (unfold_core _ _) (same _)

theorem lists_iff (cmp : Arg k → Arg l → Bool)
    (ok : ∀ a b, cmp a b = true ↔ J a.value b.value)
    (i : Nat) (a : Arg k) (xs : List (Arg k)) (j : Nat) (b : Arg l) (ys : List (Arg l)) :
    lists cmp i a xs j b ys = true ↔ J (Args i a xs) (Args j b ys) := by
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      rw [lists, Bool.and_eq_true, beq_iff_eq, ok]
      exact (core_iff a.inside b.inside).symm
    | cons y vs =>
      rw [lists, Bool.and_eq_true, ok, lists_iff cmp ok i (a.raise i) [] j b vs,
        congr_iff (start i a) (same _)]
      exact (strip (Args.call _ _ _) (Args.call _ _ _)).symm
  | cons x us =>
    cases ys with
    | nil =>
      rw [lists, Bool.and_eq_true, ok, lists_iff cmp ok i a us j (b.raise j) [],
        congr_iff (same _) (start j b)]
      exact (strip (Args.call _ _ _) (Args.call _ _ _)).symm
    | cons y vs =>
      rw [lists, Bool.and_eq_true, ok, lists_iff cmp ok i a us j b vs]
      exact (strip (Args.call _ _ _) (Args.call _ _ _)).symm
termination_by xs.length + ys.length

def views (cmp : Arg k → Arg l → Bool) : View k → View l → Bool
  | .bare i, .bare j => i == j
  | .part i a h, .part j b g => i == j && cmp ⟨a,0,h⟩ ⟨b,0,g⟩
  | .full s, .full t => lists cmp s.index s.state s.extra t.index t.state t.extra
  | _, _ => false

private theorem full_call (c : Spine k) : Call c.value := Args.call _ _ _

theorem views_iff (cmp : Arg k → Arg l → Bool)
    (ok : ∀ a b, cmp a b = true ↔ J a.value b.value)
    (s : View k) (t : View l) : views cmp s t = true ↔ J s.value t.value := by
  cases s <;> cases t <;> simp only [views,View.value,Bool.and_eq_true,beq_iff_eq,
    Bool.false_eq_true,false_iff]
  · exact ⟨by rintro rfl; exact same _,indices⟩
  · exact atom_partial _ _ _
  · exact atom_call _ (full_call _)
  · exact fun e => atom_partial _ _ _ (flip e)
  · rw [ok]; exact (partial_iff _ _ _ _).symm
  · exact partial_call _ _ (full_call _)
  · exact fun e => atom_call _ (full_call _) (flip e)
  · exact fun e => partial_call _ _ (full_call _) (flip e)
  · exact lists_iff cmp ok _ _ _ _ _ _

private theorem shrink (x y : Input) (i j : Nat)
    (a : Arg (limit x (i-j))) (b : Arg (limit y (j-i))) :
    a.base.nodes + b.base.nodes < x.nodes + y.nodes :=
  Nat.lt_of_le_of_lt (Nat.add_le_add a.small b.small) (descent x y i j)

/-- All recursive calls decrease the number of original base nodes,
even if the diagonal counts increase. -/
def comparePowers (x y : Input) (i j : Nat) : Bool :=
  views (fun a b => comparePowers a.base b.base a.count b.count)
    (describe x (i-j)).val (describe y (j-i)).val
termination_by x.nodes + y.nodes
decreasing_by exact shrink x y i j _ _

private theorem subtract (x y : Input) (i j : Nat) :
    J (power i (word x)) (power j (word y)) ↔
    J (power (i-j) (word x)) (power (j-i) (word y)) := by
  let n := min i j
  have a : i-j+n = i := by unfold n; omega
  have b : j-i+n = j := by unfold n; omega
  have l : power n (power (i-j) (word x)) = power i (word x) := by
    rw [← power_add,a]
  have r : power n (power (j-i) (word y)) = power j (word y) := by
    rw [← power_add,b]
  constructor
  · intro e
    rw [← l,← r] at e
    exact recover_power (Inside.power ⟨x,rfl⟩ _) (Inside.power ⟨y,rfl⟩ _) n e
  · intro e
    rw [← l,← r]
    exact power_congr n e

theorem comparePowers_iff (x y : Input) (i j : Nat) :
    comparePowers x y i j = true ↔ J (power i (word x)) (power j (word y)) := by
  rw [comparePowers, subtract x y i j,
    congr_iff (describe x (i-j)).property (describe y (j-i)).property]
  apply views_iff
  intro a b
  exact comparePowers_iff a.base b.base a.count b.count
termination_by x.nodes + y.nodes
decreasing_by exact shrink x y i j _ _

def equal (x y : Input) : Bool := comparePowers x y 0 0

/-- No normalization, depth or fixed-alphabet assumption. -/
theorem equal_iff (x y : Input) :
    equal x y = true ↔ Lambda.Equal x.mix y.mix := by
  rw [mixed_iff]
  exact comparePowers_iff x y 0 0

def run (i : Nat) (t : Input) : Input := .node (.node (.leaf i) (.leaf i)) t

private theorem run_true (i) (s t : Input) :
    equal (run i s) (run i t) = true ↔ J (word s) (word t) := by
  rw [equal_iff,mixed_iff]
  exact (core_iff (i := i) (j := i) (s := word s) (t := word t)
    ⟨s,rfl⟩ ⟨t,rfl⟩).trans (and_iff_right rfl)

/-- At index zero the state stays fixed, but a copy of the head
is still supplied at each step. -/
theorem zero_output (t) :
    equal (run 0 t) (.node (run 0 t) (.leaf 0)) = true := by
  rw [equal_iff,mixed_iff]
  exact .first (unfold_core 0 (word t)) (same _)

/-- Keeping or dropping the last atom changes the answer for every j. -/
theorem last_matters (j : Nat) :
    let s := run 1 (.leaf j)
    let t := run 1 (.node (.leaf j) (.leaf j))
    equal s (.node t (.leaf 1)) = true ∧ equal s t = false := by
  intro s t
  constructor
  · rw [equal_iff,mixed_iff]
    exact .first (unfold_core 1 (atom j)) (same _)
  · apply Bool.eq_false_iff.mpr
    exact fun e => atom_partial j j (.leaf j)
      ((run_true 1 (.leaf j) (.node (.leaf j) (.leaf j))).mp e)

/-- There is no agreement across two different indices, even if
both states are arbitrary mixtures of the same atoms. -/
theorem distinct_heads (i j) (h : i ≠ j) (x y) :
    equal (run i x) (run j y) = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  rw [equal_iff,mixed_iff] at e
  exact h (core_index (i := i) (j := j) (s := word x) (t := word y) e)

end FrontierResearch.DecideTagged
