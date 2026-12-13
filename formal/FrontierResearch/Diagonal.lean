import FrontierResearch.Tagged

/-! Diagonal cancellation is false on general mixed inputs. Here a final
copy of the stored argument lets us recover the three possible shapes. -/
namespace FrontierResearch.Diagonal
open Lambda Head Traces Shift Orbit Tagged

private theorem closed_var (x : Input) : ¬ J (word x) (.var 0) := by
  intro h
  have sub (t : Input) : (word t).sub 0 (.var 1) = word t := by
    induction t with
    | leaf => rfl
    | node a b l r => rw [word_node,sub_ap,l,r]
  have k := h.sub 0 1
  rw [sub] at k
  have bad : J (.var 0) (.var 1) := chain (flip h) k
  cases bad with
  | first m | second m => cases m
  | test a => rcases a with a | a <;> cases a

/-- An input with two supplied arguments reduces to a call. -/
theorem active (x y : Input) (w : W) : Call (.ap (.ap (word x) (word y)) w) := by
  cases x with
  | leaf i =>
    have e := J.first (unfold_atom i (word y) w) (same _)
    apply Call.of_eq _ e
    apply Call.ap
    cases y with
    | leaf j => exact (Runs.core j _).call
    | node a b => exact (active a b _).ap _
  | node a b => exact (active a b _).ap _
termination_by sizeOf x + sizeOf y

theorem diagonal_prefix (x : Input) (v) : Call (.ap (D (word x)) v) := by
  cases x with
  | leaf i => exact (Runs.core i _).call
  | node a b => exact (active a b _).ap _

theorem partial_call (i) (x : Input) (r : Call c) :
    ¬ J (.ap (atom i) (word x)) c := by
  intro h
  have k := chain (flip (.first (unfold_atom i (word x) (.var 0)) (same _)))
    (.split h (.var _))
  exact closed_var x (cancel (diagonal_prefix x _) r k).2

theorem atom_call (i) (r : Call c) : ¬ J (atom i) c := by
  intro h
  exact partial_call i (.leaf i) (r.ap _) (.split h (same _))

theorem atom_partial (i j) (x : Input) : ¬ J (atom i) (.ap (atom j) (word x)) := by
  intro h
  exact partial_call i (.leaf i) (active (.leaf j) x _) (.split h (same _))

private theorem compare_expanded (i j) (x y : Input)
    (h : J (.ap (.ap (atom i) (word x)) a) (.ap (.ap (atom j) (word y)) b)) :
    J (word x) (word y) ∧
    J (.ap (D (word x)) (power i a)) (.ap (D (word y)) (power j b)) := by
  have h' := chain (flip (.first (unfold_atom i (word x) a) (same _)))
    (chain h (.first (unfold_atom j (word y) b) (same _)))
  exact (cancel (diagonal_prefix x _) (diagonal_prefix y _) h').symm

private theorem offset (i j) (x y : Input) (k : J (word x) (word y))
    (h : J (.ap (D (word x)) (power i a)) (.ap (D (word y)) (power j b))) :
    ∃ n, J (power (i+n) a) (power (j+n) b) := by
  have g := chain h (.split (.split (flip k) (flip k)) (same _))
  cases x with
  | leaf m =>
    obtain ⟨n,q⟩ := common_offset (i := m) g
    exact ⟨n,by rw [power_add,power_add]; exact q⟩
  | node u v =>
    have r : Call (D (word (.node u v))) := active u v _
    exact ⟨0,(cancel r r g).2⟩

theorem partial_iff (i j) (x y : Input) :
    J (.ap (atom i) (word x)) (.ap (atom j) (word y)) ↔
    i = j ∧ J (word x) (word y) := by
  constructor
  · intro h
    obtain ⟨k,g⟩ := compare_expanded i j x y (.split h (.var 0))
    obtain ⟨_,q⟩ := offset i j x y k g
    exact ⟨Nat.add_right_cancel (variable_exponents q),k⟩
  · rintro ⟨rfl,k⟩
    exact .split (same _) k

theorem diagonal_call (r : Call c) (s : Call d) (h : J (D c) (D d)) : J c d :=
  (cancel r s h).2

theorem mixed_diagonal (i) (x : Input) (r : Call c) :
    ¬ J (D (.ap (atom i) (word x))) (D c) := by
  intro h
  have a := chain (flip (.first (unfold_atom i (word x) _) (same _))) h
  obtain ⟨k,e⟩ := cancel (diagonal_prefix x _) r a
  have p := chain (flip k) (.split (.split e e) (same _))
  obtain ⟨j,f⟩ := extension r p
  exact atom_call j r (flip f)

private theorem raised (i) (x : Input) (p) :
    Call (power (p+1) (.ap (atom i) (word x))) := by
  induction p with
  | zero => exact active (.leaf i) x _
  | succ p ih => exact ih.ap _

/-- Unequal offsets over partials are impossible. At offset one we
need the mixed case above. At higher offsets the two prefixes are calls. -/
theorem partial_offsets (i j) (x y : Input) (p q : Nat)
    (h : J (power p (.ap (atom i) (word x))) (power q (.ap (atom j) (word y)))) :
    p = q := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => exact (partial_call i x (raised j y q) h).elim
  | succ p ih =>
    cases q with
    | zero => exact (partial_call j y (raised i x p) (flip h)).elim
    | succ q =>
      cases p with
      | zero =>
        cases q with
        | zero => rfl
        | succ q => exact (mixed_diagonal i x (raised j y q) h).elim
      | succ p =>
        cases q with
        | zero => exact (mixed_diagonal j y (raised i x p) (flip h)).elim
        | succ q =>
          exact congrArg Nat.succ (ih _ (diagonal_call (raised i x p) (raised j y q) h))

private theorem two_partials (i j) (x y : Input)
    (h : J (D (.ap (atom i) (word x))) (D (.ap (atom j) (word y)))) :
    J (.ap (atom i) (word x)) (.ap (atom j) (word y)) := by
  obtain ⟨k,g⟩ := compare_expanded i j x y h
  obtain ⟨n,f⟩ := offset i j x y k g
  have eq := partial_offsets i j x y _ _ f
  exact (partial_iff i j x y).mpr ⟨Nat.add_right_cancel eq,k⟩

private theorem recover_nodes (a b c d : Input)
    (h : J (D (word (.node a b))) (D (word (.node c d)))) :
    J (word (.node a b)) (word (.node c d)) := by
  cases a with
  | leaf i =>
    cases c with
    | leaf j => exact two_partials i j b d h
    | node u v => exact (mixed_diagonal i b (active u v _) h).elim
  | node x y =>
    cases c with
    | leaf j => exact (mixed_diagonal j d (active x y _) (flip h)).elim
    | node u v => exact diagonal_call (active x y _) (active u v _) h

theorem recover (x y : Input) (h : J (D (word x)) (D (word y))) :
    J (word x) (word y) := by
  cases x with
  | leaf i =>
    cases y with
    | leaf j => exact ((partial_iff i j (.leaf i) (.leaf j)).mp h).2
    | node u v => exact (partial_call i (.leaf i) (active u v _) h).elim
  | node u v =>
    cases y with
    | leaf j => exact (partial_call j (.leaf j) (active u v _) (flip h)).elim
    | node a b => exact recover_nodes u v a b h

theorem diagonal_iff (x y : Input) :
    Equal (.app x.mix x.mix) (.app y.mix y.mix) ↔ Equal x.mix y.mix := by
  rw [mixed_iff,mixed_iff]
  exact ⟨recover x y, fun h => .split h h⟩

def Inside (s : W) := ∃ x, s = word x

theorem Inside.ap (l : Inside s) (r : Inside t) : Inside (.ap s t) := by
  obtain ⟨x,rfl⟩ := l
  obtain ⟨y,rfl⟩ := r
  exact ⟨.node x y,rfl⟩

theorem Inside.power (h : Inside s) (k) : Inside (Tagged.power k s) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.ap ih

theorem recover_power (x : Inside s) (y : Inside t) (k)
    (h : J (power k s) (power k t)) : J s t := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,p⟩ := x.power k
    obtain ⟨b,q⟩ := y.power k
    rw [power,power,p,q] at h
    apply ih
    rw [p,q]
    exact recover a b h

theorem core_iff (x : Inside s) (y : Inside t) :
    J (core i s) (core j t) ↔ i = j ∧ J s t := by
  constructor
  · intro h
    obtain rfl := core_index h
    obtain ⟨n,k⟩ := common_offset h
    exact ⟨rfl,recover_power x y n k⟩
  · rintro ⟨rfl,h⟩
    exact .split (same _) h

end FrontierResearch.Diagonal
