import FrontierResearch.History

/-! A mixture of arbitrary Pₘ x y = (x x) Dᵐ(y) x, where D(t) = t t.
All semantic lemmas use the four rules for full conversion. -/
namespace FrontierResearch.Tagged
open Lambda Head Traces Shift Orbit

def power : Nat → W → W
  | 0, w => w
  | n+1, w => D (power n w)

theorem power_add (i j w) : power (i + j) w = power j (power i w) := by
  induction j with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ, power, ih, power]

theorem power_congr (i) (h : J u v) : J (power i u) (power i v) := by
  induction i with
  | zero => exact h
  | succ n ih => exact .split ih ih

def squares : Nat → Body
  | 0 => .y
  | n+1 => .fork (squares n) (squares n)

def program (i : Nat) : Program := ⟨squares i, [.x]⟩
def atom (i) := (program i).atom
def core (i) := (program i).call

inductive Input where
  | leaf (i : Nat)
  | node (x y : Input)

def Input.nodes : Input → Nat
  | .leaf _ => 1
  | .node x y => x.nodes + y.nodes + 1

theorem Input.positive (x : Input) : 1 ≤ x.nodes := by
  cases x <;> simp [nodes]

def Input.mix : Input → Mix
  | .leaf i => .binary (program i).code
  | .node x y => .app x.mix y.mix

def word (x : Input) := closed x.mix

theorem word_leaf (i) : word (.leaf i) = atom i := rfl
theorem word_node (x y) : word (.node x y) = .ap (word x) (word y) := rfl

private theorem fill (i s t) : body s t (squares i) = power i t := by
  induction i with
  | zero => rfl
  | succ _ ih => exact congrArg D ih

theorem unfold_atom (i s t) :
    Move (.ap (.ap (atom i) s) t) (.ap (.ap (D s) (power i t)) s) := by
  rw [← fill i s t]
  exact .two _ _ _

theorem unfold_core (i s) :
    Move (core i s) (.ap (core i (power i s)) (atom i)) :=
  unfold_atom i (atom i) s

/-- A saturated prefix with any extra arguments, in outermost-first order. -/
def Runs (s : W) := ∃ i u a, s = attach (core i u) a

def Call (s : W) := ∃ t, J s t ∧ Runs t

theorem Runs.core (i s) : Runs (Tagged.core i s) := ⟨i,s,[],rfl⟩
theorem Runs.ap (r : Runs s) (t) : Runs (.ap s t) := by
  obtain ⟨i,u,a,rfl⟩ := r
  exact ⟨i,u,t :: a,rfl⟩

theorem Runs.step (r : Runs s) : ∃ t, Move s t ∧ Runs t := by
  obtain ⟨i,u,a,rfl⟩ := r
  exact ⟨_, (program i).step_list u a, i, _, _, rfl⟩

theorem Runs.call (r : Runs s) : Call s := ⟨s,same _,r⟩

theorem Call.of_eq (r : Call t) (e : J s t) : Call s := by
  obtain ⟨b,k,h⟩ := r
  exact ⟨b,chain e k,h⟩

theorem Call.ap (r : Call s) (t) : Call (.ap s t) := by
  obtain ⟨b,k,h⟩ := r
  exact ⟨_,.split k (same _),h.ap t⟩

private theorem peel_runs (e : J s t) (l : s = .ap a x) (r : t = .ap b y)
    (p : Runs a) (q : Runs b) : J a b ∧ J x y := by
  induction e generalizing a b with
  | var => cases l
  | split h k => cases l; cases r; exact ⟨h,k⟩
  | first m _ ih =>
    subst_vars
    obtain ⟨c,n,f⟩ := p.step
    obtain ⟨k,g⟩ := ih (m.deterministic (.left n)) rfl f q
    exact ⟨.first n k,g⟩
  | second m _ ih =>
    subst_vars
    obtain ⟨c,n,f⟩ := q.step
    obtain ⟨k,g⟩ := ih rfl (m.deterministic (.left n)) p f
    exact ⟨.second n k,g⟩
  | test h =>
    subst_vars
    obtain ⟨_,m,_⟩ := p.step
    obtain ⟨_,n,_⟩ := q.step
    exact (h.elim (fun k => k.stuck (.left m)) (fun k => k.stuck (.left n))).elim

theorem cancel (p : Call a) (q : Call b) (h : J (.ap a x) (.ap b y)) :
    J a b ∧ J x y := by
  obtain ⟨c,k,u⟩ := p
  obtain ⟨d,g,v⟩ := q
  have e := chain (.split (flip k) (same _)) (chain h (.split g (same _)))
  obtain ⟨l,r⟩ := peel_runs e rfl rfl u v
  exact ⟨chain k (chain l (flip g)),r⟩

/-- A call cannot absorb a two-argument extension unless both arguments
equal its atom. Peel off the old suffix one entry at a time. -/
private theorem extend_aux (i s) (a : List W)
    (h : J (attach (core i s) a) (.ap (.ap (attach (core i s) a) x) y)) :
    J x (atom i) ∧ J y (atom i) := by
  induction a generalizing x y with
  | nil =>
    have r := (Runs.core i s).call
    have q := (Runs.core i (power i (power i s))).call
    have m : J (core i s) (.ap (.ap (core i (power i (power i s))) (atom i)) (atom i)) :=
      .first (unfold_core i s) (.first (.left (unfold_core i _)) (same _))
    have e := cancel (r.ap x) (q.ap (atom i)) (chain (flip h) m)
    exact ⟨(cancel r q e.1).2,e.2⟩
  | cons z zs ih =>
    have r : Call (attach (core i s) zs) := Runs.call ⟨i,s,zs,rfl⟩
    have e := cancel r ((r.ap z).ap x) h
    have g := ih e.1
    exact ⟨g.2,chain (flip e.2) g.1⟩

theorem extension (r : Call s) (h : J s (.ap (.ap s x) y)) : ∃ i, J x (atom i) := by
  obtain ⟨_,k,i,t,a,rfl⟩ := r
  have e := chain (flip k) (chain h (.split (.split k (same x)) (same y)))
  exact ⟨i,(extend_aux i t a e).1⟩


private inductive Pure : W → Prop where
  | var (i) : Pure (.var i)
  | ap : Pure s → Pure t → Pure (.ap s t)

private theorem Pure.stuck (h : Pure s) (m : Move s t) : False := by
  induction m with
  | one => cases h with | ap l => cases l
  | two => cases h with | ap l => cases l with | ap k => cases k
  | left _ ih => cases h with | ap l => exact ih l

private theorem Pure.unready (h : Pure s) (r : Ready s) : False := by
  cases r with
  | one | two => cases h
  | partialTwo => cases h with | ap l => cases l

private theorem Pure.unique (e : J s t) (p : Pure s) (q : Pure t) : s = t := by
  induction e with
  | var => rfl
  | split _ _ ih jh =>
    cases p with
    | ap a b =>
      cases q with
      | ap c d => rw [ih a c, jh b d]
  | first m => exact (p.stuck m).elim
  | second m => exact (q.stuck m).elim
  | test r => exact (r.elim p.unready q.unready).elim

private theorem pure_power (i) : Pure (power i (.var 0)) := by
  induction i with
  | zero => exact .var _
  | succ j ih => exact .ap ih ih

private theorem exp_unique (i j) (e : power i (.var 0) = power j (.var 0)) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> cases e; rfl
  | succ i ih =>
    cases j with
    | zero => cases e
    | succ j => exact congrArg Nat.succ (ih j (W.ap.inj e).1)

theorem variable_exponents (e : J (power i (.var 0)) (power j (.var 0))) : i = j :=
  exp_unique _ _ (Pure.unique e (pure_power i) (pure_power j))

theorem indices (e : J (atom i) (atom j)) : i = j := by
  let u := W.var 0
  let v := W.var 1
  have h := J.split (.split e (same v)) (same u)
  have a := chain (flip (.first (unfold_atom i v u) (same _)))
    (chain h (.first (unfold_atom j v u) (same _)))
  have b (n) : Pure (.ap (.ap (D v) (power n u)) v) :=
    .ap (.ap (.ap (.var _) (.var _)) (pure_power n)) (.var _)
  exact exp_unique _ _ (W.ap.inj (W.ap.inj (Pure.unique a (b i) (b j))).1).2

theorem core_index (e : J (core i s) (core j t)) : i = j := by
  have a := chain (flip (.first (unfold_core i s) (same _)))
    (chain e (.first (unfold_core j t) (same _)))
  exact indices (cancel (Runs.core _ _).call (Runs.core _ _).call a).2

private theorem state_power (i n s) :
    (program i).state n s = power (n * i) s := by
  induction n generalizing s with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [Program.state, ih, Nat.succ_mul, Nat.add_comm, power_add]
    exact congrArg (power (n * i)) (fill i (atom i) s)

/-- This direction uses no assumption of injectivity. The same
offset is guaranteed even for open arguments. -/
theorem common_offset (e : J (core i s) (core i t)) :
    ∃ k, J (power k s) (power k t) := by
  obtain ⟨n,h,_⟩ := (History.history_iff (program i) (by simp [program]) s t).mp e
  rw [state_power, state_power] at h
  exact ⟨_,h⟩

end FrontierResearch.Tagged
