import FrontierResearch.SoleGraph

/-! For P x y = (x x) B(x,y) with a fork headed by y, a final argument
of known rank can be recovered. Work with closed P-trees throughout. -/
namespace FrontierResearch.SoleCancel
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleBound Shape
open SoleGraph (positive deep_word rank_one R)

variable {b : Body} {s t a c : Shape} {d n : Nat} {u v x y : W}

theorem grow (h : FromY b (d+1)) (u x : W) : rank x < rank (body u x b) := by
  by_cases p : 0 < rank x
  · rw [plus h p]
    omega
  cases h
  exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt p) (ap_pos _ _)

/-- Above rank one the operator either evolves on its own or is a
partial whose single root contraction leaves a saturated operator. -/
inductive View (b : Body) (s : Shape) (u x y : W) : Prop
  | stay : SoleProof.Path (word b s) x → y = u → View b s u x y
  | fire (a : Shape) : s = .fork .x a →
      SoleProof.Path (dup (word b a)) x → y = body (word b a) u b → View b s u x y

theorem view (p : 1 < r s)
    (w : SoleProof.Path (.ap (word b s) u) (.ap x y)) : View b s u x y := by
  cases s with
  | x => cases p
  | fork l a =>
    by_cases z : l = .x
    · subst l
      simp only [r,if_true] at p
      have ha : 0 < rank (word b a) := by rw [rank_word]; omega
      rcases branch w (a := u) rfl ha (use_word b a) with ⟨rfl,rfl⟩|⟨k,g⟩
      · exact .stay .stop rfl
      · exact .fire a rfl k g
    · obtain ⟨i,j⟩ := peel w rfl rfl (deep_word z _ _) (use_word _ _)
      exact .stay i j.symm

theorem of_less {j : Nat} (p : Less j u v) : J u v := by
  obtain ⟨_,_,q⟩ := p
  exact forget q

/-- If the final ranks agree, one-sided expansion is impossible. -/
theorem paired (h : FromY b (d+1)) (ps : 1 < r s) (pt : 1 < r t)
    (pu : Uses b u) (pv : Uses b v) (eq : rank u = rank v)
    (e : D n (.ap (word b s) u) (.ap (word b t) v)) :
    (Less n (word b s) (word b t) ∧ Less n u v) ∨
    ∃ a c, s = .fork .x a ∧ t = .fork .x c ∧
      Less n (dup (word b a)) (dup (word b c)) ∧
      Less n (body (word b a) u b) (body (word b c) v b) := by
  have sat : ∀ {s : Shape}, 1 < r s → ∀ u, Deep (.ap (word b s) u) := by
    rintro (_|⟨l,a⟩) f u
    · cases f
    · exact .mk _ _ _
  obtain ⟨x,y,z,w,i,j,k,m⟩ := split_at e (sat ps u) (sat pt v)
    (b := b) ⟨use_word b s,pu⟩ ⟨use_word b t,pv⟩
  cases view ps i <;> cases view pt j
  · next l f r g => subst_vars; exact .inl ⟨lower l r k,m⟩
  · next l f c _ r g =>
      subst_vars
      have := SoleRank.invariant (of_less m) pu (in_body b (use_word b c) pv)
      have := grow h (word b c) v
      omega
  · next a _ l f r g =>
      subst_vars
      have := SoleRank.invariant (of_less m) (in_body b (use_word b a) pu) pv
      have := grow h (word b a) u
      omega
  · next a sa l f c tc r g =>
      subst_vars
      exact .inr ⟨a,c,rfl,rfl,lower l r k,m⟩

theorem sq_rank (b : Body) (s : Shape) :
    rank (dup (word b s)) = r s + 1 := by simp [dup,rank,rank_word]

theorem zero (h : r s = 0) : s = .x := by
  by_cases p : s = .x
  · exact p
  exact (Nat.ne_of_gt (positive p) h).elim

theorem tiny (p : r s ≤ 1) (q : r s = r t) : s = t := by
  by_cases z : r s = 0
  · rw [zero z,zero (q.symm.trans z)]
  rw [rank_one (by omega : 0 < r s) (by omega),rank_one (by omega : 0 < r t) (by omega)]

/-- No assumption on the number of occurrences of x in the update. -/
theorem diagonal (h : FromY b (d+1))
    (e : J (dup (word b s)) (dup (word b t))) : J (word b s) (word b t) := by
  obtain ⟨n,f⟩ := count e
  clear e
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    have eq := SoleRank.invariant (forget f)
      (show Uses b (dup _) from ⟨use_word b _,use_word b _⟩)
      (show Uses b (dup _) from ⟨use_word b _,use_word b _⟩)
    rw [sq_rank,sq_rank] at eq
    have g := Nat.succ.inj eq
    by_cases small : r s ≤ 1
    · cases tiny small g
      exact same _
    rcases paired h (Nat.lt_of_not_ge small) (by omega) (use_word _ _) (use_word _ _)
        (by rw [rank_word,rank_word,g]) f with ⟨p,_⟩|⟨a,c,i,j,k,_⟩
    · exact of_less p
    · cases i
      cases j
      obtain ⟨m,lt,q⟩ := k
      exact .split (same _) (ih m lt q)

def Tree (b : Body) (w : W) := ∃ a, w = word b a

theorem allowed (p : Tree b u) : Uses b u := by
  obtain ⟨a,rfl⟩ := p
  exact use_word b a

theorem grow_tree (p : Tree b u) (q : Tree b v) (a : Body) : Tree b (body u v a) := by
  induction a with
  | x => exact p
  | y => exact q
  | fork _ _ l r =>
    obtain ⟨i,f⟩ := l
    obtain ⟨j,g⟩ := r
    exact ⟨.fork i j,congr (congrArg W.ap f) g⟩

theorem rank_body (p : rank u = rank v) (q : rank x = rank y) (a : Body) :
    rank (body u x a) = rank (body v y a) := by
  induction a with
  | x => exact p
  | y => exact q
  | fork _ _ l r => simp only [body,rank,l,r]

/-- Recover matched operators when the final arguments have the same rank. -/
theorem operators (h : FromY b (d+1)) (p : Tree b u) (q : Tree b v)
    (l : Uses b x) (m : Uses b y) (op : rank u = rank v) (arg : rank x = rank y)
    (e : J (.ap u x) (.ap v y)) : J u v := by
  obtain ⟨s,rfl⟩ := p
  obtain ⟨t,rfl⟩ := q
  rw [rank_word,rank_word] at op
  by_cases small : r s ≤ 1
  · cases tiny small op
    exact same _
  obtain ⟨n,f⟩ := count e
  rcases paired h (Nat.lt_of_not_ge small) (by omega) l m arg f with
    ⟨k,_⟩|⟨a,c,rfl,rfl,k,_⟩
  · exact of_less k
  · exact .split (same _) (diagonal h (of_less k))

/-- Follow the y spine through any context, even when the other inputs
are distinct. The x inputs need only have matching rank. -/
theorem recover (h : FromY b (d+1)) {f : Body} {k : Nat} (path : FromY f k)
    (p : Tree b u) (q : Tree b v) (l : Tree b x) (m : Tree b y)
    (op : rank u = rank v) (arg : rank x = rank y)
    (e : J (body u x f) (body v y f)) : J x y := by
  induction path with
  | here => exact e
  | @more a _ c _ ih =>
    exact ih (operators h (grow_tree p l a) (grow_tree q m a)
      (allowed (grow_tree p l c)) (allowed (grow_tree q m c))
      (rank_body op arg a) (rank_body op arg c) e)

theorem cancel_nonbare (h : FromY b (d+1))
    (p : Tree b u) (q : Tree b v) (l : Tree b x) (m : Tree b y)
    (op : rank u = rank v) (px : 0 < rank x) (py : 0 < rank y)
    (e : J (body u x b) (body v y b)) : J x y := by
  have g := SoleRank.invariant e (allowed (grow_tree p l b)) (allowed (grow_tree q m b))
  rw [plus h px,plus h py] at g
  exact recover h h p q l m op (by omega) e

/-- Above operator rank one, corresponding children can be compared
directly at equal final rank. -/
theorem matched (h : FromY b (d+1)) (ps : 1 < r s) (pt : 1 < r t)
    (p : Tree b u) (q : Tree b v) (eq : rank u = rank v)
    (e : J (.ap (word b s) u) (.ap (word b t) v)) :
    J (word b s) (word b t) ∧ J u v := by
  obtain ⟨n,f⟩ := count e
  rcases paired h ps pt (allowed p) (allowed q) eq f with ⟨k,m⟩|⟨a,c,rfl,rfl,k,m⟩
  · exact ⟨of_less k,of_less m⟩
  · have ac := diagonal h (of_less k)
    have g := SoleRank.invariant ac (use_word _ _) (use_word _ _)
    exact ⟨.split (same _) ac,
      recover h h ⟨a,rfl⟩ ⟨c,rfl⟩ p q g eq (of_less m)⟩

theorem atom (b : Body) : Tree b (loop b).atom := ⟨.x,rfl⟩

theorem next_tree (p : Tree b u) : Tree b ((loop b).next u) :=
  grow_tree (atom b) p b

theorem progress (h : FromY b (d+1)) (u : W) (i : Nat) :
    rank u ≤ rank ((loop b).state i u) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [last]
    exact Nat.le_trans ih (Nat.le_of_lt (grow h _ _))

theorem advance_rank (h : FromY b (d+1)) (u : W) (i : Nat) :
    rank u < rank ((loop b).state (i+1) u) :=
  Nat.lt_of_lt_of_le (grow h (loop b).atom u) (progress h ((loop b).next u) i)

/-- The equal initial rank fixes the relative times, even at the bare leaf. -/
theorem aligned (h : FromY b (d+1)) {i j : Nat} (p : Tree b u) (q : Tree b v)
    (eq : rank u = rank v)
    (e : J ((loop b).state i u) ((loop b).state j v)) : i = j ∧ J u v := by
  induction i generalizing j u v with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,e⟩
    | succ j =>
      have r := SoleRank.invariant (show J u _ from e) (allowed p) (state_ok (allowed q) (j+1))
      exact (Nat.ne_of_lt (advance_rank h v j) (eq.symm.trans r)).elim
  | succ i ih =>
    cases j with
    | zero =>
      have r := SoleRank.invariant (show J _ v from e) (state_ok (allowed p) (i+1)) (allowed q)
      exact (Nat.ne_of_lt (advance_rank h u i) (eq.trans r.symm)).elim
    | succ j =>
      obtain ⟨t,f⟩ := ih (j := j) (next_tree p) (next_tree q) (rank_body rfl eq b) e
      exact ⟨congrArg Nat.succ t,recover h h (atom b) (atom b) p q rfl eq f⟩

theorem cancel_P (h : FromY b (d+1))
    (e : J (S b (word b s)) (S b (word b t))) : J (word b s) (word b t) := by
  have g := SoleRank.invariant e (show Uses b _ from ⟨rfl,use_word b s⟩)
    (show Uses b _ from ⟨rfl,use_word b t⟩)
  change rank (.ap (.two _) _) = rank (.ap (.two _) _) at g
  simp only [rank,rank_word,if_true,Nat.add_right_cancel_iff] at g
  by_cases z : r s ≤ 1
  · cases tiny z g
    exact same _
  obtain ⟨n,f⟩ := count e
  rcases partials h (use_word b s) (use_word b t) (by rw [rank_word]; omega)
      (by rw [rank_word]; omega) (closed_word b s) (closed_word b t) f with p|p
  · exact of_less p
  · exact diagonal h (of_less p)

theorem cross (h : FromY b (d+1)) (p : t ≠ .x)
    (e : J (S b (word b s)) (.ap (word b t) (word b a))) : False := by
  have g := SoleRank.invariant e (show Uses b _ from ⟨rfl,use_word b s⟩)
    (show Uses b _ from ⟨use_word b t,use_word b a⟩)
  change rank (.ap (.two _) _) = _ at g
  have z := positive p
  simp only [rank,rank_word,if_true,if_neg (Nat.ne_of_gt z)] at g
  obtain ⟨n,f⟩ := count e
  exact separate h (use_word b s) (by rw [rank_word]; omega) (deep_word p b a)
      (use_word b (.fork t a)) f

/-- On each fixed final rank, application is injective in both children.
There is no normalization or bound on the input sizes. -/
theorem split_iff (h : FromY b (d+1)) (eq : r a = r c) :
    J (word b (.fork s a)) (word b (.fork t c)) ↔
      J (word b s) (word b t) ∧ J (word b a) (word b c) := by
  refine ⟨fun e => ?_,fun g => .split g.1 g.2⟩
  by_cases l : s = .x
  · subst s
    by_cases k : t = .x
    · subst t
      exact ⟨same _, cancel_P h e⟩
    exact (cross h k e).elim
  by_cases k : t = .x
  · subst t
    exact (cross h l (Traces.flip e)).elim
  have g := SoleRank.invariant e (use_word _ _) (use_word _ _)
  have ps := positive l
  have pt := positive k
  rw [rank_word,rank_word] at g
  simp only [r,if_neg (Nat.ne_of_gt ps),if_neg (Nat.ne_of_gt pt)] at g
  have rankEq : rank (word b a) = rank (word b c) := by rw [rank_word,rank_word,eq]
  by_cases low : r s = 1
  · have es := rank_one ps low
    have et := rank_one pt (by omega)
    subst s t
    obtain ⟨i,j,z⟩ := ((loop b).empty_iff rfl (word b a) (word b c)).mp e
    exact ⟨same _,(aligned h ⟨a,rfl⟩ ⟨c,rfl⟩ rankEq z).2⟩
  exact matched h (by omega : 1 < r s) (by omega : 1 < r t)
    ⟨a,rfl⟩ ⟨c,rfl⟩ rankEq e

theorem later (b : Body) (i : Nat) (s : W) :
    J ((loop b).call s) ((loop b).call ((loop b).state i s)) := by
  induction i generalizing s with
  | zero => exact same _
  | succ i ih => exact .first ((loop b).empty_step rfl s) (ih _)

theorem state_tree (p : Tree b u) (i : Nat) : Tree b ((loop b).state i u) := by
  induction i generalizing u with
  | zero => exact p
  | succ _ ih => exact ih (next_tree p)

/-- Choose *any* equal-rank times. Only one residual equality is needed. -/
theorem meeting (h : FromY b (d+1)) (p : Tree b u) (q : Tree b v)
    {i j : Nat} (eq : rank ((loop b).state i u) = rank ((loop b).state j v)) :
    J ((loop b).call u) ((loop b).call v) ↔
      J ((loop b).state i u) ((loop b).state j v) := by
  constructor
  · intro e
    have g := chain (Traces.flip (later b i u)) (chain e (later b j v))
    obtain ⟨m,k,f⟩ := ((loop b).empty_iff rfl _ _).mp g
    exact (aligned h (state_tree p i) (state_tree q j) eq f).2
  · exact fun f => ((loop b).empty_iff rfl _ _).mpr ⟨i,j,f⟩

theorem expansion (b : Body) (u v : W) :
    J (.ap (S b u) v) (.ap (dup u) (body u v b)) := .first (.two _ _ _) (same _)

/-- If neither stored first argument is bare, a pair of root steps leaves
exactly two comparisons. The first is of the stored inputs themselves. -/
theorem reduce (h : FromY b (d+1)) (ps : 0 < r s) (pt : 0 < r t) :
    J (.ap (S b (word b s)) u) (.ap (S b (word b t)) v) ↔
      J (word b s) (word b t) ∧ J (body (word b s) u b) (body (word b t) v b) := by
  constructor
  · intro e
    have f := chain (Traces.flip (expansion _ _ _)) (chain e (expansion _ _ _))
    have g := strip f rfl rfl (diag (by rw [rank_word]; exact ps))
      (diag (by rw [rank_word]; exact pt))
      (show Uses b (dup (word b s)) from ⟨use_word _ _,use_word _ _⟩)
      (show Uses b (dup (word b t)) from ⟨use_word _ _,use_word _ _⟩)
    exact ⟨diagonal h g.1,g.2⟩
  · rintro ⟨k,m⟩
    exact .first (.two _ _ _) (.second (.two _ _ _) (.split (.split k k) m))

theorem both_nonbare (h : FromY b (d+1)) (ps : 0 < r s) (pt : 0 < r t)
    (p : Tree b u) (q : Tree b v) (l : 0 < rank u) (m : 0 < rank v) :
    J (.ap (S b (word b s)) u) (.ap (S b (word b t)) v) ↔
      J (word b s) (word b t) ∧ J u v := by
  constructor
  · intro e
    obtain ⟨k,f⟩ := (reduce h ps pt).mp e
    exact ⟨k,cancel_nonbare h ⟨s,rfl⟩ ⟨t,rfl⟩ p q
      (SoleRank.invariant k (use_word _ _) (use_word _ _)) l m f⟩
  · rintro ⟨k,f⟩
    exact .split (.split (same _) k) f

def input (b : Body) (s : Shape) := s.fill Mix.app (.binary (loop b).code)

theorem readback (b s) : closed (input b s) = word b s := by
  induction s with
  | x => rfl
  | fork _ _ l r => exact congr (congrArg W.ap l) r

theorem equality (b s t) :
    Equal (input b s) (input b t) ↔ J (word b s) (word b t) := by
  rw [mixed_iff,readback,readback]

theorem cancellation (h : FromY b (d+1)) (eq : r a = r c) :
    Equal (input b (.fork s a)) (input b (.fork t c)) ↔
      Equal (input b s) (input b t) ∧ Equal (input b a) (input b c) := by
  rw [equality,equality,equality]
  exact split_iff h eq

/-- Mixed update (y (y x)) y from the unbounded example. -/
def exampleBody : Body := .fork (.fork .y (.fork .y .x)) .y

theorem examplePath : FromY exampleBody (1+1) := .more (.more .here)

theorem exampleSplit (s t) :
    Equal (input exampleBody (.fork (.fork .x s) .x))
      (input exampleBody (.fork (.fork .x t) .x)) ↔
    Equal (input exampleBody s) (input exampleBody t) := by
  rw [cancellation examplePath rfl,equality,equality,equality]
  exact ⟨fun g => cancel_P examplePath g.1,fun g => ⟨.split (same _) g,same _⟩⟩

theorem exampleNo :
    ¬ Equal (input exampleBody (.fork R (.fork .x R)))
      (input exampleBody (.fork R (.fork R .x))) := by
  rw [cancellation examplePath (show r (.fork .x R) = r (.fork R .x) from rfl)]
  intro g
  exact cross examplePath (by decide : R ≠ .x) ((equality _ _ _).mp g.2)

/-- Without the rank check even a single update defeats splitting. -/
theorem exampleOffset :
    let u := (loop exampleBody).atom
    let v := (loop exampleBody).next u
    J ((loop exampleBody).call u) ((loop exampleBody).call v) ∧ ¬ J u v := by
  refine ⟨later exampleBody 1 _,fun g => ?_⟩
  exact Nat.ne_of_lt (grow examplePath _ _)
    (SoleRank.invariant g (allowed (atom _)) (allowed (next_tree (atom _))))

end FrontierResearch.SoleCancel
