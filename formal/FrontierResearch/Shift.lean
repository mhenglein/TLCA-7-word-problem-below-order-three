import FrontierResearch.Traces

/-! Two recursive heads. One duplicates a leaf, the other duplicates
the entire argument. Finite head proofs force alignment of bit streams. -/
namespace FrontierResearch.Shift
open Lambda Head Traces

theorem same (s : W) : J s s := complete (.path (.refl _))
theorem flip (p : J s t) : J t s := complete (.symm p.sound)
theorem chain (p : J s t) (q : J t u) : J s u := complete (.trans p.sound q.sound)

def D (s : W) := W.ap s s
def loop := D (.one (.fork .x .x))
def ident := W.one .x
def tag (p q : W) : W := .ap (.ap (.ap loop p) q) ident

theorem loop_move : Move loop loop := .one (.fork .x .x) _
theorem tag_move (p q) : Move (tag p q) (tag p q) :=
  .left (.left (.left loop_move))

theorem split_loop (e : J s t) (l : s = .ap f x) (r : t = .ap g y)
    (a : Move f f) (b : Move g g) : J f g ∧ J x y := by
  induction e with
  | var => cases l
  | split p q =>
    cases l
    cases r
    exact ⟨p, q⟩
  | first m _ ih =>
    subst_vars
    exact ih (m.deterministic (.left a)) rfl
  | second m _ ih =>
    subst_vars
    exact ih rfl (m.deterministic (.left b))
  | test h =>
    subst_vars
    exact (h.elim (fun k => k.stuck (.left a)) (fun k => k.stuck (.left b))).elim

theorem tag_iff : J (tag p r) (tag q s) ↔ J p q ∧ J r s := by
  constructor
  · intro h
    have e := (split_loop h rfl rfl (.left (.left loop_move)) (.left (.left loop_move))).1
    have f := split_loop e rfl rfl (.left loop_move) (.left loop_move)
    exact ⟨(split_loop f.1 rfl rfl loop_move loop_move).2, f.2⟩
  · rintro ⟨a, b⟩
    exact .split (.split (.split (same _) a) b) (same _)

/-- No member of a family admitting another head step forever equals I. -/
theorem not_ident {P : W → Prop} (next : ∀ ⦃s⦄, P s → ∃ t, Move s t ∧ P t)
    (p : P s) : ¬ J ident s := by
  have noVar {u v} (e : J u v) : ∀ {w}, P w → u = .ap w (.var 0) → v = .var 0 → False := by
    induction e with
    | var => intro _ _ l; cases l
    | split => intro _ _ _ r; cases r
    | first m _ ih =>
      intro w a l r
      subst_vars
      obtain ⟨t, n, b⟩ := next a
      exact ih b (m.deterministic (.left n)) rfl
    | second m => intro _ _ _ r; subst_vars; cases m
    | test ready =>
      intro w a l r
      subst_vars
      obtain ⟨_, n, _⟩ := next a
      cases ready with
      | inl h => exact h.stuck (.left n)
      | inr h => cases h
  intro e
  have a : J (.ap s (.var 0)) (.ap ident (.var 0)) := .split (flip e) (.var _)
  have b : J (.ap ident (.var 0)) (.var 0) := .first (.one .x _) (.var _)
  exact noVar (chain a b) p rfl rfl

def fixBody : Body := .fork .y (.fork (.fork .x .x) .y)
def leafBody : Body := .fork (.fork .x .y) (.fork .x .y)
def outerBody : Body := .fork .x (.fork .y .y)
def recHead (b : Body) := W.ap (D (.two fixBody)) (.two b)
def h := recHead leafBody
def g := recHead outerBody
def h' := W.ap (.two leafBody) h
def g' := W.ap (.two outerBody) g

theorem h_first (t) : Move (.ap h t) (.ap h' t) := .left (.two fixBody _ _)
theorem h_second (t) : Move (.ap h' t) (D (.ap h t)) := .two leafBody _ _
theorem g_first (t) : Move (.ap g t) (.ap g' t) := .left (.two fixBody _ _)
theorem g_second (t) : Move (.ap g' t) (.ap g (D t)) := .two outerBody _ _

abbrev Bits := Nat → Bool
abbrev Reading := Bits → W
def tailBits (a : Bits) : Bits := fun i => a (i+1)
def branch (l r : Reading) (a : Bits) :=
  if a 0 then r (tailBits a) else l (tailBits a)

inductive Tree : W → Reading → Prop where
  | leaf (p q) : Tree (.ap h (tag p q)) (fun _ => tag p q)
  | next (p q) : Tree (.ap h' (tag p q)) (fun _ => tag p q)
  | fork : Tree s l → Tree t r → Tree (.ap s t) (branch l r)

theorem Tree.move (a : Tree s f) : ∃ t, Move s t ∧ Tree t f := by
  induction a with
  | leaf => exact ⟨_, h_first _, .next _ _⟩
  | next p q =>
    have e : branch (fun _ => tag p q) (fun _ => tag p q) = (fun _ => tag p q) := by
      funext x
      simp [branch]
    exact ⟨_, h_second _, e ▸ Tree.fork (.leaf p q) (.leaf p q)⟩
  | fork _ r ih =>
    obtain ⟨_, m, b⟩ := ih
    exact ⟨_, .left m, .fork b r⟩

theorem Tree.not_ready (a : Tree s f) : ¬ Ready s := by
  obtain ⟨_, m, _⟩ := a.move
  exact fun r => r.stuck m

theorem Tree.not_I (a : Tree s f) : ¬ J ident s :=
  not_ident (P := fun t => Tree t f) (fun _ p => p.move) a

theorem tag_not_I (p q) : ¬ J ident (tag p q) :=
  not_ident (P := fun t => t = tag p q) (by rintro _ rfl; exact ⟨_, tag_move _ _, rfl⟩) rfl

theorem tag_tree (e : J s t) (eq : s = tag p q) (a : Tree t f) : False := by
  induction e with
  | var => cases eq
  | split _ right =>
    cases eq
    cases a with
    | leaf | next => exact tag_not_I _ _ right
    | fork _ r => exact r.not_I right
  | first m _ ih =>
    subst_vars
    exact ih (m.deterministic (tag_move _ _)) a
  | second m _ ih =>
    obtain ⟨_, n, b⟩ := a.move
    cases m.deterministic n
    exact ih eq b
  | test r =>
    subst_vars
    exact r.elim (fun k => k.stuck (tag_move _ _)) a.not_ready

/-- Every bit stream picks equivalent labels. This uses all cases of J,
including the potential split between a leaf and a fork. -/
theorem read_equal (e : J s t) (a : Tree s f) (b : Tree t k) (x : Bits) : J (f x) (k x) := by
  induction e generalizing f k x with
  | var => cases a
  | first m _ ih =>
    obtain ⟨_, n, p⟩ := a.move
    cases m.deterministic n
    exact ih p b x
  | second m _ ih =>
    obtain ⟨_, n, p⟩ := b.move
    cases m.deterministic n
    exact ih a p x
  | test r => exact (r.elim a.not_ready b.not_ready).elim
  | split _ right il ir =>
    cases a with
    | leaf | next =>
      cases b with
      | leaf | next => exact right
      | fork _ r => exact (tag_tree right rfl r).elim
    | fork l r =>
      cases b with
      | leaf | next => exact (tag_tree (flip right) rfl r).elim
      | fork l' r' =>
        unfold branch
        split
        · exact ir r r' _
        · exact il l l' _

/-- At the outer call the second step discards one initial bit. -/
inductive Outer : W → Reading → Prop where
  | start : Tree t f → Outer (.ap g t) f
  | next : Tree t f → Outer (.ap g' t) f

def dropBits (n : Nat) (x : Bits) : Bits := fun i => x (i + n)
def Aligned (f k : Reading) := ∃ m n, ∀ x, J (f (dropBits m x)) (k (dropBits n x))

theorem Outer.not_ready (a : Outer s f) : ¬Ready s := by
  intro r
  cases a with
  | start => exact r.stuck (g_first _)
  | next => exact r.stuck (g_second _)

theorem Outer.step (a : Outer s f) (m : Move s t) :
    ∃ d, Outer t (fun x => f (dropBits d x)) := by
  cases a with
  | start p =>
    cases m.deterministic (g_first _)
    exact ⟨0, .next p⟩
  | next p =>
    cases m.deterministic (g_second _)
    have e : branch f f = (fun x => f (dropBits 1 x)) := by
      funext x
      simp [branch]
      rfl
    exact ⟨1, .start (e ▸ Tree.fork p p)⟩

theorem dropped (d n : Nat) (x : Bits) : dropBits d (dropBits n x) = dropBits (d+n) x := by
  funext i
  simp [dropBits, Nat.add_assoc]

theorem aligned (e : J s t) (a : Outer s f) (b : Outer t k) : Aligned f k := by
  induction e generalizing f k with
  | var => cases a
  | test r => exact (r.elim a.not_ready b.not_ready).elim
  | split _ right =>
    cases a with
    | start l | next l =>
      cases b with
      | start r | next r => exact ⟨0, 0, fun x => read_equal right l r x⟩
  | first m _ ih =>
    obtain ⟨d, c⟩ := a.step m
    obtain ⟨i, j, p⟩ := ih c b
    refine ⟨d+i, j, fun x => ?_⟩
    simpa only [dropped] using p x
  | second m _ ih =>
    obtain ⟨d, c⟩ := b.step m
    obtain ⟨i, j, p⟩ := ih a c
    refine ⟨i, d+j, fun x => ?_⟩
    simpa only [dropped] using p x

end FrontierResearch.Shift
