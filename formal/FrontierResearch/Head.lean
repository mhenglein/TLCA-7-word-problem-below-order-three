import FrontierResearch.ChurchRosser

/-! Open applicative words. Proofs may inspect only the two inputs and
a fresh variable. A saturated step on the head leaves the other arguments alone. -/
namespace FrontierResearch.Head
open Lambda Substitution

inductive W where
  | var (i : Nat)
  | one (a : Shape)
  | two (b : Body)
  | ap (l r : W)
  deriving DecidableEq

def closed : Mix → W
  | .unary a => .one a
  | .binary b => .two b
  | .app l r => .ap (closed l) (closed r)

def W.term : W → Tm
  | .var i => .var i
  | .one a => bindOne a
  | .two b => .lam (.lam (b.atArgs (.var 1) (.var 0)))
  | .ap l r => .ap l.term r.term

theorem closed_term (s : Mix) : (closed s).term = s.term := by
  induction s with
  | unary | binary => rfl
  | app _ _ l r => simp only [closed, W.term, Mix.term, l, r]

def body (s t : W) : Body → W
  | .x => s
  | .y => t
  | .fork l r => .ap (body s t l) (body s t r)

def W.map (ρ : Nat → W) : W → W
  | .var i => ρ i
  | .one a => .one a
  | .two b => .two b
  | .ap l r => .ap (l.map ρ) (r.map ρ)

def W.up (k : Nat) (s : W) := s.map fun i => .var (if i < k then i else i+1)
def W.sub (k : Nat) (s u : W) :=
  s.map fun i => if i = k then u else .var (if i < k then i else i-1)

/-- Free indices are shifted so that the last argument is fresh. -/
def probe (s : W) := W.ap (s.up 0) (.var 0)

theorem up_ap (k : Nat) (s t : W) :
    (W.ap s t).up k = .ap (s.up k) (t.up k) := rfl

theorem sub_ap (k : Nat) (u s t : W) :
    (W.ap s t).sub k u = .ap (s.sub k u) (t.sub k u) := rfl

theorem sub_up (s u : W) (k : Nat) : (s.up k).sub k u = s := by
  induction s with
  | var i =>
    by_cases h : i < k
    · simp [W.up, W.sub, W.map, h, Nat.ne_of_lt h]
    · simp [W.up, W.sub, W.map, h, show i+1 ≠ k by omega, show ¬ i+1 < k by omega]
  | one | two => rfl
  | ap _ _ l r => simp only [up_ap, sub_ap, l, r]

theorem probe_up (s : W) (k : Nat) :
    (probe s).up (k+1) = probe (s.up k) := by
  suffices (s.up 0).up (k+1) = (s.up k).up 0 by
    simp only [probe, up_ap, this]
    rfl
  induction s with
  | var i => by_cases h : i < k <;> simp [W.up, W.map, h]
  | one | two => rfl
  | ap _ _ l r => simp only [up_ap, l, r]

theorem probe_sub (s u : W) (k : Nat) :
    (probe s).sub (k+1) (u.up 0) = probe (s.sub k u) := by
  suffices (s.up 0).sub (k+1) (u.up 0) = (s.sub k u).up 0 by
    simp only [probe, sub_ap, this]
    rfl
  induction s with
  | var i =>
    rcases Nat.lt_trichotomy i k with h | h | h
    · simp [W.up, W.sub, W.map, h, Nat.ne_of_lt h]
    · subst i; simp [W.up, W.sub, W.map]
    · simp [W.up, W.sub, W.map, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h),
        show i-1+1 = i by omega]
  | one | two => rfl
  | ap _ _ l r => simp only [up_ap, sub_ap, l, r]

theorem probe_cancel (s u : W) : (probe s).sub 0 u = .ap s u := by
  rw [probe, sub_ap, sub_up]
  rfl

inductive Ready : W → Prop where
  | one (a) : Ready (.one a)
  | two (b) : Ready (.two b)
  | partialTwo (b x) : Ready (.ap (.two b) x)

inductive Move : W → W → Prop where
  | one (a x) : Move (.ap (.one a) x) (a.fill W.ap x)
  | two (b x y) : Move (.ap (.ap (.two b) x) y) (body x y b)
  | left : Move s t → Move (.ap s u) (.ap t u)

/-- The four options. There are two directions for a forward head move. -/
inductive J : W → W → Prop where
  | var (i) : J (.var i) (.var i)
  | split : J s t → J u v → J (.ap s u) (.ap t v)
  | first : Move s s' → J s' t → J s t
  | second : Move t t' → J s t' → J s t
  | test : Ready s ∨ Ready t → J (probe s) (probe t) → J s t

theorem Move.map (h : Move s t) (ρ : Nat → W) : Move (s.map ρ) (t.map ρ) := by
  induction h with
  | one a x =>
    have e : (a.fill W.ap x).map ρ = a.fill W.ap (x.map ρ) := by
      induction a with
      | x => rfl
      | fork _ _ l r => simp only [Shape.fill, W.map, l, r]
    rw [e]
    exact .one _ _
  | two b x y =>
    have e : (body x y b).map ρ = body (x.map ρ) (y.map ρ) b := by
      induction b with
      | x | y => rfl
      | fork _ _ l r => simp only [body, W.map, l, r]
    rw [e]
    exact .two _ _ _
  | left _ ih => exact .left ih

theorem Ready.map (h : Ready s) (ρ : Nat → W) : Ready (s.map ρ) := by
  cases h with
  | one => exact .one _
  | two => exact .two _
  | partialTwo => exact .partialTwo _ _

theorem Ready.stuck (r : Ready s) (m : Move s t) : False := by
  cases r <;> cases m
  rename_i p
  cases p

theorem Move.deterministic (h : Move s t) (g : Move s u) : t = u := by
  induction h generalizing u with
  | one =>
    cases g with
    | one => rfl
    | left p => cases p
  | two =>
    cases g with
    | two => rfl
    | left p => exact ((Ready.partialTwo _ _).stuck p).elim
  | left p ih =>
    cases g with
    | one => cases p
    | two => exact ((Ready.partialTwo _ _).stuck p).elim
    | left q => rw [ih q]

theorem J.sub (h : J s t) (k : Nat) (i : Nat) :
    J (s.sub k (.var i)) (t.sub k (.var i)) := by
  induction h generalizing k i with
  | var j =>
    simp only [W.sub, W.map]
    split <;> exact .var _
  | split _ _ l r => exact .split (l k i) (r k i)
  | first p _ ih => exact .first (p.map _) (ih k i)
  | second p _ ih => exact .second (p.map _) (ih k i)
  | test p _ ih =>
    refine .test (p.imp (fun r => r.map _) (fun r => r.map _)) ?_
    rw [← probe_sub, ← probe_sub]
    exact ih (k+1) (i+1)

theorem Ready.before (h : Ready (probe s)) : Ready s := by
  cases s <;> cases h
  exact .two _

theorem Move.before (h : Move (probe s) t) :
    Ready s ∨ ∃ u, Move s u ∧ t = probe u := by
  have casesHead {l r : W} (m : Move (.ap l r) t) :
      Ready l ∨ ∃ u, Move l u ∧ t = .ap u r := by
    cases m with
    | one => exact .inl (.one _)
    | two => exact .inl (.partialTwo _ _)
    | left p => exact .inr ⟨_, p, rfl⟩
  rcases casesHead h with ready | ⟨u, m, rfl⟩
  · have r : Ready ((s.up 0).sub 0 (.var 0)) := ready.map _
    rw [sub_up] at r
    exact .inl r
  · have p : Move ((s.up 0).sub 0 (.var 0)) (u.sub 0 (.var 0)) := m.map _
    rw [sub_up] at p
    have q : Move (s.up 0) ((u.sub 0 (.var 0)).up 0) := p.map _
    exact .inr ⟨_, p, congrArg (fun x => W.ap x (.var 0)) (m.deterministic q)⟩

theorem peel (h : J a b) (e : a = probe s) (d : b = probe t) : J s t := by
  induction h generalizing s t with
  | var => cases e
  | split l _ _ _ =>
    obtain ⟨el, _⟩ := W.ap.inj e
    obtain ⟨er, _⟩ := W.ap.inj d
    rw [el, er] at l
    simpa only [sub_up] using l.sub 0 0
  | first p h ih =>
    subst_vars
    rcases p.before with r | ⟨u, m, a⟩
    · exact .test (.inl r) (.first p h)
    · exact .first m (ih a rfl)
  | second p h ih =>
    subst_vars
    rcases p.before with r | ⟨u, m, b⟩
    · exact .test (.inr r) (.second p h)
    · exact .second m (ih rfl b)
  | test p h _ =>
    subst_vars
    exact .test (p.imp Ready.before Ready.before) (.test p h)

theorem J.unprobe (h : J (probe s) (probe t)) : J s t :=
  peel h rfl rfl

theorem term_up (s : W) (k : Nat) : (s.up k).term = lift k s.term := by
  induction s generalizing k with
  | var => rfl
  | ap _ _ l r => simp only [up_ap, W.term, lift, l, r]
  | one a =>
    change bindOne a = lift k (bindOne a)
    simp only [bindOne, lift, Tm.lam.injEq]
    induction a with
    | x => rfl
    | fork _ _ l r => simp only [Shape.fill, lift, ← l, ← r]
  | two b =>
    simp only [W.up, W.map, W.term, lift, Tm.lam.injEq]
    induction b with
    | x | y => rfl
    | fork _ _ l r => simp only [Body.atArgs, lift, ← l, ← r]

theorem term_probe (s : W) :
    (probe s).term = .ap (lift 0 s.term) (.var 0) := by
  rw [probe, W.term, term_up]
  rfl

theorem Move.steps (p : Move s t) : Steps s.term t.term := by
  induction p with
  | one a x =>
    have e : (a.fill W.ap x).term = subst 0 x.term (a.fill Tm.ap (.var 0)) := by
      induction a with
      | x => rfl
      | fork _ _ l r => simp only [Shape.fill, W.term, subst, l, r]
    rw [e]
    exact .more (.beta _ _) (.refl _)
  | two b x y =>
    have e : (body x y b).term =
        subst 0 y.term (subst 1 (lift 0 x.term) (b.atArgs (.var 1) (.var 0))) := by
      induction b with
      | x => exact (cancel x.term y.term 0).symm
      | y => rfl
      | fork _ _ l r => simp only [body, W.term, Body.atArgs, subst, l, r]
    rw [e]
    exact .more (.left (.beta _ _)) (.more (.beta _ _) (.refl _))
  | left _ ih => exact ih.app (.refl _)

theorem J.sound (h : J s t) : Convert s.term t.term := by
  induction h with
  | var => exact .path (.refl _)
  | split _ _ l r =>
    obtain ⟨_, a, b⟩ := (ChurchRosser.convert_iff_join _ _).mp l
    obtain ⟨_, c, d⟩ := (ChurchRosser.convert_iff_join _ _).mp r
    exact Join.convert ⟨_, a.app c, b.app d⟩
  | first p _ ih => exact .trans (.path p.steps) ih
  | second p _ ih => exact .trans ih (.symm (.path p.steps))
  | test _ _ ih =>
    rw [term_probe, term_probe] at ih
    obtain ⟨_, a, b⟩ := (ChurchRosser.convert_iff_join _ _).mp ih
    have j := Join.convert ⟨_, ChurchRosser.under_steps a, ChurchRosser.under_steps b⟩
    exact .trans (.symm (.path (.more (.eta _) (.refl _))))
      (.trans j (.path (.more (.eta _) (.refl _))))

end FrontierResearch.Head
