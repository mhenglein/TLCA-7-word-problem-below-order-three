import FrontierResearch.SoleMixedBound

/-! Compare a context at a high input with one of its proper subterms.
At unequal call-state ranks, comparison can restart at the whole update.
The cost drops even when the context gets larger. -/
namespace FrontierResearch.SoleSubterm
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleMixedBound

/-- A call is one constructor, even though it expands to two applications. -/
inductive Expr where
  | arg
  | join (l r : Expr)
  | call (a : Expr)

def code : Expr → Body
  | .arg => .y
  | .join l r => .fork (code l) (code r)
  | .call a => .fork (.fork .x .x) (code a)

def ht (x : Expr) := size (code x)
def val (b : Body) (s : W) (x : Expr) := body (loop b).atom s (code x)

/-- Test 1. A nontrivial call argument starts at y at depth at least k. -/
inductive Good (k : Nat) : Expr → Prop
  | arg : Good k .arg
  | join : Good k l → Good k r → Good k (.join l r)
  | call : Good k a → FromY (code a) d → (a = .arg ∨ k ≤ d) → Good k (.call a)

inductive Part (x : Expr) : Expr → Prop
  | same : Part x x
  | left : Part x l → Part x (.join l r)
  | right : Part x r → Part x (.join l r)
  | inner : Part x a → Part x (.call a)

variable {x y z l r a c B : Expr} {b : Body} {s t : W} {n i j k d : Nat}

theorem Part.trans (p : Part x y) (q : Part y z) : Part x z := by
  induction q with
  | same => exact p
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | inner _ ih => exact .inner ih

theorem Part.good (p : Part x y) (q : Good k y) : Good k x := by
  induction p with
  | same => exact q
  | left _ ih => cases q; exact ih ‹_›
  | right _ ih => cases q; exact ih ‹_›
  | inner _ ih => cases q; exact ih ‹_›

theorem fork_ht (l r) : ht (.join l r) = max (ht l) (ht r) + 1 := rfl
theorem call_ht (a) : ht (.call a) = max 1 (ht a) + 1 := rfl

theorem Part.height (p : Part x y) : ht x ≤ ht y := by
  induction p with
  | same => exact Nat.le_refl _
  | left _ ih | right _ ih => rw [fork_ht]; omega
  | inner _ ih => rw [call_ht]; omega

theorem ok (x) (p : Uses b s) : Uses b (val b s x) :=
  in_body _ (show Uses b (loop b).atom from rfl) p

theorem sat (b x) (h : Deep s) : Deep (val b s x) := by
  induction x with
  | arg => exact h
  | call => exact .mk _ _ _
  | join _ _ ih _ => exact extend ih _

theorem two (h : Deep s) : 2 ≤ rank s := by
  cases h with
  | mk l r u => rw [rigid_rank]; exact Nat.succ_le_succ (ap_pos _ _)

theorem up (b l r) (h : Deep s) :
    rank (val b s (.join l r)) = rank (val b s l) + 1 := by
  have p := two (sat b l h)
  change rank (.ap (val b s l) (val b s r)) = _
  rw [rank,if_neg (by omega)]

theorem away (b x) (hx : 0 < ht x) (h : Deep s) :
    rank (val b s x) ≤ ht x ∨ rank s < rank (val b s x) := by
  induction x with
  | arg => exact (Nat.lt_irrefl 0 hx).elim
  | call a => left; rw [call_ht]; change 2 ≤ _; omega
  | join l r ih _ =>
    rw [up b l r h,fork_ht]
    by_cases e : 0 < ht l
    · have := ih e; omega
    · cases l with
      | arg => right; exact Nat.lt_succ_self _
      | join => rw [fork_ht] at e; omega
      | call => rw [call_ht] at e; omega

theorem sat_iter (h : FromY b k) (p : Deep s) (i) : Deep ((loop b).state i s) := by
  induction i with
  | zero => exact p
  | succ i ih => rw [last]; exact deep_of h ih _

theorem advance (h : FromY b k) (p : Deep s) :
    rank ((loop b).next s) = rank s + k :=
  plus h (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two p)) _

theorem le_iter (h : FromY b k) (p : Deep s) (i) : rank s ≤ rank ((loop b).state i s) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [last,advance h (sat_iter h p i)]; omega

/-- A larger initial state s matches a positive advance from the other side. -/
def Higher (b : Body) (n : Nat) (s t : W) : Prop :=
  rank t < rank s ∧ ∃ z, Deep z ∧ Uses b z ∧ Less n ((loop b).next z) s

theorem higher (h : FromY b (d+1)) (p : Deep t) (q : Uses b t) (g : Uses b s)
    (e : Less n ((loop b).state (i+1) t) s) : Higher b n s t := by
  rw [last] at e
  have z := sat_iter h p i
  refine ⟨?_, _, z, state_ok q i, e⟩
  obtain ⟨_,_,f⟩ := e
  have a := SoleRank.invariant (forget f) (next_ok (state_ok q i)) g
  rw [advance h z] at a
  have := le_iter h p i
  omega

theorem align (h : FromY b (d+1)) (u : Deep s) (v : Deep t)
    (p : Uses b s) (q : Uses b t)
    (e : Less n ((loop b).state i s) ((loop b).state j t)) :
    Less n s t ∨ Higher b n s t ∨ Higher b n t s := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact .inl e
    | succ j =>
      obtain ⟨m,l,f⟩ := e
      exact .inr (.inl (higher h v q p (i := j) ⟨m,l,flip f⟩))
  | succ i ih =>
    cases j with
    | zero => exact .inr (.inr (higher h u p q e))
    | succ j =>
      rw [last,last] at e
      exact ih (j := j) (cancel_cost h (sat_iter h u i) (sat_iter h v j)
        (state_ok p i) (state_ok q j) e)

/-- No upper bound on either time is needed. -/
theorem cut (h : FromY b (d+1)) (u : Deep s) (v : Deep t)
    (p : Uses b s) (q : Uses b t)
    (e : D n ((loop b).call s) ((loop b).call t)) :
    Less n s t ∨ Higher b n s t ∨ Higher b n t s := by
  have g : Uses b (loop b).root := ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,l,r,_,f⟩ := split_at e (.mk _ _ _) (.mk _ _ _) ⟨g,p⟩ ⟨g,q⟩
  obtain ⟨i,rfl⟩ := route l rfl rfl
  obtain ⟨j,rfl⟩ := route r rfl rfl
  exact align h u v p q f

theorem restart (h : FromY b k) (p : Deep s) (q : Uses b s)
    (g : FromY (code x) i) (f : k ≤ i) (e : Higher b n (val b s x) t) :
    ∃ z, Deep z ∧ Uses b z ∧ rank s ≤ rank z ∧ Less n ((loop b).next z) (val b s x) := by
  obtain ⟨_,z,u,v,m⟩ := e
  refine ⟨z,u,v,?_,m⟩
  obtain ⟨_,_,a⟩ := m
  have r := SoleRank.invariant (forget a) (next_ok v) (ok x q)
  rw [advance h u,val,plus g (by have := two p; omega)] at r
  omega

theorem no_leaf (g : Part x B) (l : ht .arg < ht x) (u : Deep t)
    (h : ht B < rank s) (o : rank s ≤ rank t) (e : rank (val b t x) = rank s) : False := by
  have p := away b x l u
  have := g.height
  omega

theorem no_call (u : Deep t)
    (e : rank (val b t (.join l r)) = rank (val b s (.call a))) : False := by
  rw [up b l r u] at e
  change _ = 2 at e
  have := two (sat b l u)
  omega

theorem descend (path : FromY (code B) (d+1)) (test : Good (d+1) B)
    (g : Part x B) (p : Part y x) (f : ht y < ht x)
    (u : Deep t) (v : Deep s) (a₁ : Uses (code B) t) (a₂ : Uses (code B) s)
    (o : rank s ≤ rank t) (big : ht B < rank s)
    (e : D n (val (code B) t x) (val (code B) s y)) : False := by
  induction n using Nat.strongRecOn generalizing x y s t with
  | ind n ih =>
    have eq := SoleRank.invariant (forget e) (ok x a₁) (ok y a₂)
    have gy := p.trans g
    have wx := g.good test
    have wy := gy.good test
    cases y with
    | arg => exact no_leaf g f u big o eq
    | join l r =>
      cases x with
      | arg => exact (Nat.not_lt_zero _ f).elim
      | call => exact no_call v eq.symm
      | join a c =>
        obtain ⟨⟨i,li,el⟩,j,lj,er⟩ := children e (sat _ a u) (sat _ l v)
          (ok (.join a c) a₁) (ok (.join l r) a₂)
        cases p with
        | same => exact (Nat.lt_irrefl _ f).elim
        | left w =>
          have he := w.height
          rw [fork_ht] at he
          exact ih i li ((Part.left .same).trans g) (Part.trans (.left .same) w)
            (by omega) u v a₁ a₂ o big el
        | right w =>
          have he := w.height
          rw [fork_ht] at he
          exact ih j lj ((Part.right .same).trans g) (Part.trans (.right .same) w)
            (by omega) u v a₁ a₂ o big er
    | call c =>
      cases x with
      | arg => exact (Nat.not_lt_zero _ f).elim
      | join => exact no_call u eq
      | call a =>
        cases p with
        | same => exact (Nat.lt_irrefl _ f).elim
        | inner w =>
          have ga := (Part.inner .same).trans g
          have gc := (Part.inner .same).trans gy
          have lt := w.height
          rw [call_ht] at lt
          have ha := g.height
          rw [call_ht] at ha
          cases wx with
          | @call _ i _ pa da =>
            cases wy with
            | @call _ j _ pc _ =>
              have hi : d+1 ≤ i := by
                rcases da with rfl|h
                · change _ ≤ 0 at lt; omega
                · exact h
              rcases cut path (sat _ a u) (sat _ c v) (ok a a₁) (ok c a₂) e with
                ⟨r,k',q⟩|q|q
              · exact ih r k' ga ((Part.inner .same).trans w) (by omega) u v a₁ a₂ o big q
              · obtain ⟨_,hz,hg,ho,_,k',e'⟩ := restart path u a₁ pa hi q
                exact ih _ k' .same ga (by omega) hz u hg a₁ ho (by omega) e'
              · have hj : d+1 ≤ j := by
                  have hq := q.1
                  rw [val,val,plus pa (by have := two u; omega),
                    plus pc (by have := two v; omega)] at hq
                  omega
                obtain ⟨_,hz,hg,ho,_,k',e'⟩ := restart path v a₂ pc hj q
                exact ih _ k' .same gc (by omega) hz v hg a₂ ho big e'

/-- Full βη conversion is impossible, even on open words containing only
this binary letter and variables. The height bound is on the fixed body. -/
theorem separate (path : FromY (code B) (d+1)) (test : Good (d+1) B)
    (g : Part x B) (p : Part y x) (f : ht y < ht x)
    (u : Deep t) (v : Deep s) (a₁ : Uses (code B) t) (a₂ : Uses (code B) s)
    (o : rank s ≤ rank t) (big : ht B < rank s) :
    ¬ Convert (val (code B) t x).term (val (code B) s y).term := by
  intro e
  obtain ⟨n,q⟩ := count (Traces.complete e)
  exact descend path test g p f u v a₁ a₂ o big q

/-! Controls use a closed left comb of rank seven. -/
def tall (b : Body) : W :=
  let p := (loop b).atom
  .ap (.ap (.ap (.ap (.ap (.ap (.ap p p) p) p) p) p) p) p

theorem tall_ok (b) : Uses b (tall b) :=
  ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def nested : Expr := .join (.join .arg .arg) (.call .arg)
def sample : Expr := .join .arg (.call nested)

/-- Equal ranks and identical operators. The last arguments are both calls. -/
theorem collision :
    let b := code sample
    let s := tall b
    let t := W.ap s s
    rank (val b t sample) = rank (val b s nested) ∧
    ¬ Convert (val b t sample).term (val b s nested).term := by
  have g : Good 1 nested :=
    .join (.join .arg .arg) (.call .arg .here (.inl rfl))
  have a : Good 1 sample := .join .arg (.call g (.more (.more .here)) (.inr (by decide)))
  have z := tall_ok (code sample)
  refine ⟨rfl, separate (.more .here) a .same (.right (.inner .same)) (by decide)
    ?_ (.mk _ _ _) ⟨z,z⟩ z (by decide) (by decide)⟩
  exact .mk _ _ _

def short : Expr := .join .arg (.call .arg)
def doubled : Expr := .join short (.call short)

theorem fails_test : ¬ Good 2 doubled := by
  intro h
  cases h with
  | join _ r =>
    cases r with
    | call _ p z =>
      cases p with
      | more p =>
        cases p
        rcases z with f|f
        · cases f
        · omega

/-- Dropping the depth test genuinely breaks separation. F(s) = A(A(s))
for A(y) = y (R y), so a single head step gives the forbidden equality. -/
theorem failure :
    let b := code doubled
    let s := tall b
    let t := val b s short
    FromY b 2 ∧ Part (.call short) doubled ∧ Part (.call .arg) (.call short) ∧
    ht (.call .arg) < ht (.call short) ∧ Deep s ∧ Deep t ∧ Uses b s ∧ Uses b t ∧
    ht doubled < rank s ∧ rank s < rank t ∧
    Convert (val b t (.call short)).term (val b s (.call .arg)).term := by
  have g := tall_ok (code doubled)
  refine ⟨.more (.more .here), .right .same, .inner (.right .same), by decide,
    .mk _ _ _, .mk _ _ _, g, ok short g, by decide, by decide, ?_⟩
  exact (J.second ((loop (code doubled)).empty_step rfl (tall (code doubled)))
    (Traces.same _)).sound

end FrontierResearch.SoleSubterm
