import FrontierResearch

namespace FrontierResearch.Lambda

/-- Index 0 denotes the innermost binder. Terms in conversions need not be closed. -/
inductive Tm where
  | var (i : Nat)
  | ap (f t : Tm)
  | lam (body : Tm)
  deriving DecidableEq

open Tm

def lift (k : Nat) : Tm → Tm
  | var i => var (if i < k then i else i+1)
  | ap f t => ap (lift k f) (lift k t)
  | lam m => lam (lift (k+1) m)

def subst (k : Nat) (u : Tm) : Tm → Tm
  | var i => if i = k then u else var (if i < k then i else i-1)
  | ap f t => ap (subst k u f) (subst k u t)
  | lam m => lam (subst (k+1) (lift 0 u) m)

inductive Step : Tm → Tm → Prop where
  | beta (m u) : Step (ap (lam m) u) (subst 0 u m)
  | eta (m) : Step (lam (ap (lift 0 m) (var 0))) m
  | left : Step s t → Step (ap s u) (ap t u)
  | right : Step s t → Step (ap u s) (ap u t)
  | under : Step s t → Step (lam s) (lam t)

inductive Steps : Tm → Tm → Prop where
  | refl (t) : Steps t t
  | more : Step s t → Steps t u → Steps s u

def Join (s t : Tm) := ∃ u, Steps s u ∧ Steps t u

inductive Convert : Tm → Tm → Prop where
  | path : Steps s t → Convert s t
  | symm : Convert s t → Convert t s
  | trans : Convert s t → Convert t u → Convert s u

theorem Join.convert (h : Join s t) : Convert s t := by
  obtain ⟨_, l, r⟩ := h
  exact .trans (.path l) (.symm (.path r))

inductive Body where
  | x | y
  | fork (l r : Body)
  deriving DecidableEq

def Body.atArgs (x y : Tm) : Body → Tm
  | .x => x
  | .y => y
  | .fork l r => ap (l.atArgs x y) (r.atArgs x y)

inductive Mix where
  | unary (a : Shape)
  | binary (b : Body)
  | app (l r : Mix)
  deriving DecidableEq

def bindOne (a : Shape) := lam (a.fill ap (var 0))

def Mix.term : Mix → Tm
  | .unary a => bindOne a
  | .binary b => lam (lam (b.atArgs (var 1) (var 0)))
  | .app l r => ap l.term r.term

/-- The input predicate for TLCA 7. -/
def Equal (s t : Mix) := Convert s.term t.term

def I := Mix.unary .x
def K := Mix.binary .x
def A := Mix.binary (.fork .x .y)
def M := Mix.unary (.fork .x .x)
def L := Mix.binary (.fork .x (.fork .y .y))

theorem eta_example : Equal A I :=
  .path (.more (.under (.eta (var 0))) (.refl _))

theorem erase_example : Equal (.app (.app K I) (.app M M)) I :=
  .path (.more (.left (.beta _ _)) (.more (.beta _ _) (.refl _)))

theorem lark_example : Equal (.app (.app L M) I) (.app M (.app I I)) :=
  .path (.more (.left (.beta _ _)) (.more (.beta _ _) (.refl _)))

theorem partial_example : Equal (.app K I) (.binary .y) :=
  .path (.more (.beta _ _) (.refl _))

def embed : Word → Mix
  | .atom a => .unary a
  | .app s t => .app (embed s) (embed t)

def tr (w) := (embed w).term

theorem tr_fill (a : Shape) (w : Word) :
    tr (a.fill Word.app w) = subst 0 (tr w) (a.fill ap (var 0)) := by
  induction a with
  | x => rfl
  | fork l r il ir =>
    change ap (tr _) (tr _) = ap _ _
    rw [il, ir]

theorem shape_inj (a b : Shape)
    (h : a.fill ap (var 0) = b.fill ap (var 0)) : a = b := by
  induction a generalizing b with
  | x => cases b <;> simp_all [Shape.fill]
  | fork _ _ il ir =>
    cases b <;> simp only [Shape.fill, Tm.ap.injEq, reduceCtorEq] at h
    · rw [il _ h.1, ir _ h.2]

theorem tr_inj (s t : Word) (h : tr s = tr t) : s = t := by
  induction s generalizing t with
  | atom a =>
    cases t with
    | atom b => rw [shape_inj a b (Tm.lam.inj h)]
    | app => cases h
  | app _ _ il ir =>
    cases t with
    | atom => cases h
    | app => rw [il _ (Tm.ap.inj h).1, ir _ (Tm.ap.inj h).2]

theorem body_stuck (a : Shape) (h : Step (a.fill ap (var 0)) t) : False := by
  induction a generalizing t with
  | x => cases h
  | fork l r il ir =>
    cases l <;> simp only [Shape.fill] at h <;> cases h
    all_goals first | exact il (by assumption) | exact ir (by assumption)

theorem no_lift (a : Shape) (m : Tm) : a.fill ap (var 0) ≠ lift 0 m := by
  induction a generalizing m with
  | x => cases m <;> simp [Shape.fill, lift]
  | fork l r il ir =>
    cases m <;> simp [Shape.fill, lift]
    exact fun e => (il _ e).elim

theorem atom_stuck (a : Shape) (h : Step (bindOne a) t) : False := by
  cases a with
  | x => cases h with | under h => cases h
  | fork l r =>
    unfold bindOne at h
    rw [Shape.fill] at h
    generalize e : l.fill ap (var 0) = f at h
    generalize d : r.fill ap (var 0) = u at h
    cases h with
    | eta => exact no_lift l _ e
    | under h =>
      rw [← e, ← d] at h
      exact body_stuck (.fork l r) h


theorem reflect_step (w : Word) (h : Step (tr w) t) :
    ∃ v, tr v = t ∧ Conv w v := by
  induction w generalizing t with
  | atom a => exact (atom_stuck a h).elim
  | app l r il ir =>
    change Step (ap (tr l) (tr r)) t at h
    generalize e : tr l = f at h
    cases h with
    | beta =>
      cases l with
      | atom a =>
        cases e
        exact ⟨_, tr_fill a r, .beta a r⟩
      | app => cases e
    | left h =>
      rw [← e] at h
      obtain ⟨v, rfl, hv⟩ := il h
      exact ⟨.app v r, rfl, .app hv (.refl _)⟩
    | right h =>
      obtain ⟨v, rfl, hv⟩ := ir h
      subst f
      exact ⟨.app l v, rfl, .app (.refl _) hv⟩

theorem reflect_path (h : Steps s t) (w : Word) (e : tr w = s) :
    ∃ v, tr v = t ∧ Conv w v := by
  induction h generalizing w with
  | refl => exact ⟨w, e, .refl _⟩
  | more h _ ih =>
    rw [← e] at h
    obtain ⟨v, ev, hv⟩ := reflect_step w h
    obtain ⟨u, eu, hu⟩ := ih v ev
    exact ⟨u, eu, hv.trans hu⟩

theorem join_code (h : Join (tr u) (tr v)) : code u = code v := by
  obtain ⟨_, l, r⟩ := h
  obtain ⟨a, ea, ha⟩ := reflect_path l u rfl
  obtain ⟨b, eb, hb⟩ := reflect_path r v rfl
  cases tr_inj a b (ea.trans eb.symm)
  exact (invariant ha).trans (invariant hb).symm


/-- Parallel unary contractions, including a root contraction with a reducing argument. -/
inductive Par : Word → Word → Prop where
  | atom (a) : Par (.atom a) (.atom a)
  | app : Par s t → Par u v → Par (.app s u) (.app t v)
  | beta (a : Shape) : Par u v → Par (.app (.atom a) u) (a.fill Word.app v)

theorem Par.refl (w) : Par w w := by
  induction w with
  | atom => exact .atom _
  | app _ _ l r => exact .app l r

theorem Par.copy (h : Par u v) (a : Shape) :
    Par (a.fill Word.app u) (a.fill Word.app v) := by
  induction a with
  | x => exact h
  | fork _ _ l r => exact .app l r

def dev : Word → Word
  | .atom a => .atom a
  | .app (.atom a) u => a.fill Word.app (dev u)
  | .app (.app s t) u => .app (dev (.app s t)) (dev u)

theorem triangle (h : Par s t) : Par t (dev s) := by
  induction h with
  | atom => exact .atom _
  | @app s t u v hl _ il ir =>
    cases s with
    | atom => cases hl; exact .beta _ ir
    | app => exact .app il ir
  | beta a _ ih => exact ih.copy a

inductive Chain : Word → Word → Prop where
  | refl (w) : Chain w w
  | more : Par u v → Chain v w → Chain u w

theorem Chain.trans (h : Chain s t) (k : Chain t u) : Chain s u := by
  induction h with
  | refl => exact k
  | more a _ ih => exact .more a (ih k)

theorem strip (h : Chain s t) (k : Par s u) : ∃ v, Par t v ∧ Chain u v := by
  induction h generalizing u with
  | refl => exact ⟨_, k, .refl _⟩
  | more a _ ih =>
    obtain ⟨_, l, r⟩ := ih (triangle a)
    exact ⟨_, l, .more (triangle k) r⟩

theorem diamond (h : Chain s t) (k : Chain s u) : ∃ v, Chain t v ∧ Chain u v := by
  induction k generalizing t with
  | refl => exact ⟨_, .refl _, h⟩
  | more a _ ih =>
    obtain ⟨_, l, r⟩ := strip h a
    obtain ⟨_, p, q⟩ := ih r
    exact ⟨_, .more l p, q⟩

theorem Chain.app (h : Chain s t) (k : Chain u v) : Chain (.app s u) (.app t v) := by
  induction h with
  | refl =>
    induction k with
    | refl => exact .refl _
    | more a _ ih => exact .more (.app (.refl _) a) ih
  | more a _ ih => exact .more (.app a (.refl _)) ih

theorem confluence (h : Conv s t) : ∃ v, Chain s v ∧ Chain t v := by
  induction h with
  | refl => exact ⟨_, .refl _, .refl _⟩
  | symm _ ih =>
    obtain ⟨_, l, r⟩ := ih
    exact ⟨_, r, l⟩
  | trans _ _ il ir =>
    obtain ⟨_, a, b⟩ := il
    obtain ⟨_, c, d⟩ := ir
    obtain ⟨_, p, q⟩ := diamond b c
    exact ⟨_, a.trans p, d.trans q⟩
  | app _ _ il ir =>
    obtain ⟨_, a, b⟩ := il
    obtain ⟨_, c, d⟩ := ir
    exact ⟨_, a.app c, b.app d⟩
  | beta => exact ⟨_, .more (.beta _ (.refl _)) (.refl _), .refl _⟩

theorem Steps.trans (h : Steps s t) (k : Steps t u) : Steps s u := by
  induction h with
  | refl => exact k
  | more a _ ih => exact .more a (ih k)

theorem Steps.app (h : Steps s t) (k : Steps u v) : Steps (ap s u) (ap t v) := by
  induction h with
  | refl =>
    induction k with
    | refl => exact .refl _
    | more a _ ih => exact .more (.right a) ih
  | more a _ ih => exact .more (.left a) ih

theorem Par.steps (h : Par s t) : Steps (tr s) (tr t) := by
  induction h with
  | atom => exact .refl _
  | app _ _ l r => exact l.app r
  | beta a _ ih =>
    rw [tr_fill]
    exact ((Steps.refl (bindOne a)).app ih).trans (.more (.beta _ _) (.refl _))

theorem Chain.steps (h : Chain s t) : Steps (tr s) (tr t) := by
  induction h with
  | refl => exact .refl _
  | more a _ ih => exact a.steps.trans ih

theorem unary_join (u v : Word) :
    decide (code u = code v) = true ↔ Join (tr u) (tr v) := by
  constructor
  · intro e
    obtain ⟨w, l, r⟩ := confluence ((compare_iff u v).mp e)
    exact ⟨tr w, l.steps, r.steps⟩
  · intro h
    exact decide_eq_true (join_code h)

theorem unary_sound (e : decide (code u = code v) = true) :
    Equal (embed u) (embed v) := ((unary_join u v).mp e).convert

end FrontierResearch.Lambda
