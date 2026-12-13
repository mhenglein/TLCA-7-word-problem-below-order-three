import FrontierResearch.Substitution

/-! Parallel contraction for untyped βη, with no closure or termination hypothesis. -/
namespace FrontierResearch.ChurchRosser
open Lambda
open Tm Substitution

inductive Red : Tm → Tm → Prop where
  | var (i) : Red (.var i) (.var i)
  | ap : Red s t → Red u v → Red (.ap s u) (.ap t v)
  | lam : Red s t → Red (.lam s) (.lam t)
  | beta : Red s t → Red u v → Red (.ap (.lam s) u) (subst 0 v t)
  | eta : Red s t → Red (.lam (.ap (lift 0 s) (.var 0))) t

theorem Red.id (s) : Red s s := by
  induction s with
  | var => exact .var _
  | ap _ _ l r => exact .ap l r
  | lam _ h => exact .lam h

theorem Red.lifting (h : Red s t) (k : Nat) : Red (lift k s) (lift k t) := by
  induction h generalizing k with
  | var => exact .var _
  | ap _ _ l r => exact .ap (l k) (r k)
  | lam _ h => exact .lam (h (k+1))
  | beta _ _ l r =>
    rw [lift_subst_above _ _ (Nat.zero_le k)]
    exact .beta (l (k+1)) (r k)
  | eta _ h =>
    simp only [lift, ← lift_lift _ (Nat.zero_le k)]
    exact .eta (h k)

theorem Red.substituting (h : Red s t) (g : Red u v) (k : Nat) :
    Red (subst k u s) (subst k v t) := by
  induction h generalizing k u v with
  | var i =>
    simp only [subst]
    split
    · exact g
    · exact .var _
  | ap _ _ l r => exact .ap (l g k) (r g k)
  | lam _ h => exact .lam (h (g.lifting 0) (k+1))
  | beta _ _ l r =>
    rw [subst_subst _ _ _ (Nat.zero_le k)]
    exact .beta (l (g.lifting 0) (k+1)) (r g k)
  | eta _ h =>
    simp only [subst, ← lift_subst_below _ _ (Nat.zero_le k)]
    exact .eta (h g k)

/-- Invert a step under an inserted variable. The η case uses the inverse
of the commuting square for the two insertions. -/
theorem lower_aux (h : Red s t) (e : s = lift k a) :
    ∃ b, t = lift k b ∧ Red a b := by
  induction h generalizing a k with
  | var i =>
    cases a <;> simp only [lift, reduceCtorEq] at e
    rename_i j
    exact ⟨var j, e, .var j⟩
  | ap _ _ l r =>
    cases a <;> simp only [lift, Tm.ap.injEq, reduceCtorEq] at e
    obtain ⟨_, rfl, l'⟩ := l e.1
    obtain ⟨_, rfl, r'⟩ := r e.2
    exact ⟨_, rfl, .ap l' r'⟩
  | lam _ ih =>
    cases a <;> simp only [lift, Tm.lam.injEq, reduceCtorEq] at e
    obtain ⟨_, rfl, h'⟩ := ih e
    exact ⟨_, rfl, .lam h'⟩
  | beta _ _ l r =>
    cases a <;> simp only [lift, Tm.ap.injEq, reduceCtorEq] at e
    rename_i f u
    obtain ⟨el, er⟩ := e
    cases f <;> simp only [lift, Tm.lam.injEq, reduceCtorEq] at el
    obtain ⟨_, rfl, l'⟩ := l el
    obtain ⟨_, rfl, r'⟩ := r er
    exact ⟨_, (lift_subst_above _ _ (Nat.zero_le k)).symm, .beta l' r'⟩
  | @eta s t p ih =>
    cases a <;> simp only [lift, Tm.lam.injEq, reduceCtorEq] at e
    rename_i m
    cases m <;> simp only [lift, Tm.ap.injEq, reduceCtorEq] at e
    rename_i f u
    have ef : s = lift k (subst 0 (var 0) f) := by
      rw [lift_subst_above _ _ (Nat.zero_le k), ← e.1, cancel]
    have lf : lift 0 (subst 0 (var 0) f) = f := by
      apply lift_injective (i := k+1)
      rw [← lift_lift _ (Nat.zero_le k), ← ef, e.1]
    have eu : var 0 = u := lift_injective (i := k+1) e.2
    obtain ⟨b, et, h'⟩ := ih ef
    refine ⟨b, et, ?_⟩
    cases eu
    simpa only [lf] using Red.eta h'

theorem lower (h : Red (lift k s) t) : ∃ u, t = lift k u ∧ Red s u :=
  lower_aux h rfl

/-- A reduct of the body of an η redex either keeps its final argument,
or contracts the application when the original function was a lambda. -/
theorem eta_body (p : Red (ap (lift 0 f) (var 0)) b) :
    (∃ g, Red f g ∧ b = ap (lift 0 g) (var 0)) ∨
    (∃ t, Red f (lam t) ∧ b = t ∧ ∀ u v, Red u v → Red (ap f u) (subst 0 v t)) := by
  generalize e : lift 0 f = l at p
  cases p with
  | ap h r =>
    cases r
    cases e
    obtain ⟨g, rfl, hg⟩ := lower h
    exact .inl ⟨g, hg, rfl⟩
  | beta h r =>
    cases r
    cases f <;> simp only [lift, Tm.lam.injEq, reduceCtorEq] at e
    cases e
    obtain ⟨t, rfl, ht⟩ := lower h
    exact .inr ⟨t, .lam ht, rename t 0, fun _ _ hu => .beta ht hu⟩

theorem eta_apply (p : Red (ap (lift 0 f) (var 0)) b) (q : Red u v) :
    Red (ap f u) (subst 0 v b) := by
  rcases eta_body p with ⟨g, h, rfl⟩ | ⟨t, _, rfl, h⟩
  · simp only [subst, cancel, ↓reduceIte]
    exact .ap h q
  · exact h _ _ q

def weight : Tm → Nat
  | var _ => 1
  | ap s t => weight s + weight t + 1
  | lam s => weight s + 1

@[simp] theorem weight_lift (s : Tm) (i : Nat) : weight (lift i s) = weight s := by
  induction s generalizing i <;> simp_all [lift, weight]

def Meet (s t : Tm) := ∃ u, Red s u ∧ Red t u

theorem Meet.flip (m : Meet s t) : Meet t s := by
  obtain ⟨u, a, b⟩ := m
  exact ⟨u, b, a⟩

/-- Local induction hypothesis, for all strictly smaller sources. -/
def Below (s : Tm) := ∀ {a b c}, weight a < weight s → Red a b → Red a c → Meet b c

theorem eta_lam (ih : Below (lam (ap (lift 0 f) (var 0))))
    (p : Red f g) (q : Red (ap (lift 0 f) (var 0)) b) : Meet g (lam b) := by
  rcases eta_body q with ⟨u, h, rfl⟩ | ⟨u, h, rfl, _⟩
  · obtain ⟨v, l, r⟩ := ih (by simp [weight]; omega) p h
    exact ⟨v, l, .eta r⟩
  · exact ih (by simp [weight]; omega) p h

theorem beta_ap (ih : Below (ap (lam b) u)) (p : Red b c) (q : Red u v)
    (l : Red (lam b) t) (r : Red u w) : Meet (subst 0 v c) (ap t w) := by
  cases l with
  | lam h =>
    obtain ⟨_, a, b'⟩ := ih (by simp [weight]; omega) p h
    obtain ⟨_, x, y⟩ := ih (by simp [weight]; omega) q r
    exact ⟨_, a.substituting x 0, .beta b' y⟩
  | eta h =>
    exact ih (by simp [weight]; omega) (eta_apply p q) (.ap h r)

theorem diamond_aux (ih : Below s) (p : Red s t) (q : Red s u) : Meet t u := by
  cases p with
  | var => cases q; exact ⟨_, .var _, .var _⟩
  | lam h =>
    cases q with
    | lam k =>
      obtain ⟨_, a, b⟩ := ih (by simp [weight]) h k
      exact ⟨_, .lam a, .lam b⟩
    | eta k => exact (eta_lam ih k h).flip
  | @eta f g h =>
    generalize e : ap (lift 0 f) (var 0) = b at q
    cases q with
    | lam k => cases e; exact eta_lam ih h k
    | eta k =>
      cases lift_injective (Tm.ap.inj e).1
      exact ih (by simp [weight]; omega) h k
  | ap h k =>
    cases q with
    | ap l r =>
      obtain ⟨_, a, b⟩ := ih (by simp [weight]; omega) h l
      obtain ⟨_, c, d⟩ := ih (by simp [weight]; omega) k r
      exact ⟨_, .ap a c, .ap b d⟩
    | beta l r => exact (beta_ap ih l r h k).flip
  | beta h k =>
    cases q with
    | ap l r => exact beta_ap ih h k l r
    | beta l r =>
      obtain ⟨_, a, b⟩ := ih (by simp [weight]; omega) h l
      obtain ⟨_, c, d⟩ := ih (by simp [weight]; omega) k r
      exact ⟨_, a.substituting c 0, b.substituting d 0⟩

theorem diamond (p : Red s t) (q : Red s u) : Meet t u := by
  induction s using (measure weight).wf.induction generalizing t u with
  | h s ih => exact diamond_aux (fun {_ _ _} h => ih _ h) p q

theorem under_steps (p : Steps s t) : Steps (lam s) (lam t) := by
  induction p with
  | refl => exact .refl _
  | more h _ ih => exact .more (.under h) ih

theorem Red.serialize (p : Red s t) : Steps s t := by
  induction p with
  | var => exact .refl _
  | ap _ _ l r => exact l.app r
  | lam _ ih => exact under_steps ih
  | beta _ _ l r => exact ((under_steps l).app r).trans (.more (.beta _ _) (.refl _))
  | eta _ ih => exact .more (.eta _) ih

theorem of_step (h : Step s t) : Red s t := by
  induction h with
  | beta => exact .beta (.id _) (.id _)
  | eta => exact .eta (.id _)
  | under _ ih => exact .lam ih
  | left _ ih => exact .ap ih (.id _)
  | right _ ih => exact .ap (.id _) ih

theorem strip_red (h : Steps s t) (p : Red s u) : ∃ v, Red t v ∧ Steps u v := by
  induction h generalizing u with
  | refl => exact ⟨_, p, .refl _⟩
  | more a _ ih =>
    obtain ⟨_, l, r⟩ := diamond (of_step a) p
    obtain ⟨_, x, y⟩ := ih l
    exact ⟨_, x, r.serialize.trans y⟩

theorem confluence (h : Steps s t) (k : Steps s u) : Join t u := by
  induction k generalizing t with
  | refl => exact ⟨_, .refl _, h⟩
  | more a _ ih =>
    obtain ⟨_, l, r⟩ := strip_red h (of_step a)
    obtain ⟨_, x, y⟩ := ih r
    exact ⟨_, l.serialize.trans x, y⟩

/-- The conversion may pass through arbitrary untyped, open lambda terms. -/
theorem convert_iff_join (s t : Tm) : Convert s t ↔ Join s t := by
  refine ⟨fun h => ?_, Join.convert⟩
  induction h with
  | path p => exact ⟨_, p, .refl _⟩
  | symm _ ih =>
    obtain ⟨_, a, b⟩ := ih
    exact ⟨_, b, a⟩
  | trans _ _ il ir =>
    obtain ⟨_, a, b⟩ := il
    obtain ⟨_, c, d⟩ := ir
    obtain ⟨_, x, y⟩ := confluence b c
    exact ⟨_, a.trans x, d.trans y⟩

theorem mixed_iff_join (s t : Mix) : Equal s t ↔ Join s.term t.term :=
  convert_iff_join _ _

theorem unary_equal (u v : Word) :
    decide (code u = code v) = true ↔ Equal (embed u) (embed v) :=
  (unary_join u v).trans (mixed_iff_join _ _).symm

end FrontierResearch.ChurchRosser
