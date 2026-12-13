import FrontierResearch.Separate

/-! A one-word test on marked variable leaves. A 1 marks a variable
which may survive. A 0 marks a variable we need to eliminate. -/
namespace FrontierResearch.Erasure
open Head ReadyBound Separate Shift

inductive E : W → Prop where
  | yes : E (.var 1)
  | split : E x → E y → E (.ap x y)
  | head : Move x y → E y → E x
  | test : Ready x → E (.ap x (.var 1)) → E x

/-- An extra permitted argument can be removed even when the word
itself is not ready. This is used when its partner permitted the probe. -/
theorem remove (p : E v) (e : v = .ap w (.var 1)) : E w := by
  induction p generalizing w with
  | yes => cases e
  | split l => cases e; exact l
  | head m q ih =>
    subst_vars
    cases m with
    | one => exact .test (.one _) (.head (.one _ _) q)
    | two => exact .test (.partialTwo _ _) (.head (.two _ _ _) q)
    | left k => exact .head k (ih rfl)
  | test r q =>
    subst_vars
    cases r
    exact .test (.two _) (.test (.partialTwo _ _) q)

def allow (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => f i

theorem paint_probe (f) (s : W) :
    rename (allow f) (probe s) = .ap (rename f s) (.var 1) := by
  have e : rename (allow f) (s.up 0) = rename f s := by
    induction s with
    | var | one | two => rfl
    | ap a b l r =>
      change W.ap (rename (allow f) (a.up 0)) (rename (allow f) (b.up 0)) = _
      rw [l,r]
      rfl
  change W.ap (rename (allow f) (s.up 0)) (.var 1) = _
  rw [e]

/-- Marking records no variable identities. Any two restorations
agreeing on the permitted names give equal words. -/
theorem restore (p : E u) (e : rename f s = u)
    (agree : ∀ i, f i = 1 → k i = l i) : J (rename k s) (rename l s) := by
  induction p generalizing f k l s with
  | yes =>
    cases s with
    | var i =>
      change J (.var (k i)) (.var (l i))
      rw [agree i (W.var.inj e)]
      exact .var _
    | one | two | ap => cases e
  | split _ _ il ir =>
    cases s with
    | ap a b =>
      obtain ⟨ea,eb⟩ := W.ap.inj e
      exact .split (il ea agree) (ir eb agree)
    | var | one | two => cases e
  | head m _ ih =>
    obtain ⟨v,r,d⟩ := move m e
    exact .first (r.map _) (.second (r.map _) (ih d agree))
  | test r _ ih =>
    have a : ∀ i, allow f i = 1 → extend k i = extend l i := by
      rintro (_|i) h
      · rfl
      · exact congrArg Nat.succ (agree i h)
    apply J.unprobe
    rw [← rename_probe, ← rename_probe]
    apply ih _ a
    rw [paint_probe,e]

theorem extract (p : J s t) (h : Uses (fun i => f i = 1) s) :
    E (rename f t) := by
  induction p generalizing f with
  | var i =>
    change E (.var (f i))
    change f i = 1 at h
    rw [h]
    exact .yes
  | split _ _ il ir => exact .split (il h.1) (ir h.2)
  | first m _ ih => exact ih (h.step (move_weak m))
  | second m _ ih => exact .head (m.map _) (ih h)
  | @test s t _ _ ih =>
    have a (w) (b : Uses (fun i => f i = 1) w) :
        Uses (fun i => allow f i = 1) (probe w) := by
      refine ⟨?_,rfl⟩
      induction w with
      | var => exact b
      | one | two => trivial
      | ap _ _ l r => exact ⟨l b.1,r b.2⟩
    exact remove (ih (a s h)) (paint_probe _ _)

theorem renamed (p : J s t) (f) : J (rename f s) (rename f t) := by
  induction p generalizing f with
  | var => exact .var _
  | split _ _ l r => exact .split (l _) (r _)
  | first m _ ih => exact .first (m.map _) (ih _)
  | second m _ ih => exact .second (m.map _) (ih _)
  | test r _ ih =>
    refine .test (r.imp (fun a => a.map _) (fun a => a.map _)) ?_
    rw [← rename_probe, ← rename_probe]
    exact ih _

theorem rename_id (w) : rename id w = w := by
  induction w with
  | var | one | two => rfl
  | ap _ _ l r => change W.ap (rename id _) (rename id _) = _; rw [l,r]

def mark (d i : Nat) := if i = d then 1 else 0
def allAs (d : Nat) := fun _ : Nat => d

theorem keep (p : E (rename (mark d) s)) : J s (rename (allAs d) s) := by
  have a : ∀ i, mark d i = 1 → id i = allAs d i := by
    intro i h
    by_cases e : i = d
    · exact e
    · simp [mark,e] at h
  simpa only [rename_id] using restore p rfl a

theorem mark_iff (d s) :
    E (rename (mark d) s) ↔ Lambda.Convert s.term (rename (allAs d) s).term := by
  refine ⟨fun p => (keep p).sound,fun p => extract (flip (Traces.complete p)) ?_⟩
  clear p
  induction s with
  | var => change mark d d = 1; simp [mark]
  | one | two => trivial
  | ap _ _ l r => exact ⟨l,r⟩

end FrontierResearch.Erasure
