import FrontierResearch.Traces

/-! Confluence for the weak reduction on open applicative words. -/
namespace FrontierResearch.WeakOpen
open FrontierResearch Head

inductive Weak : W → W → Prop where
  | one (a : Shape) (x) : Weak (.ap (.one a) x) (a.fill W.ap x)
  | two (b : Lambda.Body) (x y) :
      Weak (.ap (.ap (.two b) x) y) (Head.body x y b)
  | left : Weak s t → Weak (.ap s u) (.ap t u)
  | right : Weak s t → Weak (.ap u s) (.ap u t)

inductive Path : W → W → Prop where
  | refl (s) : Path s s
  | step : Weak s t → Path t u → Path s u

namespace Path

theorem trans (h : Path s t) (g : Path t u) : Path s u := by
  induction h with
  | refl => exact g
  | step m _ ih => exact .step m (ih g)

theorem left (h : Path s t) (u) : Path (.ap s u) (.ap t u) := by
  induction h with
  | refl => exact .refl _
  | step m _ ih => exact .step (.left m) ih

theorem right (h : Path s t) (u) : Path (.ap u s) (.ap u t) := by
  induction h with
  | refl => exact .refl _
  | step m _ ih => exact .step (.right m) ih

theorem fill (h : Path s t) (a : Shape) :
    Path (a.fill W.ap s) (a.fill W.ap t) := by
  induction a with
  | x => exact h
  | fork _ _ il ir => exact (il.left _).trans (ir.right _)

theorem body (hs : Path s t) (hu : Path u v) (b : Lambda.Body) :
    Path (Head.body s u b) (Head.body t v b) := by
  induction b with
  | x => exact hs
  | y => exact hu
  | fork _ _ il ir => exact (il.left _).trans (ir.right _)

end Path

open Traces in
theorem weak (m : Weak s t) : J s t := by
  induction m with
  | one => exact .first (.one _ _) (same _)
  | two => exact .first (.two _ _ _) (same _)
  | left _ ih => exact .split ih (same _)
  | right _ ih => exact .split (same _) ih

open Traces in
theorem path (p : Path s t) : J s t := by
  induction p with
  | refl => exact same _
  | step m _ ih => exact chain (weak m) ih

inductive Parallel : W → W → Prop where
  | var (i) : Parallel (.var i) (.var i)
  | one (a) : Parallel (.one a) (.one a)
  | two (b) : Parallel (.two b) (.two b)
  | fork : Parallel s t → Parallel u v → Parallel (.ap s u) (.ap t v)
  | fire₁ (a : Shape) : Parallel u v →
      Parallel (.ap (.one a) u) (a.fill W.ap v)
  | fire₂ (b : Lambda.Body) : Parallel s t → Parallel u v →
      Parallel (.ap (.ap (.two b) s) u) (Head.body t v b)

theorem Parallel.id (s : W) : Parallel s s := by
  induction s with
  | var => exact .var _
  | one => exact .one _
  | two => exact .two _
  | ap _ _ il ir => exact .fork il ir

theorem Weak.par (h : Weak s t) : Parallel s t := by
  induction h with
  | one => exact .fire₁ _ (.id _)
  | two => exact .fire₂ _ (.id _) (.id _)
  | left _ ih => exact .fork ih (.id _)
  | right _ ih => exact .fork (.id _) ih

theorem Parallel.copy₁ (h : Parallel s t) (a : Shape) :
    Parallel (a.fill W.ap s) (a.fill W.ap t) := by
  induction a with
  | x => exact h
  | fork _ _ il ir => exact .fork il ir

theorem Parallel.copy₂ (l : Parallel s t) (r : Parallel u v)
    (b : Lambda.Body) :
    Parallel (Head.body s u b) (Head.body t v b) := by
  induction b with
  | x => exact l
  | y => exact r
  | fork _ _ il ir => exact .fork il ir

def develop : W → W
  | .var i => .var i
  | .one a => .one a
  | .two b => .two b
  | .ap (.one a) s => a.fill W.ap (develop s)
  | .ap (.ap (.two b) s) t => Head.body (develop s) (develop t) b
  | .ap l r => .ap (develop l) (develop r)

theorem Parallel.triangle (h : Parallel s t) : Parallel t (develop s) := by
  induction h with
  | var | one | two => exact .id _
  | fire₁ a _ ih => exact ih.copy₁ a
  | fire₂ b _ _ il ir => exact il.copy₂ ir b
  | @fork s t u v l r il ir =>
    cases s with
    | var => exact .fork il ir
    | one a => cases l; exact .fire₁ _ ir
    | two b => exact .fork il ir
    | ap f x =>
      cases f with
      | var | one | ap => exact .fork il ir
      | two b =>
        cases l with
        | fork f' x' =>
          cases f'
          cases il with
          | fork _ hx => exact .fire₂ b hx ir

inductive Many : W → W → Prop where
  | refl (u) : Many u u
  | more : Parallel s t → Many t u → Many s u

theorem Path.many (p : Path s t) : Many s t := by
  induction p with
  | refl => exact .refl _
  | step h _ ih => exact .more h.par ih

theorem strip (p : Many s t) (h : Parallel s u) :
    ∃ v, Parallel t v ∧ Many u v := by
  induction p generalizing u with
  | refl => exact ⟨_, h, .refl _⟩
  | more g _ ih =>
    obtain ⟨_, l, r⟩ := ih (Parallel.triangle g)
    exact ⟨_, l, .more (Parallel.triangle h) r⟩

theorem Parallel.path (h : Parallel s t) : Path s t := by
  induction h with
  | var | one | two => exact .refl _
  | fork l r il ir => exact (il.left _).trans (ir.right _)
  | fire₁ a _ ih => exact (Path.step (.one _ _) (.refl _)).trans (ih.fill a)
  | fire₂ b _ _ il ir =>
      exact (Path.step (.two _ _ _) (.refl _)).trans (il.body ir b)

theorem Many.path (h : Many s t) : Path s t := by
  induction h with
  | refl => exact .refl _
  | more p _ ih => exact (p.path).trans ih

theorem many_confluent (p : Many w s) (q : Many w t) :
    ∃ u, Many s u ∧ Many t u := by
  induction p generalizing t with
  | refl => exact ⟨t, q, .refl _⟩
  | more h _ ih =>
    obtain ⟨v, hv, hq⟩ := strip q h
    obtain ⟨u, hs, hu⟩ := ih hq
    exact ⟨u, hs, .more hv hu⟩

theorem confluence (p : Path w s) (q : Path w t) :
    ∃ u, Path s u ∧ Path t u := by
  obtain ⟨u, hs, ht⟩ := many_confluent p.many q.many
  exact ⟨u, hs.path, ht.path⟩

end FrontierResearch.WeakOpen
