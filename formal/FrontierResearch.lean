/- Unary control. Each shape describes the tree of occurrences of one argument. -/
namespace FrontierResearch

inductive Shape where
  | x
  | fork (l r : Shape)
  deriving DecidableEq

inductive Word where
  | atom (a : Shape)
  | app (l r : Word)
  deriving DecidableEq

def Shape.fill {α : Type} (f : α → α → α) (t : α) : Shape → α
  | .x => t
  | .fork l r => f (l.fill f t) (r.fill f t)

inductive Conv : Word → Word → Prop where
  | refl (w) : Conv w w
  | symm : Conv u v → Conv v u
  | trans : Conv u v → Conv v w → Conv u w
  | app : Conv u v → Conv s t → Conv (.app u s) (.app v t)
  | beta (a : Shape) (w) : Conv (.app (.atom a) w) (a.fill Word.app w)

namespace Conv
theorem fill (a : Shape) (h : Conv u v) :
    Conv (a.fill Word.app u) (a.fill Word.app v) := by
  induction a with
  | x => exact h
  | fork l r il ir => exact app il ir
end Conv

inductive Val where
  | atom (a : Shape)
  | mark (b : Shape)
  | pair (s t : Val)
  deriving DecidableEq

namespace Val

def read : Val → Word
  | atom a => .atom a
  | mark b => .app (.atom b) (.atom b)
  | pair s t => .app s.read t.read

theorem read_fill (a : Shape) (v : Val) :
    (a.fill pair v).read = a.fill Word.app v.read := by
  induction a <;> simp_all [Shape.fill, read]

/-- Evaluate a tree whose only atom is b. Freeze b b at a marked leaf. -/
def localApp (b : Shape) : Val → Val → Val
  | atom _, atom _ => if b = .x then atom b else mark b
  | atom _, t => b.fill pair t
  | s, t => pair s t

def homogeneous (b a : Shape) := a.fill (localApp b) (atom b)

def apply : Val → Val → Val
  | atom a, atom b => homogeneous b a
  | atom a, t => a.fill pair t
  | s, t => pair s t

def raw : Word → Val
  | .atom a => atom a
  | .app s t => apply (raw s) (raw t)

/-- Every leaf in a homogeneous calculation carries the same label. -/
inductive Mono (b : Shape) : Val → Prop where
  | single : Mono b (atom b)
  | token : Mono b (mark b)
  | node : Mono b s → Mono b t → Mono b (pair s t)

theorem Mono.copy (h : Mono b v) (a : Shape) : Mono b (a.fill pair v) := by
  induction a with
  | x => exact h
  | fork l r il ir => exact .node il ir

theorem Mono.combine (hs : Mono b s) (ht : Mono b t) : Mono b (localApp b s t) := by
  cases hs with
  | single =>
    cases ht with
    | single => simp only [localApp]; split <;> constructor
    | token => exact Mono.token.copy b
    | node l r => exact (Mono.node l r).copy b
  | token => exact .node .token ht
  | node l r => exact .node (.node l r) ht

theorem mono (b a) : Mono b (homogeneous b a) := by
  induction a with
  | x => exact .single
  | fork l r il ir => exact il.combine ir

theorem local_sound (hs : Mono b s) (ht : Mono b t) :
    Conv (.app s.read t.read) (localApp b s t).read := by
  cases hs with
  | single =>
    cases ht with
    | single =>
      simp only [localApp]
      split
      · subst b; exact .beta .x _
      · exact .refl _
    | token => simp only [localApp, read_fill]; exact .beta b _
    | node l r => simp only [localApp, read_fill]; exact .beta b _
  | token => exact .refl _
  | node => exact .refl _

theorem homo_sound (b a : Shape) :
    Conv (a.fill Word.app (.atom b)) (homogeneous b a).read := by
  induction a with
  | x => exact .refl _
  | fork l r il ir => exact (il.app ir).trans (local_sound (mono b l) (mono b r))

theorem apply_sound (s t : Val) :
    Conv (.app s.read t.read) (apply s t).read := by
  cases s with
  | atom a =>
    cases t with
    | atom b => exact (Conv.beta a _).trans (homo_sound b a)
    | mark | pair => simp only [apply, read_fill]; exact .beta a _
  | mark | pair => exact .refl _

theorem raw_sound (w) : Conv w (raw w).read := by
  induction w with
  | atom => exact .refl _
  | app s t il ir => exact (il.app ir).trans (apply_sound _ _)

def key : Val → Shape
  | atom a | mark a => a
  | pair s _ => s.key

theorem Mono.key_eq (h : Mono b v) : v.key = b := by
  induction h with
  | single | token => rfl
  | node _ _ ih _ => exact ih

def collapse (s t : Val) :=
  if pair s t = homogeneous s.key s.key then mark s.key else pair s t

def canon : Val → Val
  | atom a => atom a
  | mark b => mark b
  | pair s t => collapse s.canon t.canon

theorem collapse_sound (s t : Val) : Conv (pair s t).read (collapse s t).read := by
  unfold collapse
  split
  next h =>
    rw [h]
    exact ((Conv.beta s.key _).trans (homo_sound s.key s.key)).symm
  next => exact .refl _

theorem canon_sound (v : Val) : Conv v.read v.canon.read := by
  induction v with
  | atom | mark => exact .refl _
  | pair s t il ir => exact (il.app ir).trans (collapse_sound _ _)


theorem unchanged (h : Mono b v) (lt : sizeOf v < sizeOf (homogeneous b b)) :
    canon v = v := by
  induction h with
  | single | token => rfl
  | @node s t hs ht il ir =>
    have ne : pair s t ≠ homogeneous b b := fun e => (Nat.ne_of_lt lt) (congrArg sizeOf e)
    simp only [Val.pair.sizeOf_spec] at lt
    rw [canon, il (by omega), ir (by omega), collapse, hs.key_eq, if_neg ne]

def Frozen (v : Val) : Prop := match v with
  | atom _ => False
  | _ => True

theorem frozen_copy (a : Shape) (h : Frozen t) : Frozen (a.fill pair t) := by
  cases a
  · exact h
  · trivial

theorem frozen_local (ne : b ≠ Shape.x) (s t) : Frozen (localApp b s t) := by
  cases s <;> cases t <;> simp only [localApp, if_neg ne]
  all_goals first | trivial | exact frozen_copy b (by trivial)

theorem token_law (b : Shape) :
    canon (homogeneous b b) = if b = .x then atom b else mark b := by
  by_cases e : b = .x
  · subst b; rfl
  rw [if_neg e]
  have hf : Frozen (homogeneous b b) := by
    cases b with
    | x => contradiction
    | fork => exact frozen_local e _ _
  have hm := mono b b
  generalize hx : homogeneous b b = v at hm hf ⊢
  cases hm with
  | single => contradiction
  | token => rfl
  | @node s t hs ht =>
    have lt : sizeOf s < sizeOf (homogeneous b b) := by rw [hx]; simp; omega
    have rt : sizeOf t < sizeOf (homogeneous b b) := by rw [hx]; simp; omega
    rw [canon, unchanged hs lt, unchanged ht rt, collapse, hs.key_eq, hx, if_pos rfl]

theorem frozen_canon (h : Frozen v) : Frozen v.canon := by
  cases v with
  | atom => contradiction
  | mark => trivial
  | pair => simp only [canon, collapse]; split <;> trivial

theorem canon_pair (hs : s.canon = u.canon) (ht : t.canon = v.canon) :
    (pair s t).canon = (pair u v).canon := by rw [canon, canon, hs, ht]

theorem canon_copy (a : Shape) (ht : t.canon = v.canon) :
    (a.fill pair t).canon = (a.fill pair v).canon := by
  induction a with
  | x => exact ht
  | fork _ _ il ir => exact canon_pair il ir

theorem apply_frozen (hs : Frozen s) (t) : apply s t = pair s t := by
  cases s <;> first | rfl | contradiction

theorem apply_to_frozen (a : Shape) (ht : Frozen t) :
    apply (atom a) t = a.fill pair t := by
  cases t <;> first | rfl | contradiction

theorem apply_canon (s t : Val) :
    (apply s t).canon = (apply s.canon t.canon).canon := by
  have idem (v : Val) : v.canon = v.canon.canon := by
    induction v with
    | atom | mark => rfl
    | pair l r il ir =>
      change collapse l.canon r.canon = canon (collapse l.canon r.canon)
      unfold collapse
      split
      · rfl
      · rw [canon, ← il, ← ir]; unfold collapse; split <;> first | contradiction | rfl
  cases s with
  | atom a =>
    cases t with
    | atom => rfl
    | mark => rfl
    | pair l r =>
      rw [canon, apply_to_frozen a (frozen_canon (v := pair l r) (by trivial))]
      exact canon_copy a (idem _)
  | mark | pair =>
    rw [apply_frozen (by trivial), apply_frozen (frozen_canon (by trivial))]
    exact canon_pair (idem _) (idem _)


theorem congr_apply (hs : s.canon = u.canon) (ht : t.canon = v.canon) :
    (apply s t).canon = (apply u v).canon := by
  rw [apply_canon s t, apply_canon u v, hs, ht]

theorem local_law (hs : Mono b s) (ht : Mono b t) :
    (localApp b s t).canon = (apply s t).canon := by
  cases hs with
  | single =>
    cases ht with
    | single =>
      simp only [localApp, apply, token_law]
      split <;> rfl
    | token | node => rfl
  | token | node => rfl

theorem homo_law (b a : Shape) :
    (homogeneous b a).canon = (a.fill apply (atom b)).canon := by
  induction a with
  | x => rfl
  | fork l r il ir => exact (local_law (mono b l) (mono b r)).trans (congr_apply il ir)

theorem fill_frozen (a : Shape) (ht : Frozen t) :
    a.fill apply t = a.fill pair t := by
  induction a with
  | x => rfl
  | fork l r il ir => rw [Shape.fill, il, ir, apply_frozen (frozen_copy l ht)]; rfl

theorem beta_law (a : Shape) (v : Val) :
    (apply (atom a) v).canon = (a.fill apply v).canon := by
  cases v with
  | atom b => exact homo_law b a
  | mark | pair => rw [fill_frozen a (by trivial)]; rfl

theorem raw_fill (a : Shape) (w : Word) :
    raw (a.fill Word.app w) = a.fill apply (raw w) := by
  induction a <;> simp_all [Shape.fill, raw]

end Val

def code (w : Word) := (Val.raw w).canon

theorem invariant (h : Conv u v) : code u = code v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ il ir => exact il.trans ir
  | app _ _ il ir => exact Val.congr_apply il ir
  | beta a w => unfold code; rw [Val.raw_fill]; exact Val.beta_law a _

theorem represents (w : Word) : Conv w (code w).read :=
  (Val.raw_sound w).trans (Val.canon_sound _)

theorem compare_iff (u v : Word) : decide (code u = code v) = true ↔ Conv u v := by
  rw [decide_eq_true_eq]
  refine ⟨fun h => ?_, invariant⟩
  apply (represents u).trans
  rw [h]
  exact (represents v).symm

end FrontierResearch
