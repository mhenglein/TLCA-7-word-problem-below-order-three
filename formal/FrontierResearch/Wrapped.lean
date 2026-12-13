import FrontierResearch.Multiplicity

/-! A wrapped recursive call.

The body parameter is kept explicit.  Thus `upd b` is a unary update on open
words, while `R b` is the one-argument call operator `X b (X b)`.  This file
records the local reflection lemmas used by the wrapped-loop construction; it
does not yet include the finite compiler for the body `b`.
-/
namespace FrontierResearch.Wrapped
open Lambda Head Traces Multiplicity TowerProducts WeakOpen

def letter (b : Body) : Body :=
  TowerProducts.nest 7 (.fork (.fork .x .x) b)

def X (b : Body) : W := .two (letter b)

def R (b : Body) : W := .ap (X b) (X b)

def upd (b : Body) (u : W) : W := body (X b) u b

def xprefix (x : W) : Nat → W → W
  | 0, u => u
  | n+1, u => .ap x (xprefix x n u)

theorem unfold_call (b : Body) (u : W) :
    body (X b) u (letter b) = xprefix (X b) 7 (.ap (R b) (upd b u)) := by
  rfl

/-! `Mark` is a call from a chosen set of states, with any number of wrapped
prefixes and arbitrary trailing arguments. -/
inductive Mark (b : Body) (S : W → Prop) : W → Prop where
  | root {u} : S u → Mark b S (.ap (R b) u)
  | x {u} : Mark b S u → Mark b S (.ap (X b) u)
  | arg {u v} : Mark b S u → Mark b S (.ap u v)

theorem no_mark_X {b : Body} {S : W → Prop} : ¬ Mark b S (X b) := by
  intro h
  cases h

theorem no_mark_R {b : Body} {S : W → Prop} : ¬ Mark b S (R b) := by
  intro h
  cases h with
  | x h => exact no_mark_X h
  | arg h => exact no_mark_X h

theorem mark_intersection {b : Body} {S T : W → Prop} {s : W}
    (hs : Mark b S s) (ht : Mark b T s) :
    ∃ u, S u ∧ T u := by
  induction hs generalizing T with
  | root h =>
    cases ht with
    | root k => exact ⟨_, h, k⟩
    | arg k => exact (no_mark_R k).elim
  | x h ih =>
    cases ht with
    | x k => exact ih k
    | arg k => exact (no_mark_X k).elim
  | arg h ih =>
    cases ht with
    | root k => exact (no_mark_R h).elim
    | x k => exact (no_mark_X h).elim
    | arg k => exact ih k

theorem mark_prefix {b : Body} {S : W → Prop} {u : W}
    (h : Mark b S u) : ∀ n, Mark b S (xprefix (X b) n u) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact .x ih

theorem mark_body_letter {b : Body} {S : W → Prop} {u v : W}
    (h : Mark b S u) : Mark b S (body u v (letter b)) := by
  change Mark b S (.ap u _)
  exact .arg h

theorem root_move {b : Body} {S : W → Prop} {u : W}
    (closed : ∀ u, S u → S (upd b u)) (h : S u) :
    Mark b S (body (X b) u (letter b)) := by
  rw [unfold_call]
  exact mark_prefix (b:=b) (.root (closed u h)) 7

theorem mark_move {b : Body} {S : W → Prop} {s t : W}
    (closed : ∀ u, S u → S (upd b u))
    (h : Mark b S s) (m : Move s t) : Mark b S t := by
  induction h generalizing t with
  | root hs =>
    cases m with
    | two => exact root_move closed hs
    | left p => exact ((Ready.partialTwo _ _).stuck p).elim
  | x h ih =>
    cases m with
    | left p =>
      exact ((Ready.two _).stuck p).elim
  | arg h ih =>
    cases m with
    | one => cases h
    | two =>
      cases h with
      | x h => exact mark_body_letter h
      | arg h => cases h
    | left p => exact .arg (ih p)

theorem mark_any_move {b : Body} {s t : W}
    (h : Mark b (fun _ => True) s) (m : Move s t) :
    Mark b (fun _ => True) t :=
  mark_move (closed:=fun _ _ => trivial) h m

theorem mark_map {b : Body} {S : W → Prop} {s : W}
    (h : Mark b S s) (ρ : Nat → W) :
    Mark b (fun u => ∃ v, S v ∧ u = v.map ρ) (s.map ρ) := by
  induction h with
  | root hs =>
    exact .root ⟨_, hs, rfl⟩
  | x h ih => exact .x ih
  | arg h ih => exact .arg ih

theorem mark_up {b : Body} {S : W → Prop} {s : W}
    (h : Mark b S s) :
    Mark b (fun u => ∃ v, S v ∧ u = v.up 0) (s.up 0) := by
  change Mark b (fun u => ∃ v, S v ∧ u = v.map (fun i => .var (i+1)))
    (s.map (fun i => .var (i+1)))
  exact mark_map h _

theorem mark_probe {b : Body} {S : W → Prop} {s : W}
    (h : Mark b S s) :
    Mark b (fun u => ∃ v, S v ∧ u = v.up 0) (probe s) :=
  .arg (mark_up h)

def call (b : Body) (u : W) : W := .ap (R b) u

def wrap (b : Body) : Nat → W → W
  | 0, u => u
  | n+1, u => xprefix (X b) 7 (wrap b n u)

def iter (b : Body) : Nat → W → W
  | 0, u => u
  | n+1, u => upd b (iter b n u)

def orbit (b : Body) (a u : W) : Prop := ∃ n, u = iter b n a

theorem orbit_zero (b : Body) (a : W) : orbit b a a :=
  ⟨0, rfl⟩

theorem orbit_step {b : Body} {a u : W} (h : orbit b a u) :
    orbit b a (upd b u) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n+1, by rw [iter]⟩

theorem orbit_mark_move {b : Body} {a s t : W}
    (h : Mark b (orbit b a) s) (m : Move s t) :
    Mark b (orbit b a) t :=
  mark_move (closed:=fun _ => orbit_step) h m

theorem mark_any_weak {b : Body} {s t : W}
    (h : Mark b (fun _ => True) s) (m : Weak s t) :
    Mark b (fun _ => True) t := by
  induction h generalizing t with
  | root =>
    cases m with
    | two =>
      rw [unfold_call]
      exact mark_prefix (.root trivial) 7
    | left p =>
      cases p with
      | left q => cases q
      | right q => cases q
    | right p => exact .root trivial
  | x h ih =>
    cases m with
    | left p => cases p
    | right p => exact .x (ih p)
  | arg h ih =>
    cases m with
    | one => cases h
    | two =>
      cases h with
      | x h => exact mark_body_letter h
      | arg h => cases h
    | left p => exact .arg (ih p)
    | right p => exact .arg h

theorem mark_any_path {b : Body} {s t : W}
    (h : Mark b (fun _ => True) s) (p : Path s t) :
    Mark b (fun _ => True) t := by
  induction p with
  | refl => exact h
  | step m _ ih => exact ih (mark_any_weak h m)

theorem iter_comm (b : Body) (u : W) : ∀ n,
    iter b n (upd b u) = upd b (iter b n u) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter, iter, ih]

theorem jprefix {x s t : W} (h : J s t) :
    ∀ n, J (xprefix x n s) (xprefix x n t) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact .split (Traces.same _) ih

theorem jwrap {b : Body} {s t : W} (h : J s t) :
    ∀ n, J (wrap b n s) (wrap b n t) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    exact jprefix (x:=X b) ih 7

theorem call_move {b : Body} {u : W} :
    Move (call b u) (wrap b 1 (call b (upd b u))) := by
  change Move (.ap (.ap (.two (letter b)) (X b)) u)
    (body (X b) u (letter b))
  exact .two (letter b) (X b) u

theorem call_iter {b : Body} (u : W) (n : Nat) :
    J (call b u) (wrap b n (call b (iter b n u))) := by
  induction n generalizing u with
  | zero => exact Traces.same _
  | succ n ih =>
    apply J.first (call_move (b:=b) (u:=u))
    have h := ih (u:=upd b u)
    have p := jwrap (b:=b) h 1
    simpa [wrap, iter, iter_comm] using p

theorem synchronized {b : Body} {a c : W} {n : Nat}
    (h : J (iter b n a) (iter b n c)) :
    J (call b a) (call b c) := by
  have l := call_iter (b:=b) a n
  have r := call_iter (b:=b) c n
  have q := J.split (Traces.same (R b)) h
  have q' := jwrap (b:=b) q n
  exact Traces.chain l (Traces.chain q' (Traces.flip r))

end FrontierResearch.Wrapped
