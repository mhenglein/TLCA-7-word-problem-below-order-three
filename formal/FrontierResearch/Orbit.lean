import FrontierResearch.Shift

/-! Each update leaves a fixed number of additional arguments. Lists are
outermost first, so a split reads their heads. The newly produced block
is inside all earlier arguments and is appended at the end of the list. -/
namespace FrontierResearch.Orbit
open Lambda Head Traces Shift

def attach (s : W) : List W → W
  | [] => s
  | u :: us => .ap (attach s us) u

/-- Pointwise full conversion, expressed by the finite head criterion. -/
inductive Agree : List W → List W → Prop where
  | nil : Agree [] []
  | cons : J s t → Agree a b → Agree (s :: a) (t :: b)

theorem Agree.length_eq (h : Agree a b) : a.length = b.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Agree.apply (e : J s t) (a : Agree xs ys) :
    J (attach s xs) (attach t ys) := by
  induction a with
  | nil => exact e
  | cons p _ ih => exact .split ih p

theorem blocks (a b c d : List W) (len : a.length = b.length) :
    Agree (a ++ c) (b ++ d) ↔ Agree a b ∧ Agree c d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨fun h => ⟨.nil,h⟩,fun h => h.2⟩
    | cons => simp at len
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have r := ih ys (Nat.succ.inj len)
      constructor
      · intro h
        cases h with
        | cons e g => exact ⟨.cons e (r.mp g).1, (r.mp g).2⟩
      · rintro ⟨h,q⟩
        cases h with
        | cons e g => exact .cons e (r.mpr ⟨g,q⟩)

structure Program where
  update : Body
  outputs : List Body

def spine (b : Body) : List Body → Body
  | [] => .fork (.fork .x .x) b
  | c :: cs => .fork (spine b cs) c

namespace Program
variable (p : Program)

def code := spine p.update p.outputs
def atom := W.two p.code
def root := W.ap p.atom p.atom
def call (s : W) := W.ap p.root s
def input (s : Mix) := Mix.app (.app (.binary p.code) (.binary p.code)) s

def next (s : W) := body p.atom s p.update
def emit (s : W) := p.outputs.map (body p.atom s)

def state (p : Program) : Nat → W → W
  | 0, s => s
  | n+1, s => p.state n (p.next s)

def log (p : Program) : Nat → W → List W
  | 0, _ => []
  | n+1, s => p.emit s ++ p.log n (p.next s)

theorem emit_length (s) : (p.emit s).length = p.outputs.length := by
  simp [emit]

theorem log_length (n s) : (p.log n s).length = n * p.outputs.length := by
  induction n generalizing s with
  | zero => simp [log]
  | succ n ih => simp [log, emit_length, ih, Nat.succ_mul, Nat.add_comm]

theorem log_iff (n s t) :
    Agree (p.log n s) (p.log n t) ↔
    ∀ j, j < n → Agree (p.emit (p.state j s)) (p.emit (p.state j t)) := by
  induction n generalizing s t with
  | zero => exact ⟨by intros; omega, fun _ => .nil⟩
  | succ n ih =>
    rw [log, log, blocks _ _ _ _ ((p.emit_length s).trans (p.emit_length t).symm), ih]
    constructor
    · rintro ⟨start,rest⟩ (_ | j) h
      · exact start
      · exact rest j (Nat.lt_of_succ_lt_succ h)
    · intro h
      exact ⟨h 0 (by omega), fun j hj => h (j+1) (by omega)⟩

private theorem fill_spine (x s : W) (b : Body) (cs : List Body) :
    body x s (spine b cs) =
    attach (.ap (.ap x x) (body x s b)) (cs.map (body x s)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (fun t => W.ap t (body x s c)) ih

theorem step (s) : Move (p.call s) (attach (p.call (p.next s)) (p.emit s)) := by
  have m := Move.two p.code p.atom s
  unfold code at m
  rw [fill_spine] at m
  exact m

theorem step_list (s a) : Move (attach (p.call s) a)
    (attach (p.call (p.next s)) (a ++ p.emit s)) := by
  induction a with
  | nil => exact p.step s
  | cons _ _ ih => exact .left ih

theorem advance (n s a) : J (attach (p.call s) a)
    (attach (p.call (p.state n s)) (a ++ p.log n s)) := by
  induction n generalizing s a with
  | zero => simp only [state, log, List.append_nil]; exact same _
  | succ n ih =>
    rw [state, log, ← List.append_assoc]
    exact .first (p.step_list s a) (ih _ _)

/-- With no output positions, every step simply replaces the argument. -/
theorem empty_step (empty : p.outputs = []) (s) : Move (p.call s) (p.call (p.next s)) := by
  simpa only [emit, empty, List.map_nil, attach] using p.step s

theorem independent (empty : p.outputs = []) (e : J s t)
    (l : s = p.call u) (r : t = p.call v) :
    ∃ m n, J (p.state m u) (p.state n v) := by
  induction e generalizing u v with
  | var => cases l
  | split _ right =>
    cases l
    cases r
    exact ⟨0,0,right⟩
  | first h _ ih =>
    subst_vars
    obtain ⟨m,n,g⟩ := ih (h.deterministic (p.empty_step empty u)) rfl
    exact ⟨m+1,n,g⟩
  | second h _ ih =>
    subst_vars
    obtain ⟨m,n,g⟩ := ih rfl (h.deterministic (p.empty_step empty v))
    exact ⟨m,n+1,g⟩
  | test a =>
    subst_vars
    exact (a.elim (fun k => k.stuck (p.step u)) (fun k => k.stuck (p.step v))).elim

theorem empty_iff (empty : p.outputs = []) (u v) :
    J (p.call u) (p.call v) ↔ ∃ m n, J (p.state m u) (p.state n v) := by
  refine ⟨fun e => p.independent empty e rfl rfl, ?_⟩
  have run (i s) : J (p.call s) (p.call (p.state i s)) := by
    induction i generalizing s with
    | zero => exact same _
    | succ i ih => exact .first (p.empty_step empty s) (ih _)
  rintro ⟨m,n,e⟩
  exact chain (run m u) (chain (.split (same _) e) (flip (run n v)))

/-- All witnesses use ordinary lambda conversion, with unrelated counts. -/
theorem independent_mixed (empty : p.outputs = []) (u v : Mix) :
    Equal (p.input u) (p.input v) ↔
      ∃ m n, Convert (p.state m (closed u)).term (p.state n (closed v)).term := by
  rw [mixed_iff]
  change J (p.call (closed u)) (p.call (closed v)) ↔ _
  simp only [p.empty_iff empty, open_iff]

end Program
end FrontierResearch.Orbit
