/-!
Prefix origin for the layer proof with overlapping observations.
Positive ordinary prefix counts are stored one below their value.
The raw syntax also allows ill-sorted entries. The products on well
sorted entries are exactly the ordinary and separate products.
-/

namespace SoleUniformOverlap

inductive V where
  | n (i : Nat)
  | h (i : Nat)
  | z
  | pre (i : Nat) (u : V)
  | raw (v : V)
  | j (u v : V)
  | b (u v : V)

open V

inductive Sub (u : V) : V → Prop where
  | here : Sub u u
  | pre {v : V} {i : Nat} : Sub u v → Sub u (.pre i v)
  | raw {v : V} : Sub u v → Sub u (.raw v)
  | jl {a c : V} : Sub u a → Sub u (.j a c)
  | jr {a c : V} : Sub u c → Sub u (.j a c)
  | bl {a c : V} : Sub u a → Sub u (.b a c)
  | br {a c : V} : Sub u c → Sub u (.b a c)

def height : V → Nat
  | pre _ u | raw u => height u + 1
  | j u v | b u v => max (height u) (height v) + 1
  | n _ | h _ | z => 0

variable {u v a c : V} {P : V → Prop} {d e i : Nat}

private theorem lmax (i j : Nat) : i ≤ max i j := by
  by_cases le : i ≤ j
  · rw [Nat.max_def, if_pos le]
    exact le
  rw [Nat.max_def, if_neg le]
  exact Nat.le_refl _

private theorem rmax (i j : Nat) : j ≤ max i j := by
  by_cases le : i ≤ j
  · rw [Nat.max_def, if_pos le]
    exact Nat.le_refl _
  rw [Nat.max_def, if_neg le]
  exact Nat.le_of_not_ge le

theorem below (s : Sub u v) : height u ≤ height v := by
  induction s with
  | here => exact Nat.le_refl _
  | pre _ h | raw _ h => exact Nat.le_succ_of_le h
  | jl _ h | bl _ h => exact Nat.le_succ_of_le (Nat.le_trans h (lmax _ _))
  | jr _ h | br _ h => exact Nat.le_succ_of_le (Nat.le_trans h (rmax _ _))

/-- Every prefix strictly above d has a stripped body satisfying P. -/
def Good (P : V → Prop) (d : Nat) : V → Prop
  | pre i u => (i < d ∨ P u) ∧ Good P d u
  | j u v | b u v => Good P d u ∧ Good P d v
  | raw u => Good P d u
  | n _ | h _ | z => True

theorem start (all : ∀ t, Sub t u → P t) : Good P d u := by
  induction u with
  | n | h | z => exact True.intro
  | pre i a ih =>
    exact ⟨.inr (all a (.pre .here)), ih (fun t x => all t (.pre x))⟩
  | raw a ih => exact ih (fun t x => all t (.raw x))
  | j a c l r => exact ⟨l (fun t x => all t (.jl x)), r (fun t x => all t (.jr x))⟩
  | b a c l r => exact ⟨l (fun t x => all t (.bl x)), r (fun t x => all t (.br x))⟩

theorem restrict (s : Sub u v) (g : Good P d v) : Good P d u := by
  induction s with
  | here => exact g
  | pre _ ih => exact ih g.2
  | raw _ ih => exact ih g
  | jl _ ih | bl _ ih => exact ih g.1
  | jr _ ih | br _ ih => exact ih g.2

theorem weaken (g : Good P d v) (le : d ≤ e) : Good P e v := by
  induction v with
  | n | h | z => exact True.intro
  | raw _ ih => exact ih g
  | pre _ _ ih => exact ⟨g.1.imp_left (fun h => Nat.lt_of_lt_of_le h le),ih g.2⟩
  | j _ _ l r | b _ _ l r => exact ⟨l g.1,r g.2⟩

def up : V → V
  | n i => n (i+1)
  | h i => h (i+1)
  | pre i u => pre (i+1) u
  | z => pre 0 z
  | raw u => pre 0 (raw u)
  | j a c => pre 0 (j a c)
  | b a c => pre 0 (b a c)

def atLevel (u : V) : Nat → V
  | 0 => u
  | k+1 => pre k u

def layers (f : Nat → V) (v : V) (i : Nat) : Nat → V
  | 0 => v
  | k+1 => b (f i) (layers f v (i+1) k)

def mul (g : Bool) : V → V → V
  | n 0, v => up v
  | n (k+1), v => pre 0 (layers n v 0 (k+1))
  | h k, v =>
    let t := raw (layers h v 0 k)
    if g then pre 0 t else t
  | pre k u, v => j u (layers (atLevel u) v 0 (k+1))
  | z, v => j z v
  | raw u, v => j (raw u) v
  | j a c, v => j (j a c) v
  | b a c, v => j (b a c) v

theorem goodUp (ok : Good P d v) : Good P (d+1) (up v) := by
  cases v with
  | n | h => exact True.intro
  | pre _ _ =>
    exact ⟨ok.1.imp_left Nat.succ_lt_succ, weaken ok.2 (Nat.le_succ _)⟩
  | z | raw | j | b =>
    exact ⟨.inl (Nat.zero_lt_succ _), weaken ok (Nat.le_succ _)⟩

theorem goodList {f : Nat → V} {k : Nat} (ok : Good P d v)
    (entries : ∀ i', i' < i + k → Good P d (f i')) : Good P d (layers f v i k) := by
  induction k generalizing i with
  | zero => exact ok
  | succ k ih =>
    refine ⟨entries i (Nat.lt_succ_of_le (Nat.le_add_right _ _)), ih ?_⟩
    intro t lt
    rw [Nat.add_right_comm] at lt
    exact entries t lt

theorem goodMul (g : Bool) (left : Good P d a) (right : Good P d c) :
    Good P (d+1) (mul g a c) := by
  have r := weaken right (Nat.le_succ d)
  cases a with
  | n k =>
    cases k with
    | zero => exact goodUp right
    | succ k =>
      exact ⟨.inl (Nat.zero_lt_succ _),goodList r (fun _ _ => True.intro)⟩
  | h k =>
    have t : Good P (d+1) (raw (layers h c 0 k)) := goodList r (fun _ _ => True.intro)
    cases g
    · exact t
    · exact ⟨.inl (Nat.zero_lt_succ _),t⟩
  | pre k u =>
    have body := weaken left.2 (Nat.le_succ d)
    refine ⟨body,goodList r ?_⟩
    intro m lt
    rw [Nat.zero_add] at lt
    cases m with
    | zero => exact body
    | succ i =>
      refine ⟨?_,body⟩
      rcases left.1 with low | high
      · exact .inl (Nat.lt_trans (Nat.lt_of_succ_lt_succ lt) (Nat.lt_succ_of_lt low))
      exact .inr high
  | z | raw | j | b => exact ⟨weaken left (Nat.le_succ _),r⟩

inductive W where
  | x
  | y
  | app (l r : W)

def depth : W → Nat
  | .app l r => max (depth l) (depth r) + 1
  | .x | .y => 0

def evaluate (g : Bool) (a c : V) : W → V
  | .x => a
  | .y => c
  | .app l r => mul g (evaluate g a c l) (evaluate g a c r)

theorem goodEval (g : Bool) (w : W) :
    Good (fun u => Sub u a ∨ Sub u c) (depth w) (evaluate g a c w) := by
  induction w with
  | x => exact start (fun _ h => .inl h)
  | y => exact start (fun _ h => .inr h)
  | app l r x y => exact goodMul g (weaken x (lmax _ _)) (weaken y (rmax _ _))

/-- The body of a prefix of count i+1 above the slot height was
    already a literal subterm of an input. -/
theorem origin {g : Bool} {w : W} (big : depth w ≤ i)
    (seen : Sub (pre i u) (evaluate g a c w)) : Sub u a ∨ Sub u c :=
  (restrict seen (goodEval g w)).1.resolve_left (Nat.not_lt_of_ge big)

/-- H is the minimum height of the parameter class. Inputs are
    represented at strictly smaller heights. Any list representative
    exposes a high prefix on a member of that class. -/
theorem exclude {g : Bool} {w : W} {H : Nat} {list : V → Prop}
    (smaller : height a < H ∧ height c < H)
    (observe : ∀ t, list t → ∃ i u, depth w ≤ i ∧ Sub (pre i u) t ∧ H ≤ height u) :
    ¬ list (evaluate g a c w) := by
  intro eq
  obtain ⟨_,_,big,seen,ge⟩ := observe _ eq
  rcases origin big seen with l | r
  · exact Nat.not_lt_of_ge (Nat.le_trans ge (below l)) smaller.1
  exact Nat.not_lt_of_ge (Nat.le_trans ge (below r)) smaller.2

#print axioms below
#print axioms goodList
#print axioms goodMul
#print axioms goodEval
#print axioms origin
#print axioms exclude

end SoleUniformOverlap
