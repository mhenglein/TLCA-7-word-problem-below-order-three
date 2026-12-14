/-! Two bounds for a comparison whose large configurations are pairs of lists.
First, count the labels at successive last crossings. Then justify the
prohibition on repeated labels for rules inspecting two top frames. -/

namespace FrontierResearch.FrameBound

variable {α : Type}

/-- Above a given level, take a last low point of the final part of the path.
Its height can overshoot the level by at most one step. -/
theorem crossing {r : Nat → Nat} {n i h w : Nat} (start : i ≤ n) (low : r i ≤ h)
    (high : h < r n) (jump : ∀ k, k < n → r (k+1) ≤ r k + w) :
    ∃ j, i < j ∧ j ≤ n ∧ h < r j ∧ r j ≤ h+w ∧
      ∀ k, j ≤ k → k ≤ n → r j ≤ r k := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact (Nat.not_lt_of_ge low high).elim
  | succ n ih =>
    have left : i ≤ n := by
      by_cases e : i = n+1
      · subst i
        omega
      · omega
    have last := jump n (by omega)
    by_cases small : r (n+1) ≤ h+w
    · refine ⟨n+1, by omega, (Nat.le_refl _), high, small, ?_⟩
      intro k a b
      have : k = n+1 := by omega
      subst k
      exact Nat.le_refl _
    obtain ⟨j,a,b,c,d,f⟩ := ih left (by omega) (fun k e => jump k (by omega))
    refine ⟨j,a,by omega,c,d,?_⟩
    intro k g u
    by_cases eq : k = n+1
    · subst k
      omega
    · exact f k g (by omega)

/-- If every return to a high label first dips below the earlier height,
the initial bound plus one jump per available label suffices. -/
theorem cap (r : Nat → Nat) (label : Nat → α) (n base w : Nat)
    (labels : List α) (jump : ∀ k, k < n → r (k+1) ≤ r k + w)
    (cover : ∀ k, k ≤ n → base < r k → label k ∈ labels)
    (separate : ∀ i j, i < j → j ≤ n → base < r i →
      (∀ k, i ≤ k → k ≤ j → r i ≤ r k) → label i ≠ label j) :
    r n ≤ max base (r 0) + labels.length * w := by
  suffices bound : ∀ (m : Nat) (pool : List α), pool.length ≤ m →
      ∀ i h, i ≤ n → base ≤ h → r i ≤ h →
      (∀ k, i ≤ k → k ≤ n → h < r k → label k ∈ pool) → r n ≤ h + m*w by
    exact bound _ labels (Nat.le_refl _) 0 _ (Nat.zero_le _)
      (Nat.le_max_left ..) (Nat.le_max_right ..)
      (fun k _ a b => cover k a (by omega))
  intro m
  induction m with
  | zero =>
    intro pool len i h a _ _ allowed
    have : pool = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst pool
    by_cases e : r n ≤ h
    · omega
    · exact (List.not_mem_nil (allowed n a (Nat.le_refl _) (by omega))).elim
  | succ m ih =>
    intro pool len i h a b c allowed
    rw [Nat.succ_mul]
    by_cases e : r n ≤ h
    · omega
    obtain ⟨j,d,f,g,u,v⟩ := crossing a c (by omega) jump
    obtain ⟨l,u',rfl⟩ := List.mem_iff_append.mp (allowed j (by omega) f g)
    have shorter : (l ++ u').length ≤ m := by
      simp only [List.length_append, List.length_cons] at len ⊢
      omega
    have step := ih _ shorter j (h+w) f (by omega) u
    have next : ∀ k, j ≤ k → k ≤ n → h+w < r k → label k ∈ l ++ u' := by
      intro k jk kn hk
      have ne : j ≠ k := by
        intro eq
        subst k
        omega
      have sep := separate j k (by omega) kn (by omega) (fun l p q => v l p (by omega))
      have mem := allowed k (by omega) kn (by omega)
      simpa only [List.mem_append, List.mem_cons, Ne.symm sep, false_or] using mem
    have := step next
    omega

abbrev State (α : Type) := List α × List α
abbrev Rules (α : Type) := α → α → List α → List α → Prop

def join (u v : State α) : State α := (u.1 ++ v.1, u.2 ++ v.2)
def top (a b : α) (v : State α) : State α := (a :: v.1, b :: v.2)

def weight (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + weight w xs

/-- Each side stays strictly above the weight of its hidden tail. -/
def Above (w : α → Nat) (t x : State α) : Prop :=
  weight w t.1 < weight w x.1 ∧ weight w t.2 < weight w x.2

inductive Step (R : Rules α) : State α → State α → Prop where
  | rule (r : R a b l m) : Step R (top a b t) (join (l,m) t)

inductive Path (R : Rules α) : State α → State α → Prop where
  | one : Step R x y → Path R x y
  | more : Step R x y → Path R y z → Path R x z

inductive Segment (R : Rules α) (w : α → Nat) (t : State α) :
    State α → State α → Prop where
  | one : Above w t x → Step R x y → Above w t y → Segment R w t x y
  | more : Above w t x → Step R x y → Segment R w t y z → Segment R w t x z

variable {R : Rules α} {w : α → Nat} {t x y z : State α}

theorem split {p : State α} (h : Above w t (join p t)) :
    ∃ a b s, p = top a b s := by
  obtain ⟨_|⟨a,l⟩,_|⟨b,m⟩⟩ := p
  · exact (Nat.lt_irrefl _ h.1).elim
  · exact (Nat.lt_irrefl _ h.1).elim
  · exact (Nat.lt_irrefl _ h.2).elim
  · exact ⟨a,b,(l,m),rfl⟩

theorem readTop {a b : α} (e : Step R (top a b t) y) :
    ∃ l m, R a b l m ∧ y = join (l,m) t := by
  obtain ⟨tl,tr⟩ := t
  cases e with
  | rule r => exact ⟨_,_,r,rfl⟩

theorem replace {p : State α} (h : Above w t (join p t))
    (e : Step R (join p t) y) :
    ∃ q, y = join q t ∧ ∀ b, Step R (join p b) (join q b) := by
  obtain ⟨a,b,s,rfl⟩ := split h
  change Step R (top a b (join s t)) y at e
  obtain ⟨l,m,r,rfl⟩ := readTop e
  refine ⟨join (l,m) s, ?_, ?_⟩
  · simp [join, List.append_assoc]
  intro v
  have := Step.rule (t := join s v) r
  simpa [top, join, List.append_assoc] using this

/-- Copy the same finite nonempty sequence of rules over any two tails.
    The new sequence need not satisfy the height tests. -/
theorem replay (e : Segment R w t x z) (p : State α) (a : x = join p t) :
    ∃ q, z = join q t ∧ Above w t z ∧ ∀ b, Path R (join p b) (join q b) := by
  induction e generalizing p with
  | one h u v =>
    subst_vars
    obtain ⟨q,b,f⟩ := replace h u
    exact ⟨q,b,v,fun t' => .one (f t')⟩
  | more h u _ ih =>
    subst_vars
    obtain ⟨q,b,f⟩ := replace h u
    obtain ⟨r,c,v,g⟩ := ih q b
    exact ⟨r,c,v,fun t' => .more (f t') (g t')⟩

/-- Every path of basic calls has length at most the supplied budget. -/
inductive Safe (R : Rules α) : Nat → State α → Prop where
  | zero {v : State α} : (∀ y, ¬ Step R v y) → Safe R 0 v
  | succ {v : State α} : (∀ y, Step R v y → Safe R n y) → Safe R (n+1) v

theorem drop {n : Nat} (p : Path R x z) (safe : Safe R n x) :
    ∃ m, m < n ∧ Safe R m z := by
  induction p generalizing n with
  | one e =>
    cases safe with
    | zero f => exact (f _ e).elim
    | succ f => exact ⟨_,Nat.lt_succ_self _,f _ e⟩
  | more e _ ih =>
    cases safe with
    | zero f => exact (f _ e).elim
    | succ f =>
      obtain ⟨m,h,s⟩ := ih (f _ e)
      exact ⟨m,Nat.lt_succ_of_lt h,s⟩

theorem noLoop {a b : α} (f : ∀ t, ∃ s, Path R (top a b t) (top a b s))
    (n : Nat) (u : State α) : ¬ Safe R n (top a b u) := by
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    intro h
    obtain ⟨s,p⟩ := f u
    obtain ⟨m,d,g⟩ := drop p h
    exact ih m d s g

/-- Returning to the same two top symbols without exposing either original
    tail rules out every finite common bound on the paths. -/
theorem reject {a b : α} {u : State α}
    (p : Segment R w t (top a b t) (top a b u)) (n : Nat) :
    ¬ Safe R n (top a b t) := by
  obtain ⟨q,h,g,f⟩ := replay p ([a],[b]) rfl
  rw [h] at g
  obtain ⟨c,d,r,rfl⟩ := split g
  have ac : a = c := (List.cons.inj (congrArg Prod.fst h)).1
  have bd : b = d := (List.cons.inj (congrArg Prod.snd h)).1
  subst c d
  exact noLoop (fun v => ⟨join r v, f v⟩) n t

namespace Example

/-- A trace attaining the bound with two distinct high labels. -/
theorem needsTwo (f : Nat → α) (pool : List α)
    (w : Nat) (pos : 0 < w) (first : f 1 ∈ pool) (last : f 2 ∈ pool)
    (diff : f 1 ≠ f 2) : 2 ≤ pool.length := by
  have h := cap (fun k => k*w) f 2 0 w pool
    (fun k _ => Nat.le_of_eq (Nat.succ_mul k w))
    (by
      intro k hk h
      by_cases zero : k = 0
      · subst k
        simp at h
      by_cases one : k = 1
      · exact one.symm ▸ first
      · have : k = 2 := by omega
        exact this.symm ▸ last)
    (by
      intro i j ij jn h _
      by_cases zero : i = 0
      · subst i
        simp at h
      have : i = 1 := by omega
      have : j = 2 := by omega
      subst i j
      exact diff)
  simp only [Nat.zero_mul, Nat.max_self, Nat.zero_add] at h
  exact Nat.le_of_mul_le_mul_right h pos

def grow : Rules Bool := fun a b l m => a = true ∧ b = false ∧
  l = [true, false] ∧ m = [false, true]
def empty : State Bool := ([], [])
def tick : Bool → Nat := fun _ => 1

theorem expanding : Segment grow tick empty (top true false empty)
    (top true false ([false],[true])) :=
  .one (by unfold Above; decide)
    (Step.rule (R := grow) (l := [true,false]) (m := [false,true]) (t := empty)
      ⟨rfl,rfl,rfl,rfl⟩) (by unfold Above; decide)

theorem unbounded (n : Nat) : ¬ Safe grow n (top true false empty) :=
  reject expanding n

/-- The same heads occur twice, but both first tails are exposed.
    The shorter word finishes after one more step. -/
def pop : Rules Bool := fun _ _ l m => l = [] ∧ m = []

theorem dipped : Step pop (top true false ([true],[false])) (top true false empty) ∧
    ¬ Above tick ([true],[false]) (top true false empty) ∧
    Safe pop 2 (top true false ([true],[false])) := by
  refine ⟨Step.rule (R := pop) (l := []) (m := []) ⟨rfl,rfl⟩, ?_, .succ ?_⟩
  · exact fun h => Nat.lt_irrefl _ h.1
  intro y e
  obtain ⟨_,_,⟨rfl,rfl⟩,rfl⟩ := readTop e
  apply Safe.succ
  intro z f
  change Step pop (top true false empty) z at f
  obtain ⟨_,_,⟨rfl,rfl⟩,rfl⟩ := readTop f
  apply Safe.zero
  intro u impossible
  cases impossible

end Example

end FrontierResearch.FrameBound
