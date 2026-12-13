import FrontierResearch.SoleGraph

/-! Search simple paths. The enormous list of possible vertices is used
only as a termination measure, never as an input to the algorithm. -/
namespace FrontierResearch.SoleDecide
open Lambda Head Traces SoleRank SoleProof SoleClock SoleBound SoleGraph SoleMixedBound Shape

abbrev Seen := List (Shape × Shape)

def remaining (k : Nat) : Seen → Seen
  | [] =>
    let ws := pool (limit k)
    ws.flatMap fun s => ws.map (fun t => (s,t))
  | p :: ps => (remaining k ps).filter fun q => decide (q ≠ p)

variable {k n d : Nat} {s t u v : Shape} {A : Body} {ps : Seen}

theorem available (l : ht s ≤ limit k) (r : ht t ≤ limit k) (h : (s,t) ∉ ps) :
    (s,t) ∈ remaining k ps := by
  induction ps with
  | nil =>
    exact List.mem_flatMap.mpr ⟨s,present l,List.mem_map.mpr ⟨t,present r,rfl⟩⟩
  | cons a ps ih =>
    simp only [List.mem_cons,not_or] at h
    exact List.mem_filter.mpr ⟨ih h.2,decide_eq_true h.1⟩

def Fresh (k : Nat) (ps : Seen) (s t : Shape) : Prop :=
  ht s ≤ limit k ∧ ht t ≤ limit k ∧ (s,t) ∉ ps

instance (k ps s t) : Decidable (Fresh k ps s t) := by unfold Fresh; infer_instance

theorem drop (f : Fresh k ps s t) :
    (remaining k ((s,t)::ps)).length < (remaining k ps).length := by
  rw [remaining]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨(s,t),available f.1 f.2.1 f.2.2,by simp⟩

def visit (A : Body) (d k : Nat) (ps : Seen) (s t : Shape) : Bool :=
  if r s ≠ r t then false
  else if k+1 < r s then
    match s,t with
    | .fork l a, .fork m c => visit A d k ps l m && visit A d k ps a c
    | _,_ => false
  else if _f : Fresh k ps s t then
    clause A d (fun u v => visit A d k ((s,t)::ps) u v) s t
  else false
termination_by ((remaining k ps).length, ht s)
decreasing_by
  · apply Prod.Lex.right; rw [ht]; omega
  · apply Prod.Lex.right; rw [ht]; omega
  · exact Prod.Lex.left _ _ (drop _f)

theorem sound (path : FromY A (d+1)) (h : visit A d k ps s t = true) : Eqv A s t := by
  induction ps,s,t using visit.induct k with
  | case1 _ _ _ p => rw [visit.eq_def,if_pos p] at h; cases h
  | case2 _ l a m c p q il ir =>
    rw [visit.eq_def,if_neg q,if_pos p] at h
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
    exact .split (il f) (ir g)
  | case3 _ _ _ p q bad =>
    rw [visit.eq_def,if_neg p,if_pos q] at h
    split at h
    · exact (bad _ _ _ _ rfl rfl).elim
    · cases h
  | case4 _ _ _ p q f ih =>
    rw [visit.eq_def,if_neg p,if_neg q,dif_pos f] at h
    exact SoleGraph.sound path ih h
  | case5 _ _ _ p q f =>
    rw [visit.eq_def,if_neg p,if_neg q,dif_neg f] at h
    cases h

/-- Ancestors have no proof at the current price or below. -/
def Clear (A : Body) (n : Nat) (ps : Seen) : Prop :=
  ∀ {s t i}, (s,t) ∈ ps → i ≤ n → D i (word A s) (word A t) → False

theorem cheaper (g : Clear A n ps) (h : i ≤ n) : Clear A i ps :=
  fun p q => g p (Nat.le_trans q h)

theorem completeOn {Q : Shape → Prop} (dom : Domain A k Q) (a : FromY A (d+1))
    (p : Q s) (q : Q t) (g : Clear A n ps)
    (e : D n (word A s) (word A t)) : visit A d k ps s t = true := by
  induction n using Nat.strongRecOn generalizing s t ps with
  | ind n ih =>
    by_cases short : Below A n s t
    · obtain ⟨i,l,w⟩ := short
      exact ih i l p q (cheaper g (Nat.le_of_lt l)) w
    have eq := ranks e
    rw [visit.eq_def,if_neg (fun p => p eq)]
    split
    · rename_i y
      have z : k+1 < r t := by omega
      cases s with
      | x => cases Nat.not_lt_zero _ y
      | fork l o₁ =>
        cases t with
        | x => cases Nat.not_lt_zero _ z
        | fork m w =>
          obtain ⟨⟨i,h,f⟩,⟨j,o,f'⟩⟩ := children e (high (dom.good p) y _) (high (dom.good q) z _)
            (use_word A (.fork l o₁)) (use_word A (.fork m w))
          exact Bool.and_eq_true_iff.mpr
            ⟨ih i h (dom.parts p).1 (dom.parts q).1 (cheaper g (Nat.le_of_lt h)) f,
              ih j o (dom.parts p).2 (dom.parts q).2 (cheaper g (Nat.le_of_lt o)) f'⟩
    · rename_i y
      have bound : ∀ u, Good k u → r u ≤ k+1 → ht u ≤ limit k :=
        fun _ h l => Nat.le_trans (height_bound h) (Nat.mul_le_mul_left k (Nat.succ_le_succ l))
      have fresh : Fresh k ps s t :=
        ⟨bound s (dom.good p) (by omega),bound t (dom.good q) (by omega),fun f => g f (Nat.le_refl _) e⟩
      rw [dif_pos fresh]
      refine dom.complete a ?_ p q e
      rintro u v l r ⟨i,h,w⟩
      refine ih i h l r ?_ w
      intro s₁ t₁ j m z f
      rcases List.mem_cons.mp m with m|m
      · cases m; exact short ⟨_,by omega,f⟩
      · exact g m (by omega) f

theorem complete (safe : Safe A) (a : FromY A (d+1)) (b : 1 ≤ k) (c : size A ≤ k)
    (p : Good k s) (q : Good k t) (g : Clear A n ps)
    (e : D n (word A s) (word A t)) : visit A d k ps s t = true :=
  completeOn (safeDomain safe b c) a p q g e

def unary (s : Shape) := s.fill Word.app (.atom (.fork .x .x))

theorem eta (s) : Equal (mix .x s) (embed (unary s)) := by
  refine .path ?_
  suffices Lambda.Steps (mix .x s).term (embed (unary s)).term from this
  induction s with
  | x => exact .more (.under (.eta (.ap (.var 0) (.var 0)))) (.refl _)
  | fork _ _ l r => exact l.app r

/-- One algorithm for the grammar in SoleMixedBound.Safe. -/
def mixed (b : Body) (_ : Safe b) (s t : Shape) : Bool :=
  match b with
  | .fork l _ => visit b (levels l) (max (size b) (max (ht s) (ht t))) [] s t
  | .x | .y => decide (code (unary s) = code (unary t))

theorem mixed_correct (b : Body) (safe : Safe b) (s t : Shape) :
    mixed b safe s t = true ↔ Equal (SoleCancel.input b s) (SoleCancel.input b t) := by
  have path := shape safe
  cases b with
  | x => cases path
  | y =>
    rw [mixed,ChurchRosser.unary_equal]
    exact ⟨fun e => .trans (eta s) (.trans e (.symm (eta t))),
      fun e => .trans (.symm (eta s)) (.trans e (eta t))⟩
  | fork l r =>
    change FromY (.fork l r) (levels l+1) at path
    rw [mixed,SoleCancel.equality]
    refine ⟨fun e => sound path e,?_⟩
    intro h
    obtain ⟨n,e⟩ := count h
    exact complete safe path (by rw [size]; omega) (Nat.le_max_left _ _)
      (.small (by omega)) (.small (by omega)) (by intro _ _ _ f; cases f) e

def compare (A s t : Shape) : Bool := mixed (update A) (.unary A) s t

/-- The original unary-update theorem, including the η case. -/
theorem correct (A s t : Shape) :
    compare A s t = true ↔ Equal (mix A s) (mix A t) :=
  mixed_correct (update A) (.unary A) s t

/-- η at the leaf, unequal classes and a clock discrepancy. -/
theorem leaf : Equal (mix .x (.fork .x R)) (mix .x (.fork R R)) := by
  apply (correct _ _ _).mp
  decide

theorem asynchronous : Equal (mix R (.fork R .x)) (mix R (.fork R R)) := by
  rw [mixed_iff,translation,translation]
  exact .first ((loop (update R)).empty_step rfl _) (same _)

theorem mismatch : ¬ Equal (mix R (.fork R .x)) (mix R (.fork .x R)) := by
  rw [mixed_iff,translation,translation]
  intro p
  obtain ⟨_,e⟩ := count p
  exact no_cross (start R) (by decide : R ≠ Shape.x) (SoleProof.flip e)

-- Run the program as an additional smoke test, including a failure at equal rank.
#guard compare R (.fork R .x) (.fork R R)
#guard !(compare R (.fork R R) (.fork R (.fork .x R)))
#guard compare .x (.fork .x R) (.fork R R)

/-- P x y = (x x) ((y x) y). Taking a root step can reproduce the input. -/
def loopBody : Body := .fork (.fork .y .x) .y
theorem loopSafe : Safe loopBody := .more .pair (.unary .x)

theorem mixed_yes :
    Equal (SoleCancel.input loopBody (.fork R .x))
      (SoleCancel.input loopBody (.fork R (.fork R .x))) := by
  rw [SoleCancel.equality]
  exact .first ((loop loopBody).empty_step rfl _) (same _)

theorem mixed_no :
    ¬ Equal (SoleCancel.input loopBody (.fork R (.fork .x R)))
      (SoleCancel.input loopBody (.fork R (.fork R .x))) := by
  have p : FromY loopBody (1+1) := .more (.more .here)
  rw [SoleCancel.cancellation p (show r (.fork .x R) = r (.fork R .x) from rfl)]
  intro g
  exact SoleCancel.cross p (by decide : R ≠ .x) ((SoleCancel.equality _ _ _).mp g.2)

#guard mixed loopBody loopSafe (.fork R .x) (.fork R (.fork R .x))
#guard !(mixed loopBody loopSafe (.fork R .x) (.fork R R))

#guard !(mixed loopBody loopSafe (.fork R (.fork .x R)) (.fork R (.fork R .x)))

end FrontierResearch.SoleDecide
