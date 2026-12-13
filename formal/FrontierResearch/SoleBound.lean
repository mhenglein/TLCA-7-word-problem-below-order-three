import FrontierResearch.SoleProof

/-! A uniform size bound on comparison vertices. When two large terms
meet, their outer applications can be split before storing the pair. -/
namespace FrontierResearch.SoleBound
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof Shape

def update (A : Shape) := A.fill Body.fork Body.y
def word (b : Body) (s : Shape) := s.fill W.ap (loop b).atom
def mix (A : Shape) (s : Shape) := s.fill Mix.app (.binary (loop (update A)).code)
def applyTo (A s : Shape) := A.fill Shape.fork s
def power (A : Shape) : Nat → Shape → Shape
  | 0,s => s
  | i+1,s => power A i (applyTo A s)

def depth : Shape → Nat
  | .x => 0
  | .fork l _ => depth l + 1

def ht : Shape → Nat
  | .x => 0
  | .fork l r => max (ht l) (ht r) + 1

def r : Shape → Nat
  | .x => 0
  | .fork l t => (if r l = 0 then r t else r l) + 1

variable {A s t u v a l : Shape} {b : Body} {k : Nat}

theorem start (A : Shape) : FromY (update A) (depth A) := by
  induction A with
  | x => exact .here
  | fork _ _ l _ => exact .more l

theorem translation (A s) : closed (mix A s) = word (update A) s := by
  induction s with
  | x => rfl
  | fork _ _ l r => exact congr (congrArg W.ap l) r

theorem rank_word (b s) : rank (word b s) = r s := by
  induction s <;> simp_all [rank,r,word,Shape.fill,Program.atom]

theorem use_word (b s) : Uses b (word b s) := by
  induction s with
  | x => rfl
  | fork _ _ l r => exact ⟨l,r⟩

theorem closed_word (b s) : (word b s).up 0 = word b s := by
  induction s with
  | x => rfl
  | fork _ _ l r => simpa only [word,Shape.fill,up_ap] using congr (congrArg W.ap l) r

theorem plug (b A s x) : word b (applyTo A s) = body x (word b s) (update A) := by
  induction A with
  | x => rfl
  | fork _ _ l r => exact congr (congrArg W.ap l) r

theorem iter (A i s) :
    word (update A) (power A i s) = (loop (update A)).state i (word (update A) s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [power,ih,plug _ _ _ (loop (update A)).atom]
    rfl

theorem pos (s t) : 0 < r (.fork s t) := Nat.zero_lt_succ _

theorem growth (h : 0 < r s) (A) : r (applyTo A s) = r s + depth A := by
  rw [← rank_word (update A),plug _ _ _ (loop (update A)).atom]
  rw [← rank_word (update A)] at h
  rw [plus (start A) h,rank_word]

theorem height (A s) : ht (applyTo A s) = ht s + ht A := by
  induction A with
  | x => rfl
  | fork l r p q =>
    change ht (.fork (applyTo l s) (applyTo r s)) = _
    rw [ht,ht,p,q]
    omega

theorem lower_height (s) : r s ≤ ht s := by
  induction s with
  | x => exact Nat.le_refl _
  | fork l t p q => rw [r,ht]; split <;> omega

def R : Shape := .fork .x .x

theorem positive (h : s ≠ .x) : 0 < r s := by
  cases s with
  | x => exact (h rfl).elim
  | fork => exact pos _ _

theorem deep_word (h : l ≠ .x) (b a) : Deep (word b (.fork l a)) := by
  cases l with
  | x => exact (h rfl).elim
  | fork => exact .mk _ _ _

theorem rank_one (p : 0 < r s) (q : r s = 1) : s = R := by
  cases s with
  | x => cases p
  | fork l t =>
    rw [r] at q
    cases l with
    | fork a c =>
      have := pos a c
      split at q <;> omega
    | x =>
      rw [r,if_pos rfl] at q
      cases t with
      | x => rfl
      | fork a c => have := pos a c; omega

/-- A non-bare operator precludes a newly formed partial. -/
inductive Good (k : Nat) : Shape → Prop
  | small {s : Shape} : ht s ≤ k → Good k s
  | node {s t : Shape} : Good k s → Good k t → 0 < r s →
      ht (.fork s t) ≤ k * (r (.fork s t) + 1) → Good k (.fork s t)

theorem parts (p : Good k a) (e : a = .fork s t) : Good k s ∧ Good k t := by
  subst a
  cases p with
  | small h => rw [ht] at h; exact ⟨.small (by omega),.small (by omega)⟩
  | node l r _ _ => exact ⟨l,r⟩

theorem left (p : Good k (.fork s t)) : Good k s := (parts p rfl).1
theorem right (p : Good k (.fork s t)) : Good k t := (parts p rfl).2

theorem stored (p : Good k (.fork .x s)) : ht s < k := by
  cases p with
  | small h => rw [ht] at h; omega
  | node _ _ h => cases h

theorem partial_small (p : Good k a) (e : a = .fork .x s) : ht a ≤ k := by
  subst a
  have := stored p
  rw [ht,ht]
  omega

theorem high (p : Good k (.fork s t)) (g : k+1 < r (.fork s t)) (b) :
    Deep (word b s) := by
  cases s with
  | x =>
    have := stored p
    have := lower_height (.fork .x t)
    rw [ht,ht] at this
    omega
  | fork l u =>
    cases l with
    | x =>
      have := stored (left p)
      have l := lower_height (.fork .x u)
      rw [ht,ht] at l
      rw [r,if_neg (Nat.ne_of_gt (pos _ _))] at g
      omega
    | fork => exact .mk _ _ _

theorem height_bound (p : Good k s) : ht s ≤ k * (r s + 1) := by
  cases p with
  | small h => rw [Nat.mul_succ]; omega
  | node _ _ _ h => exact h

theorem factor (p : Good k s) (h : ht A ≤ k) : Good k (applyTo A s) := by
  cases s with
  | x => exact .small (by rw [height]; simpa only [ht,Nat.zero_add] using h)
  | fork u v =>
    have g := pos u v
    induction A with
    | x => exact p
    | fork l t il it =>
      have initial := h
      rw [ht] at h
      refine .node (il (by omega)) (it (by omega)) ?_ ?_
      · change 0 < r (applyTo l (.fork u v))
        rw [growth g]
        omega
      change ht (applyTo (.fork l t) (.fork u v)) ≤ k * (r (applyTo (.fork l t) (.fork u v)) + 1)
      rw [height,growth g]
      have j := Nat.mul_le_mul_left k (show r (.fork u v) + 1 + 1 ≤
          r (.fork u v) + depth (.fork l t) + 1 by rw [depth]; omega)
      rw [Nat.mul_succ k (r (.fork u v)+1)] at j
      have := height_bound p
      omega

theorem repeated (p : Good k s) (h : ht A ≤ k) (i) : Good k (power A i s) := by
  induction i generalizing s with
  | zero => exact p
  | succ i ih => exact ih (factor p h)

theorem double (p : Good k s) (g : 1 ≤ k) : Good k (.fork s s) :=
  factor (A := .fork .x .x) p g

/-- This finite list will only be needed to prove the fuel bound. -/
def pool : Nat → List Shape
  | 0 => [.x]
  | n+1 => .x :: (pool n).flatMap fun s => (pool n).map (.fork s)

theorem present (p : ht s ≤ k) : s ∈ pool k := by
  induction k generalizing s with
  | zero => cases s with
    | x => simp [pool]
    | fork => rw [ht] at p; omega
  | succ k ih =>
    rw [pool]
    cases s with
    | x => exact .head _
    | fork l t =>
      rw [ht] at p
      exact .tail _ (List.mem_flatMap.mpr ⟨l,ih (by omega),
        List.mem_map.mpr ⟨t,ih (by omega),rfl⟩⟩)

def limit (k : Nat) := k * (k+2)

end FrontierResearch.SoleBound
