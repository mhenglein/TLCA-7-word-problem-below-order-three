import FrontierResearch.Meeting

/-! An interface for simulating increasing finite-stage equivalences.
The machine must return with canonical data, but may take different amounts
of time and traverse arbitrary internal states. -/
namespace FrontierResearch.Checkpoint
open Machine Meeting Lambda

structure Stages where
  link : Nat → Nat → Nat → Bool
  refl : ∀ t x, link t x x = true
  symm : ∀ {t x y}, link t x y = true → link t y x = true
  trans : ∀ {t x y z}, link t x y = true → link t y z = true → link t x z = true
  grow : ∀ {t x y}, link t x y = true → link (t+1) x y = true

/-- Least successful test through n, or n if all fail. -/
def pick (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => let z := pick test n; if test z then z else n+1

theorem least (test : Nat → Bool) {n m} (le : m ≤ n) (ok : test m = true) :
    test (pick test n) = true ∧ pick test n ≤ m := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨ok, Nat.le_refl _⟩
  | succ n ih =>
    have bound : pick test n ≤ n := by
      clear ih le
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => simp only [pick]; split <;> omega
    simp only [pick]
    split
    · refine ⟨by assumption, ?_⟩
      by_cases h : m ≤ n
      · exact (ih h).2
      · omega
    · have last : m = n+1 := by
        by_cases h : m ≤ n
        · exact absurd (ih h).1 (by assumption)
        · omega
      exact ⟨last ▸ ok, by omega⟩

variable (s : Stages)

def label (t x : Nat) := pick (s.link t x) x

theorem belongs (t x) : s.link t x (label s t x) = true :=
  (least (s.link t x) (Nat.le_refl x) (s.refl t x)).1

theorem label_le {t x y} (h : s.link t x y = true) : label s t x ≤ y := by
  by_cases e : y ≤ x
  · exact (least (s.link t x) e h).2
  · exact Nat.le_trans (least (s.link t x) (Nat.le_refl x) (s.refl t x)).2 (by omega)

theorem stage_iff (t x y) : label s t x = label s t y ↔ s.link t x y = true := by
  constructor
  · intro e
    have h := belongs s t x
    rw [e] at h
    exact s.trans h (s.symm (belongs s t y))
  · intro h
    exact Nat.le_antisymm (label_le s (s.trans h (belongs s t y)))
      (label_le s (s.trans (s.symm h) (belongs s t x)))

/-- After a round, forgetting the original input loses nothing. -/
theorem forget (t x) : label s (t+1) (label s t x) = label s (t+1) x :=
  (stage_iff s _ _ _).mpr (s.grow (s.symm (belongs s t x)))

/-- Local contract, one stage at a time. Every intermediate address is
different from entry. The caller supplies the concrete program and mark. -/
structure Returns (p : List Instr) (pc : Nat) (mark : Nat → Nat → Config) : Prop where
  addr : ∀ t x, (mark t x).pc = pc
  inside : pc < p.length
  unique : ∀ {t u x y}, mark t x = mark u y → t = u ∧ x = y
  round : ∀ t x, ∃ k, 0 < k ∧
    run p (mark t x) k = mark (t+1) (label s (t+1) x) ∧
    ∀ j, 0 < j → j < k → (run p (mark t x) j).pc ≠ pc

variable {s} {p : List Instr} {pc : Nat} {mark : Nat → Nat → Config}

theorem later {a b : Config} {i j : Nat} (h : run p a i = run p b j) (k : Nat) :
    run p a (i+k) = run p b (j+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg (machineStep p) ih

theorem start (r : Returns s p pc mark) (t x) : run p (mark t x) 0 = mark t x := by
  have h : (mark t x).pc ≤ p.length := by rw [r.addr]; exact Nat.le_of_lt r.inside
  simp [run, normalize, clip, Nat.min_eq_left h]

def init (s : Stages) (mark : Nat → Nat → Config) (x : Nat) := mark 0 (label s 0 x)

theorem visits (r : Returns s p pc mark) (x t) :
    ∃ i, t ≤ i ∧ run p (init s mark x) i = mark t (label s t x) := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,start r _ _⟩
  | succ t ih =>
    obtain ⟨i,hi,atMark⟩ := ih
    obtain ⟨k,hk,move,_⟩ := r.round t (label s t x)
    have e := later (atMark.trans (start r _ _).symm) k
    rw [Nat.zero_add, move, forget] at e
    exact ⟨i+k,by omega,e⟩

theorem clean (r : Returns s p pc mark) (x t i)
    (h : (run p (mark t (label s t x)) i).pc = pc) :
    ∃ u, run p (mark t (label s t x)) i = mark u (label s u x) := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    by_cases z : i = 0
    · exact ⟨t, z.symm ▸ start r _ _⟩
    obtain ⟨k,hk,move,away⟩ := r.round t (label s t x)
    have le : k ≤ i := by
      by_cases lt : i < k
      · exact absurd h (away i (by omega) lt)
      · omega
    rw [forget] at move
    have e := later (move.trans (start r _ _).symm) (i-k)
    rw [Nat.add_sub_of_le le, Nat.zero_add] at e
    rw [e] at h ⊢
    exact ih (i-k) (by omega) (t+1) h

/-- From any accidental meeting, wait until the first path is at a
checkpoint. The second path is then at the very same checkpoint. -/
theorem transfer (r : Returns s p pc mark) (x y : Nat) :
    Equal (call p (init s mark x)) (call p (init s mark y)) ↔
      ∃ t, s.link t x y = true := by
  rw [meet_iff]
  constructor
  · rintro ⟨i,j,h⟩
    obtain ⟨k,le,hk⟩ := visits r x i
    have a := later h (k-i)
    rw [Nat.add_sub_of_le le,hk] at a
    have atEntry := (congrArg Config.pc a).symm.trans (r.addr _ _)
    obtain ⟨u,e⟩ := clean r y 0 (j+(k-i)) atEntry
    obtain ⟨rfl,same⟩ := r.unique (a.trans e)
    exact ⟨_, (stage_iff s _ x y).mp same⟩
  · rintro ⟨t,h⟩
    obtain ⟨i,_,hi⟩ := visits r x t
    obtain ⟨j,_,hj⟩ := visits r y t
    exact ⟨i,j,by rw [hi,hj,(stage_iff s _ _ _).mpr h]⟩

/-- A real three-instruction program witnesses the contract. At each visit
the first counter is the stage and the second is the unchanged datum. -/
def discrete : Stages where
  link := fun _ x y => x == y
  refl := by intros; simp
  symm := by simp
  trans := by simp
  grow := fun h => h

def tick : List Instr := [.incA, .incB, .decB 0]

def pair (t x : Nat) : Config := ⟨0,t,x⟩

theorem tick_returns : Returns discrete tick 0 pair where
  addr := fun _ _ => rfl
  inside := by decide
  unique := by
    intro t u x y e
    exact ⟨congrArg Config.a e, congrArg Config.b e⟩
  round := by
    intro t x
    have eq : label discrete (t+1) x = x :=
      (eq_of_beq (belongs discrete (t+1) x)).symm
    rw [eq]
    refine ⟨3,by decide,rfl,?_⟩
    intro i lo hi
    have cases' : i = 1 ∨ i = 2 := by omega
    rcases cases' with rfl|rfl <;> exact Nat.succ_ne_zero _

theorem tick_iff (x y : Nat) :
    Equal (call tick (init discrete pair x)) (call tick (init discrete pair y)) ↔ x = y := by
  rw [transfer tick_returns]
  exact ⟨fun ⟨_,e⟩ => eq_of_beq e, fun h => ⟨0, by simp [discrete, h]⟩⟩

end FrontierResearch.Checkpoint
