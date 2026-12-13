import FrontierResearch.SoleSiteEnds

/-! Feed the site bound to the existing comparison program. -/
namespace FrontierResearch.SoleSiteDecide
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleBound SoleMixedBound
  SoleGraph SoleDecide Shape SoleSite SoleSiteEnds

def time (b M d : Nat) := 4 * cap b M + 2*b + (d+1)
def room (b M d : Nat) := cap b M + time b M d * b
def Fits (b M d : Nat) (s : Shape) := SoleSite.Good b M s ∧ ht s ≤ room b M d

variable {b M d : Nat} {u s t : Shape} {A : Body}

theorem space (b M d : Nat) : cap b M + b ≤ room b M d := by
  have h : 1 ≤ time b M d := by unfold time; omega
  have := Nat.mul_le_mul_right b h
  rw [Nat.one_mul] at this
  exact Nat.add_le_add_left this _

theorem Fits.small (h : ht s ≤ M) : Fits b M d s := by
  have := space b M d
  unfold cap at this
  exact ⟨.small h,by omega⟩

theorem Fits.call (p : Fits b M d (.fork R u)) : State b M u ∧ ht u ≤ cap b M := by
  have g := p.1.site
  have t := g.total
  rw [ht] at t
  exact ⟨⟨p.1.parts.2,g.call rfl⟩,by omega⟩

theorem next_rank (h : ht u ≤ cap (size A) M) :
    rank (word A u) + rank ((loop A).next (word A u)) ≤ 2 * cap (size A) M + size A := by
  change rank (word A u) + rank (body (word A .x) (word A u) A) ≤ _
  rw [← word_substShape,rank_word,rank_word]
  have g := height_substShape .x u A
  rw [ht] at g
  have := lower_height u
  have := lower_height (substShape .x u A)
  omega

theorem domain (g : size A+1 ≤ M) (clean : Clean A) (path : FromY A (d+1)) :
    SoleSiteGraph.Domain A d (room (size A) M d) (Fits (size A) M d) := by
  refine ⟨fun p => p.2,?_,?_,?_⟩
  · intro l u p
    have h := p.2
    rw [ht] at h
    exact ⟨⟨p.1.parts.1,by omega⟩,p.1.parts.2,by omega⟩
  · intro a u ha p
    have h := p.1.site.total
    have sp := space (size A) M d
    rw [ht,ht] at h
    refine ⟨⟨dupGood g p.1,by rw [sq,ht]; omega⟩,?_,?_⟩
    · by_cases z : u = .x
      · subst u
        exact bare g clean (Nat.le_refl _) p.1 ha
      · exact SoleSite.nonbare g clean (Nat.le_refl _) p.1 ha z
    · have := height_substShape a u A
      omega
  · intro u v i p q h
    obtain ⟨f,x₁⟩ := p.call
    have r₁ := next_rank x₁
    have r₂ := next_rank q.call.2
    have bound_i : i ≤ time (size A) M d := by unfold bound at h; unfold time; omega
    obtain ⟨a,z⟩ := iterates g clean (Nat.le_refl _) path f i
    exact ⟨a,Nat.le_trans z (Nat.add_le_add x₁ (Nat.mul_le_mul_right _ bound_i))⟩

def compare (A : Body) (d : Nat) (s t : Shape) : Bool :=
  let M := max (size A+1) (max (ht s) (ht t))
  visit A d (room (size A) M d) [] s t

/-- The complete decision is for all closed trees of the same letter
P x y = (x x) A(x,y), with exactly the syntax tests in Clean and FromY. -/
theorem correct (clean : Clean A) (path : FromY A (d+1)) (s t : Shape) :
    compare A d s t = true ↔ Equal (SoleCancel.input A s) (SoleCancel.input A t) := by
  rw [SoleCancel.equality]
  refine ⟨fun e => sound path e,fun e => ?_⟩
  obtain ⟨n,q⟩ := count e
  exact SoleSiteGraph.complete (n := n)
    (domain (Nat.le_max_left _ (max (ht s) (ht t))) clean path) path
    (.small (by omega)) (.small (by omega)) (by intro _ _ _ f; cases f) (.inl q)

def chain : Nat → Body → Body
  | 0,z => .fork .x z
  | m+1,z => .fork .x (chain m z)

def family (m : Nat) (l r : Shape) := Body.fork .y (chain m (update (.fork l r)))

theorem unary (s : Shape) : Clean (update s) ∧ pureY (update s) = true ∧
    inner (update s) = true ∧ prefixX (update s) = false ∧ update s ≠ .x := by
  induction s with
  | x => exact ⟨trivial,rfl,rfl,rfl,by decide⟩
  | fork l r i j =>
    change Clean (.fork (update l) (update r)) ∧ _
    have t : inner (.fork (update l) (update r)) = true := by
      cases h : update l with
      | y => exact j.2.1
      | _ => rfl
    have f : prefixX (.fork (update l) (update r)) = false := by
      cases h : update l with
      | x => exact (i.2.2.2.2 h).elim
      | _ => rfl
    refine ⟨⟨i.1,j.1,i.2.2.1,j.2.2.1,i.2.2.2.1,
        fun w => (i.2.2.2.2 w).elim,fun _ => j.2.2.2.2,fun _ => j.2.2.2.2⟩,?_,t,f,?_⟩
    · change (pureY (update l) && pureY (update r)) = true
      rw [i.2.1,j.2.1]; rfl
    · intro e; cases e

theorem chain_clean (m : Nat) (l r : Shape) :
    Clean (chain m (update (.fork l r))) ∧ inner (chain m (update (.fork l r))) = true ∧
    chain m (update (.fork l r)) ≠ .x ∧ chain m (update (.fork l r)) ≠ .y := by
  induction m with
  | zero =>
    have p := unary (.fork l r)
    simp [chain,Clean,Gate,inner,prefixX,update,Shape.fill] at p ⊢
    exact ⟨p.1,p.2.2.1⟩
  | succ m ih =>
    rw [chain,Clean]
    exact ⟨⟨trivial,ih.1,by simp [Gate,inner,prefixX,ih.2.2.2]; exact ih.2.1⟩,rfl,
      by simp⟩

/-- Any positive number m+1 of x prefixes and any non-leaf tree of y's. -/
theorem uniform (m : Nat) (l r s t : Shape) :
    compare (family m l r) 0 s t = true ↔
      Equal (SoleCancel.input (family m l r) s) (SoleCancel.input (family m l r) t) := by
  have h := chain_clean m l r
  apply correct (A := family m l r) _ (.more .here)
  unfold family
  rw [Clean]
  exact ⟨trivial,h.1,by simp [Gate,inner,prefixX,h.2.2.1]; exact h.2.1⟩

/-- y (x ((y y) y)) has an inner subtree of higher rank than the update. -/
def sample := family 0 R .x
def mixedSample := Body.fork (.fork .y .y) (.fork .x (.fork .y .y))

theorem mixed : Clean mixedSample := by decide
theorem forbidden : ¬ Clean (.fork .y (.fork .x .y)) := by decide

theorem yes :
    Equal (SoleCancel.input sample (.fork R .x))
      (SoleCancel.input sample (.fork R (substShape .x .x sample))) := by
  rw [SoleCancel.equality]
  apply J.first ((loop sample).empty_step rfl (word sample .x))
  change J _ (.ap _ (word sample (substShape .x .x sample)))
  rw [word_substShape]
  exact same _

theorem no :
    ¬ Equal (SoleCancel.input sample (.fork .x R))
      (SoleCancel.input sample (.fork R .x)) := by
  intro e
  exact SoleCancel.cross (b := sample) (d := 0) (.more .here) (by decide : R ≠ .x)
    ((SoleCancel.equality _ _ _).mp e)

#guard compare sample 0 (.fork R .x) (.fork R (substShape .x .x sample))
#guard !(compare sample 0 (.fork .x R) (.fork R .x))
#guard compare sample 0 (.fork (.fork .x R) R)
  (.fork (sq R) (substShape R R sample))

end FrontierResearch.SoleSiteDecide
