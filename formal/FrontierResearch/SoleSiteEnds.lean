import FrontierResearch.SoleSite

/-! Bare endings and recursive calls are the two substitutions
that can put a bare P inside a new subtree. -/
namespace FrontierResearch.SoleSiteEnds
open Lambda Head Traces Orbit SoleRank SoleClock SoleBound SoleMixedBound Shape SoleSite

variable {b M d : Nat} {a u : Shape} {l v t z : Body}

theorem onlyY (h : a ≠ .x) (p : substShape a .x l = .x) : l = .y := by
  cases l with
  | x => exact (h p).elim
  | y => rfl
  | fork => cases p

theorem pure_height (p : pureY t = true) (a : Shape) :
    ht (substShape a .x t) = size t := by
  induction t with
  | x => cases p
  | y => rfl
  | fork l u i j =>
    rw [pureY,Bool.and_eq_true] at p
    rw [substShape,ht,size,i p.1,j p.2]

theorem bare_child (h : a ≠ .x) (w : inner t = true) (p : Part (substShape a .x t)) :
    t = .x ∨ ht (substShape a .x t) ≤ size t := by
  cases t with
  | x => exact .inl rfl
  | y => obtain ⟨_,f⟩ := p; cases f
  | fork l v =>
    obtain ⟨_,f⟩ := p
    cases onlyY h (Shape.fork.inj f).1
    exact .inr (Nat.le_of_eq (pure_height (t := .fork .y v) (by
      change pureY v = true at w
      simp [pureY,w]) a))

theorem bare_call (h : a ≠ .x) (p : substShape a .x t = R) :
    a = R ∨ t = .fork .y .y := by
  cases t with
  | x => exact .inl p
  | y => cases p
  | fork l v =>
    exact .inr (congr (congrArg Body.fork (onlyY h (Shape.fork.inj p).1))
      (onlyY h (Shape.fork.inj p).2))

theorem bare (g : b+1 ≤ M) (clean : Clean z) (h : size z ≤ b)
    (p : Good b M (.fork (.fork .x a) .x)) (x₁ : a ≠ .x) :
    Good b M (substShape a .x z) := by
  have ha := p.site.left
  rw [ht] at ha
  have small : ∀ {t}, inner t = true → size t ≤ b → Part (substShape a .x t) →
      ht (substShape a .x t) ≤ M+b := by
    intro t w k f
    rcases bare_child x₁ w f with rfl|r
    · change ht a ≤ _; omega
    · omega
  apply applyBody p.parts.1.parts.2 p.parts.2 clean h
  intro l v w sz pl
  have r := height_substShape a .x (.fork l v)
  rw [substShape,ht] at r
  rw [size] at sz
  apply Site.short (small w.1 (by omega) pl) (small w.2.1 (by omega)) _ (by
    rw [size] at r; omega)
  intro e q
  rcases bare_child x₁ w.2.1 q with rfl|f
  · rcases bare_call x₁ e with g'|g'
    · change ht a ≤ M
      rw [g']
      change 1 ≤ M
      omega
    · exact (w.2.2.2.2.2 g' rfl).elim
  · omega

theorem onlyX (h : u ≠ .x) (p : substShape .x u l = .x) : l = .x := by
  cases l with
  | x => rfl
  | y => exact (h p).elim
  | fork => cases p

/-- A new active site can only use the supplied partial state as operator. -/
theorem call_op (h : u ≠ .x) (w : prefixX t = false) (p : Part (substShape .x u t)) :
    t = .y := by
  cases t with
  | x => obtain ⟨_,e⟩ := p; cases e
  | y => rfl
  | fork l v =>
    obtain ⟨_,e⟩ := p
    cases onlyX h (Shape.fork.inj e).1
    cases w

def State (b M : Nat) (u : Shape) := Good b M u ∧ (Part u → ht u ≤ M)

theorem advance (g : b+1 ≤ M) (clean : Clean z) (h : size z ≤ b) (path : FromY z (d+1))
    (p : State b M u) : State b M (substShape .x u z) := by
  by_cases h₀ : u = .x
  · subst u
    have q := height_substShape .x .x z
    rw [ht] at q
    exact ⟨.small (by omega),fun _ => by omega⟩
  constructor
  · apply applyBody (show Good b M .x from trivial) p.1 clean h
    intro l v w sz pl
    cases call_op h₀ w.2.2.1 pl
    have hu := p.2 pl
    have r := height_substShape .x u (.fork .y v)
    rw [substShape,ht] at r
    have sh : ht (substShape .x u v) ≤ M+b := by rw [ht] at r; omega
    apply Site.short (by change ht u ≤ _; omega) (fun _ => sh) _ (by omega)
    intro e _
    change u = R at e
    have h₁ : ht u = 1 := by rw [e]; rfl
    rw [ht] at r
    omega
  · intro f
    obtain ⟨_,e⟩ := f
    have q := SoleClock.second path
      (show 0 < rank (word z u) by rw [rank_word]; exact positive h₀)
    change Deep (body (word z .x) (word z u) z) at q
    rw [← word_substShape,e] at q
    cases q

theorem iterates (g : b+1 ≤ M) (clean : Clean z) (h : size z ≤ b) (path : FromY z (d+1))
    (p : State b M u) (i : Nat) :
    Good b M (iterate z i u) ∧ ht (iterate z i u) ≤ ht u + i*b := by
  induction i generalizing u with
  | zero => simpa [iterate] using p.1
  | succ i ih =>
    obtain ⟨a,w⟩ := ih (advance g clean h path p)
    have q := height_substShape .x u z
    rw [ht] at q
    rw [iterate,Nat.succ_mul]
    exact ⟨a,by omega⟩

end FrontierResearch.SoleSiteEnds
