import FrontierResearch.SoleSiteGraph

/-! Only an application whose operator is P a can change its final
argument before splitting. Bound the height locally at these sites. -/
namespace FrontierResearch.SoleSite
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleBound SoleMixedBound
  SoleGraph SoleDecide Shape

def pureY : Body → Bool
  | .x => false
  | .y => true
  | .fork l u => pureY l && pureY u

def inner : Body → Bool
  | .fork .y t => pureY t
  | _ => true

def prefixX : Body → Bool
  | .fork .x _ => true
  | _ => false

/-- The root may be y T with T mixed. At every proper subtree y T
we require T to use y alone. -/
def Gate (l u : Body) : Prop :=
  inner l = true ∧ inner u = true ∧ prefixX l = false ∧
  (l = .x → u ≠ .y) ∧ (l = .y → u ≠ .x) ∧ (l = .fork .y .y → u ≠ .x)

def Clean : Body → Prop
  | .x | .y => True
  | .fork l u => Clean l ∧ Clean u ∧ Gate l u

instance (l u) : Decidable (Gate l u) := by unfold Gate; infer_instance

instance cleanDec : (a : Body) → Decidable (Clean a)
  | .x | .y => isTrue trivial
  | .fork l u => by
    have := cleanDec l
    have := cleanDec u
    rw [Clean]
    infer_instance

def Part (s : Shape) := ∃ a, s = .fork .x a

def cap (b M : Nat) := (M+b)+b + b*(M+b)

structure Site (b M : Nat) (l u : Shape) : Prop where
  left : ht l ≤ M+b
  right : Part u → ht u ≤ M+b
  call : l = R → Part u → ht u ≤ M
  total : ht (.fork l u) + b * ht l ≤ cap b M

def Good (b M : Nat) : Shape → Prop
  | .x => True
  | .fork l u => Good b M l ∧ Good b M u ∧ (Part l → Site b M l u)

variable {b M : Nat} {l a u s : Shape} {t v z : Body}

theorem Site.short (lh : ht l ≤ M+b) (rh : Part u → ht u ≤ M+b)
    (low : l = R → Part u → ht u ≤ M) (h : ht (.fork l u) ≤ (M+b)+b) :
    Site b M l u := by
  exact ⟨lh,rh,low,Nat.add_le_add h (Nat.mul_le_mul_left b lh)⟩

theorem Good.small (p : ht s ≤ M) : Good b M s := by
  induction s with
  | x => exact trivial
  | fork l u i j =>
    rw [ht] at p
    exact ⟨i (by omega), j (by omega), fun _ =>
      .short (by omega) (fun _ => by omega) (fun _ _ => by omega) (by rw [ht]; omega)⟩

theorem Good.parts (p : Good b M (.fork l u)) : Good b M l ∧ Good b M u := ⟨p.1,p.2.1⟩

theorem Good.site (p : Good b M (.fork (.fork .x a) u)) : Site b M (.fork .x a) u :=
  p.2.2 ⟨a,rfl⟩

theorem applyBody (p : Good b M a) (q : Good b M u) (clean : Clean t) (h : size t ≤ b)
    (step : ∀ {l v : Body}, Gate l v → size (.fork l v) ≤ b →
      Part (substShape a u l) → Site b M (substShape a u l) (substShape a u v)) :
    Good b M (substShape a u t) := by
  induction t with
  | x => exact p
  | y => exact q
  | fork l v i j =>
    rw [Clean] at clean
    have g := step clean.2.2 h
    rw [size] at h
    exact ⟨i clean.1 (by omega),j clean.2.1 (by omega),g⟩

theorem nonleaf (x₁ : a ≠ .x) (y₁ : u ≠ .x) (t : Body) :
    substShape a u t ≠ .x := by
  cases t with
  | x => exact x₁
  | y => exact y₁
  | fork => exact fun h => by cases h

theorem leaf (x₁ : a ≠ .x) (y₁ : u ≠ .x) (p : Part (substShape a u t)) :
    t = .x ∨ t = .y := by
  cases t with
  | x => exact .inl rfl
  | y => exact .inr rfl
  | fork l v =>
    obtain ⟨_,e⟩ := p
    exact (nonleaf x₁ y₁ l (Shape.fork.inj e).1).elim

/-- When both substituted words are applications, a site with a
partial ending must use two copies of the same word. -/
theorem equal_tips (x₁ : a ≠ .x) (y₁ : u ≠ .x) (g : Gate t v)
    (p : Part (substShape a u t)) (q : Part (substShape a u v)) :
    substShape a u t = substShape a u v := by
  rcases leaf x₁ y₁ p with rfl|rfl <;> rcases leaf x₁ y₁ q with rfl|rfl
  · rfl
  · exact (g.2.2.2.1 rfl rfl).elim
  · exact (g.2.2.2.2.1 rfl rfl).elim
  · rfl

theorem nonbare (g : b+1 ≤ M) (clean : Clean z) (h : size z ≤ b)
    (p : Good b M (.fork (.fork .x a) u)) (x₁ : a ≠ .x) (y₁ : u ≠ .x) :
    Good b M (substShape a u z) := by
  have cut := p.site
  have ha := cut.left
  rw [ht] at ha
  apply applyBody p.parts.1.parts.2 p.parts.2 clean h
  intro l v w sz pl
  have tips := fun q => equal_tips x₁ y₁ w pl q
  have left : ht (substShape a u l) ≤ M+b := by
    rcases leaf x₁ y₁ pl with rfl|rfl
    · change ht a ≤ _; omega
    · exact cut.right pl
  refine ⟨left,fun q => (tips q) ▸ left,?_,?_⟩
  · intro e q
    rw [← tips q,e]
    change 1 ≤ M
    omega
  have r := height_substShape a u (.fork l v)
  rw [substShape] at r
  rcases leaf x₁ y₁ pl with rfl|rfl
  · have t := cut.total
    rw [ht,ht,ht,Nat.zero_max,Nat.mul_succ] at t
    change ht _ + b * ht a ≤ _
    omega
  · have c := cut.right pl
    have m := Nat.mul_le_mul_left b c
    change ht _ + b * ht u ≤ _
    unfold cap
    omega

theorem dupGood (g : b+1 ≤ M) (p : Good b M (.fork (.fork .x a) u)) :
    Good b M (sq a) := by
  have q := p.parts.1.parts.2
  have t := p.site.left
  rw [ht] at t
  exact ⟨q,q,fun _ => .short (by omega) (fun _ => by omega)
    (fun h _ => by rw [h]; change 1 ≤ M; omega) (by rw [ht]; omega)⟩

end FrontierResearch.SoleSite
