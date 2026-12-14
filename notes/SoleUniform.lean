/-!
The positive-pair argument in 2026-12-14-sole-uniform.md, sections 3–4.
The concrete value calculus and its alignment lemma are external.
Use zero-based offsets, so the last star of a positive group is at d*i-2.
-/
namespace SoleUniform

/-- Positions of constant groups in the x,x left sequence, not term size. -/
inductive At (d : Nat) : Nat → Nat → Nat → Nat → Nat → Prop
  | here {i j : Nat} : At d i j 0 i j
  | pos {i j n p q : Nat} (hj : 0 < j) (rest : At d j (i-1) n p q) :
      At d i j (d*i-1+n) p q
  | zero {i n p q : Nat} (rest : At d i (i-1) n p q) :
      At d i 0 (d*i-2+n) p q

variable {d t i j p q n r H c a s h : Nat}

theorem noRise (v : At d i j n p q) : max p q ≤ max i j := by
  induction v with
  | here => exact Nat.le_refl _
  | pos _ _ ih | zero _ ih => omega

/-- A high first coordinate must occur during the alternating part.
    The first high occurrence has an exact offset. -/
theorem high (hr : c+2 ≤ r) (gap : r+c < H)
    (v : At d r H n i j) (big : H ≤ i+c) :
    ∃ u, u ≤ c ∧ i = H-u ∧ j = r-u-1 ∧ (u = 0 → n = d*r-1) := by
  induction c generalizing r H n with
  | zero =>
    cases v with
    | here => omega
    | zero => omega
    | pos _ w =>
      generalize hx : r - 1 = l at w
      cases w with
      | here => exact ⟨0, by omega, by omega, by omega, by omega⟩
      | zero => omega
      | pos _ b =>
        have z := noRise b
        omega
  | succ c ih =>
    cases v with
    | here => omega
    | zero => omega
    | pos _ w =>
      generalize hx : r - 1 = l at w
      cases w with
      | here => exact ⟨0, by omega, by omega, by omega, by omega⟩
      | zero => omega
      | pos _ b =>
        subst l
        obtain ⟨u,le,e,f,_⟩ := ih (by omega) (by omega) b (by omega)
        exact ⟨u+1, by omega, by omega, by omega, by omega⟩

def Suffix (obs : Nat → Nat → Nat → Option Nat) (i j n p q : Nat) :=
  ∀ x, obs i j (n+x) = obs p q x

/-- Essential statements of the left block calculation and alignment.
    Alignment is needed only for suffixes matching a whole constant. -/
structure Trace (d t : Nat) where
  arity : 3 ≤ d
  threshold : 2 ≤ t
  obs : Nat → Nat → Nat → Option Nat
  last : ∀ {i j}, 0 < i → 0 < j → obs i j (d*i-2) = none
  prior : ∀ {i j m}, 0 < m → m < i → obs i j (d*m-2) = some (m-1)
  pos : ∀ {i j}, 0 < i → 0 < j → Suffix obs i j (d*i-1) j (i-1)
  zero : ∀ {i}, 0 < i → Suffix obs i 0 (d*i-2) i (i-1)
  align : ∀ {i j n p q}, 0 < i → t ≤ p → Suffix obs i j n p q →
    ∃ l m, At d i j n l m ∧ p ≤ l

variable (T : Trace d t)

theorem atSuffix (hi : 0 < i) (v : At d i j n p q) :
    Suffix T.obs i j n p q := by
  induction v with
  | here => intro x; simp
  | pos hj _ ih =>
    intro x
    rw [Nat.add_assoc, T.pos hi hj, ih hj]
  | zero _ ih =>
    intro x
    rw [Nat.add_assoc, T.zero hi, ih hi]

theorem firstEq (hi : 0 < i) (hj : 0 < j) (hp : 0 < p) (hq : 0 < q)
    (e : T.obs i j = T.obs p q) : i = p := by
  rcases Nat.lt_trichotomy i p with lt | same | gt
  · have f := T.last hi hj
    rw [e, T.prior hi lt] at f
    contradiction
  · exact same
  · have f := T.last hp hq
    rw [← e, T.prior hp gt] at f
    contradiction

/-- Read back both coordinates, even when the opposing second index is 1. -/
theorem readPair (hp : t ≤ p) (hpi : p ≤ i) (hj : 0 < j)
    (e : T.obs i j = T.obs p q) : i = p ∧ j = q := by
  have ht := T.threshold
  have ip : 0 < p := by omega
  have ii : 0 < i := by omega
  by_cases z : q = 0
  · subst q
    have f : Suffix T.obs i j (d*p-2) p (p-1) := by
      intro x
      rw [e, T.zero ip]
    obtain ⟨l,m,w,_⟩ := T.align ii hp f
    have le := Nat.mul_le_mul_left d hpi
    have two := Nat.mul_le_mul_left d hp
    have lo := Nat.mul_le_mul_left d ht
    have ar := T.arity
    generalize eoff : d*p-2 = offset at w
    cases w <;> omega
  have qq : 0 < q := by omega
  have u := firstEq T ii hj ip qq e
  subst i
  have f := T.pos ip hj
  have g := T.pos ip qq
  have b : T.obs j (p-1) = T.obs q (p-1) := by
    funext x
    rw [← f x, ← g x, e]
  exact ⟨rfl, firstEq T hj (by omega) qq (by omega) b⟩

theorem largeFirst (hr : c+2 ≤ r) (gap : r+c < H)
    (threshold : t+c ≤ H) (big : H ≤ p+c)
    (e : Suffix T.obs r H n p q) :
    ∃ u, u ≤ c ∧ p = H-u ∧ q = r-u-1 ∧ (u = 0 → n = d*r-1) := by
  have rpos : 0 < r := by omega
  have tp : t ≤ p := by omega
  obtain ⟨i,j,w,pi⟩ := T.align rpos tp e
  obtain ⟨u,le,a₁,a₂,offset⟩ := high hr gap w (by omega)
  have eq : T.obs i j = T.obs p q := by
    funext x
    rw [← atSuffix T rpos w x, e x]
  obtain ⟨eqi,eqj⟩ := readPair T tp pi (by omega) eq
  exact ⟨u,le,by omega,by omega,offset⟩

/-- Extract the two possible orientations in section 3. -/
theorem extract (hr : c+2 ≤ r) (gap : r+c < H) (threshold : t+c ≤ H)
    (pp : 0 < p) (big : H ≤ max p q + c) (e : Suffix T.obs r H n p q) :
    ∃ u, u ≤ c ∧ ((p = H-u ∧ q = r-u-1) ∨
      (p = r-u ∧ q = H-u ∧ (u = 0 → n = 0))) := by
  by_cases b : H ≤ p+c
  · obtain ⟨u,le,pe,qe,_⟩ := largeFirst T hr gap threshold b e
    exact ⟨u,le,Or.inl ⟨pe,qe⟩⟩
  have suffix : Suffix T.obs r H (n+(d*p-1)) q (p-1) := by
    have qp : 0 < q := by omega
    intro x
    rw [Nat.add_assoc, e, T.pos pp qp]
  obtain ⟨u,le,qe,pe,off⟩ := largeFirst T hr gap threshold (by omega) suffix
  refine ⟨u,le,Or.inr ⟨by omega,qe,?_⟩⟩
  intro h0
  have pr : p = r := by omega
  have z := off h0
  rw [pr] at z
  omega

/-- Evidence from a matching term, recording its first left literal, whether
    the match arose before any K opening, and its complete literal support. -/
structure Match (T : Trace d t) (m h r H : Nat) where
  p : Nat
  q : Nat
  b : Nat
  n : Nat
  positive : 0 < p
  seen : Suffix T.obs r H n p q
  numeric : ∀ k v, k < n → T.obs r H k = some v → v ≤ b
  bounded : max p q ≤ b
  origin : b ≤ m ∨ b ≤ max p q + h+1
  support : Nat → Nat → Prop
  head : support p q
  pair : m < b → 0 < q → min p q + h+1 < max p q →
    ∀ i j, support i j → (i = p ∧ j = q) ∨ (i = q ∧ j = p)

variable {T : Trace d t} {m : Nat}

/-- If the first literal is late we have already seen H-2. Otherwise
    the next H-1 run is still ahead and forces a literal of that size. -/
theorem observed (x : Match T m h r H) (hr : 2 ≤ r)
    (thr : t+1 ≤ H) : H ≤ x.b+2 := by
  have ht := T.threshold
  have rp : 0 < r := by omega
  have hp : 0 < H := by omega
  have hp' : 0 < H-1 := by omega
  have rp' : 0 < r-1 := by omega
  let offset := d*r-1 + (d*H-1 + (d*(r-1)-1 + 0))
  by_cases later : x.n ≤ offset
  · have hit : At d r H offset (H-1) (r-1-1) :=
      .pos hp (.pos rp' (.pos hp' .here))
    have e : Suffix T.obs x.p x.q (offset-x.n) (H-1) (r-1-1) := by
      intro k
      rw [← x.seen, ← Nat.add_assoc, Nat.add_sub_of_le later, atSuffix T rp hit]
    obtain ⟨l,o,w,wmax⟩ := T.align x.positive (by omega) e
    have z := noRise w
    have u := x.bounded
    omega
  · have mul := Nat.mul_le_mul_left d (Nat.sub_le H 1)
    have nobs := x.numeric (d*r-1+(d*(H-1)-2)) (H-1-1)
      (by unfold offset at later; omega)
      (by rw [T.pos rp hp, T.prior hp' (by omega)])
    omega

theorem locate (x : Match T m h r H) (hr : h+5 ≤ r)
    (gap : r+(h+3) < H) (thr : t+(h+3) ≤ H) (inp : m+2 < H) :
    ∃ u, u ≤ h+3 ∧ ((x.p = H-u ∧ x.q = r-u-1) ∨
      (x.p = r-u ∧ x.q = H-u ∧ (u = 0 → x.n = 0))) := by
  have bounds := x.origin
  have seen := observed x (by omega) (by omega)
  exact extract T hr gap thr x.positive (by omega) x.seen

/-- A matched path to the lowered first coordinate. Before a K opening,
    support can only shrink. At any first K opening the matching literal
    needs size at least H by the visible H run and alignment. -/
inductive Walk (T : Trace d t) (m h r H : Nat) : (Nat → Nat → Prop) → Prop
  | done (y : Match T m h r H) : Walk T m h r H y.support
  | step {S S' : Nat → Nat → Prop}
      (must : (∀ i j, S i j → max i j < H) → ∀ i j, S' i j → S i j)
      (tail : Walk T m h r H S') : Walk T m h r H S

theorem carry {S : Nat → Nat → Prop} (w : Walk T m h r H S)
    (small : ∀ i j, S i j → max i j < H) :
    ∃ y : Match T m h r H, S y.p y.q := by
  induction w with
  | done y => exact ⟨y,y.head⟩
  | step must _ ih =>
    obtain ⟨y,e⟩ := ih (fun i j u => small i j (must small i j u))
    exact ⟨y,must small _ _ e⟩

/-- Sections 3–4, conditional on the observations, provenance and existence
    of the projected path. Offset zero says the left literal is the root. -/
theorem separate (x : Match T m h a H) (room : h+5+(h+5) ≤ a)
    (gap : a+(h+3) < H) (thr : t+(h+3) ≤ H) (inp : m+2 < H)
    (allowed : 0 < x.q → H ≤ max x.p x.q → a ≤ min x.p x.q)
    (path : Walk T m h (a-(h+5)) H x.support) :
    x.n = 0 ∧ x.p = a ∧ x.q = H := by
  obtain ⟨u,hu,atHead⟩ := locate x (by omega) gap thr inp
  by_cases z : u = 0
  · rcases atHead with e|e
    · have h' := allowed (by omega) (by omega)
      omega
    · exact ⟨e.2.2 z, by omega, by omega⟩
  have ht := observed x (by omega) (by omega)
  have upper : max x.p x.q < H := by omega
  have lower : a ≤ min x.p x.q + (h+4) := by omega
  have pair := x.pair (by omega) (by omega) (by omega)
  obtain ⟨y,hy⟩ := carry path (by
    intro i j h'
    rcases pair _ _ h' with g|g <;> omega)
  obtain ⟨v,hv,ev⟩ := locate y (by omega) (by omega) thr inp
  have mlow : min y.p y.q ≤ a-(h+5) := by omega
  rcases pair _ _ hy with g|g <;> omega

#print axioms noRise
#print axioms high
#print axioms atSuffix
#print axioms firstEq
#print axioms readPair
#print axioms largeFirst
#print axioms extract
#print axioms observed
#print axioms locate
#print axioms carry
#print axioms separate

end SoleUniform
