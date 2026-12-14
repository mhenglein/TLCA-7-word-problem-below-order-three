/-!
Why the last y protects a high observation, final-y-prefix §§1–2.
Finite trees leave the rigid base s opaque. A mark is an actual
positive prefix (tagged by its count). Reaching it never entails
stripping a prefix en route. Layers inserted by an x operator may
have arbitrary new counts, with no numerical decrease assumed here.
-/
namespace SoleUniformFinalY

inductive V where
  | x
  | y
  | app (u v : V)

inductive Tree where
  | opaqueBase
  | mark (i : Nat)
  | fork (l r : Tree)

open Tree

/-- Lower bound on the number of left choices to an eligible x. -/
def lower : V → Nat → Prop
  | .x, b => b = 0
  | .y, _ => True
  | .app u v, b => (u = .x ∨ lower u (b-1)) ∧ lower v b

theorem lowerSmall {b a : Nat} (t : V) (h : lower t b) (l : a ≤ b) :
    lower t a := by
  induction t generalizing a b with
  | x => exact Nat.eq_zero_of_le_zero (Nat.le_trans l (Nat.le_of_eq h))
  | y => exact True.intro
  | app u v iu iv =>
    exact ⟨h.1.imp_right (fun p => iu p (Nat.sub_le_sub_right l 1)), iv h.2 l⟩

/-- Observe a specified mark by a path with this many left choices. -/
inductive See (k : Nat) : Tree → Nat → Prop where
  | hit : See k (.mark k) 0
  | left {l r n} : See k l n → See k (.fork l r) (n+1)
  | right {l r n} : See k r n → See k (.fork l r) n

/-- No mark below b-1 left steps, and no k below b.
    The first condition is needed when an inserted layer
    ends at an arbitrary positive mark. -/
def Safe (k : Nat) (t : Tree) (b : Nat) :=
  ∀ {j n}, See j t n → b ≤ n + (if j = k then 0 else 1)

variable {k a b n i r : Nat} {u v z p q : Tree} {arg rhs : V}

theorem Safe.small (h : Safe k z b) (l : a ≤ b) : Safe k z a :=
  fun s => Nat.le_trans l (h s)

theorem pair (l : Safe k p (b-1)) (r : Safe k q b) :
    Safe k (.fork p q) b := by
  intro j n h
  cases h with
  | left hl =>
    rw [Nat.succ_add]
    exact (Nat.sub_le_iff_le_add).mp (l hl)
  | right hr => exact r hr

inductive Kind where
  | slot (i : Nat) (t : V)
  | spine
  | layers

/-- The input z of a slot or spine is the rigid second assignment.
    The input z of layers is the value at the end of the list. -/
inductive Build (r : Nat) : Kind → Tree → Tree → Prop where
  | x {i z : _} : Build r (.slot i .x) z (.mark i)
  | zero {z : _} : Build r (.slot 0 .x) z .opaqueBase
  | y {i z : _} : Build r (.slot i .y) z z
  | rigid {i arg rhs z u v : _} : arg ≠ .x →
      Build r (.slot i arg) z u → Build r (.slot i rhs) z v →
      Build r (.slot i (.app arg rhs)) z (.fork u v)
  | act {i rhs z v u : _} : Build r (.slot i rhs) z v → Build r .layers v u →
      Build r (.slot i (.app .x rhs)) z (.fork .opaqueBase u)
  | start {z : _} : Build r .spine z z
  | attach {z u v i arg : _} : lower arg r → Build r .spine z u →
      Build r (.slot i arg) z v → Build r .spine z (.fork u v)
  | done {z : _} : Build r .layers z z
  | wrap {z v u : _} : Build r .layers z v → Build r .spine v u →
      Build r .layers z (.fork u v)
  | lastMark {i u : _} : Build r .layers (.mark i) (.fork u (.mark i))

def Guard (r k : Nat) : Kind → Nat → Prop
  | .slot i arg, b => lower arg (b-1) ∧ (i = k → lower arg b)
  | .spine, b => b ≤ r
  | .layers, _ => True

theorem preserve {kind : Kind} (t : Build r kind z u)
    (bnd : b ≤ r+1) (src : Safe k z b) (g : Guard r k kind b) :
    Safe k u b := by
  induction t generalizing b with
  | x =>
    intro j n s
    cases s
    split
    · rename_i eq
      exact Nat.le_of_eq (g.2 eq)
    · exact Nat.sub_le_iff_le_add.mp (Nat.le_of_eq g.1)
  | zero =>
    intro j n s
    cases s
  | y => exact src
  | @rigid i arg rhs z u v ne _ _ ih jh =>
    apply pair
    · have le := Nat.sub_le b 1
      intro j n read
      exact ih (Nat.le_trans le bnd) (src.small le)
        ⟨g.1.1.resolve_left ne, fun eq => (g.2 eq).1.resolve_left ne⟩ read
    · exact jh bnd src ⟨g.1.2, fun eq => (g.2 eq).2⟩
  | act _ _ ih jh =>
    apply pair
    · intro j n s
      cases s
    · exact jh bnd (ih bnd src ⟨g.1.2, fun eq => (g.2 eq).2⟩) True.intro
  | start => exact src
  | attach low _ _ ih jh =>
    apply pair
    · have le := Nat.sub_le b 1
      intro j n read
      exact ih (Nat.le_trans le bnd) (src.small le) (Nat.le_trans le g) read
    · exact jh bnd src ⟨lowerSmall _ low (Nat.le_trans (Nat.sub_le b 1) g), fun _ => lowerSmall _ low g⟩
  | done => exact src
  | @wrap z v u _ _ ih jh =>
    have right : Safe k v b := ih bnd src True.intro
    have le := Nat.sub_le b 1
    intro j n read
    exact pair (jh (Nat.le_trans le bnd) (right.small le)
      (Nat.sub_le_iff_le_add.mpr bnd)) right read
  | lastMark =>
    intro j n h
    cases h with
    | right e => exact src e
    | @left _ _ n _ =>
      have upper := src See.hit
      have le : b ≤ 1 := by
        split at upper
        · exact Nat.le_trans upper (Nat.zero_le _)
        · exact upper
      exact Nat.le_trans (Nat.le_trans le (Nat.succ_le_succ (Nat.zero_le n)))
        (Nat.le_add_right _ _)

theorem layerShield (t : Build r .layers z u) (src : Safe k z (r+1))
    (read : See k u n) (le : n ≤ r) : False :=
  by
    have h := preserve t (Nat.le_refl _) src True.intro read
    rw [if_pos rfl, Nat.add_zero] at h
    exact Nat.not_succ_le_self r (Nat.le_trans h le)

theorem onlyInput (low : lower arg r) (t : Build r (.slot i arg) z u) (src : Safe k z (r+1))
    (read : See k u n) (le : n ≤ r) : i = k := by
  by_cases eq : i = k
  · exact eq
  · have h := preserve t (Nat.le_refl _) src ⟨low, fun e => False.elim (eq e)⟩ read
    rw [if_pos rfl, Nat.add_zero] at h
    exact False.elim (Nat.not_succ_le_self r (Nat.le_trans h le))

theorem exactCost (low : lower arg r) (t : Build r (.slot i arg) z u)
    (src : Safe k z (r+1)) (read : See k u n) (le : n ≤ r) : n = r :=
  by
    have h := preserve t (Nat.le_succ r) (src.small (Nat.le_succ r))
      ⟨lowerSmall arg low (Nat.sub_le r 1), fun _ => low⟩ read
    rw [if_pos rfl, Nat.add_zero] at h
    exact Nat.le_antisymm le h

#print axioms lowerSmall
#print axioms pair
#print axioms preserve
#print axioms layerShield
#print axioms onlyInput
#print axioms exactCost

end SoleUniformFinalY
