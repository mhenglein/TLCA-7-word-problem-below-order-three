/-!
The repeated right branch in 2026-12-14-sole-uniform-depth.md.
Assume the product on classes of values and the indicated initial shapes.
No assumption about projections of a product with nonrigid operator.
-/
namespace SoleUniformDepth

structure Algebra (V : Type) where
  mul : V → V → V
  L : V → V
  R : V → V
  rigid : V → Prop
  append : ∀ {x}, rigid x → ∀ y, rigid (mul x y)
  left : ∀ {x}, rigid x → ∀ y, L (mul x y) = x
  right : ∀ {x}, rigid x → ∀ y, R (mul x y) = y

variable {V : Type} (A : Algebra V)

def Agree : Nat → V → V → Prop
  | 0, _, _ => True
  | n+1, x, y => x = y ∨ (A.rigid x ∧ A.rigid y ∧
      Agree n (A.L x) (A.L y) ∧ Agree n (A.R x) (A.R y))

theorem equal (n : Nat) (x : V) : Agree A n x x := by
  cases n with
  | zero => trivial
  | succ => exact .inl rfl

theorem extend {n : Nat} {x u v : V} (hx : A.rigid x) (h : Agree A n u v) :
    Agree A (n+1) (A.mul x u) (A.mul x v) := by
  refine .inr ⟨A.append hx u,A.append hx v,?_,?_⟩
  · rw [A.left hx, A.left hx]
    exact equal A n x
  · rw [A.right hx, A.right hx]
    exact h

def repeatStep (f : V → V) : Nat → V → V
  | 0, v => v
  | n+1, v => repeatStep f n (f v)

structure Inputs (A : Algebra V) where
  a : Nat → V
  b : Nat → V
  H : V
  c : Nat
  advance : ∀ t, a (t+1) = b t
  change : ∀ t, b (t+1) = A.mul (b t) (A.mul (b t) (a t))
  initial : A.rigid H
  seed : ¬A.rigid (b c)
  next : ∀ t, c < t → A.rigid (b t)
  first : ∀ t, A.rigid (A.mul (b (t+1)) (b t))

variable (I : Inputs A)

def B (k : Nat) := A.mul (I.b (k+1)) (I.b k)
def D (k : Nat) := A.mul (A.mul (I.b k) (I.b k))
  (A.mul (I.b k) (A.mul (I.b k) (A.mul (I.b k) (I.a k))))
def M (k : Nat) := A.mul (B A I k) (D A I k)

theorem head (k : Nat) : A.rigid (M A I k) := A.append (I.first k) _

def W : Nat → Nat → V
  | t, 0 => I.a t
  | t, s+1 => A.mul (M A I t) (W (t+1) s)

def root (n : Nat) := A.mul I.H (W A I 0 n)

theorem shared (s t : Nat) : Agree A s (W A I t s) (W A I t (s+1)) := by
  induction s generalizing t with
  | zero => trivial
  | succ s ih => exact extend A (head A I t) (ih (t+1))

theorem beginning (k : Nat) : Agree A (k+1) (root A I k) (root A I (k+1)) :=
  extend A I.initial (shared A I k 0)

theorem follow (s t m : Nat) :
    repeatStep A.R s (W A I t (s+m)) = W A I (t+s) m := by
  induction s generalizing t with
  | zero => rw [Nat.zero_add]; rfl
  | succ s ih =>
    rw [Nat.succ_add, W, repeatStep, A.right (head A I t), ih, Nat.succ_add]
    rfl

theorem split (k : Nat) :
    repeatStep A.R (k+1) (root A I k) = I.a k ∧
    repeatStep A.R (k+1) (root A I (k+1)) = A.mul (M A I k) (I.a (k+1)) := by
  have l := follow A I k 0 0
  have r := follow A I k 0 1
  rw [Nat.zero_add] at l r
  unfold root
  constructor
  · rw [repeatStep,A.right I.initial]; exact l
  · rw [repeatStep,A.right I.initial]; exact r

theorem walk (s t : Nat) (h : I.c < t) :
    repeatStep A.L s (I.b (t+s)) = I.b t := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc t s 1, I.change (t+s),repeatStep,A.left (I.next (t+s)
      (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))]
    exact ih

theorem pair (t : Nat) (h : I.c ≤ t) :
    A.R (A.R (I.b (t+2))) = I.b t := by
  have r := I.next (t+1) (Nat.lt_succ_of_le h)
  rw [I.change (t+1), A.right r, A.right r, I.advance]

theorem lastLeft (l : Nat) :
    ¬A.rigid (A.R (A.R (repeatStep A.L l (I.a (I.c+2+l+1))))) := by
  rw [I.advance, walk A I l (I.c+2) (Nat.lt_add_of_pos_right (by decide)), pair A I I.c (Nat.le_refl _)]
  exact I.seed

theorem lastRight (k l : Nat) (hk : k = I.c+2+l+1) :
    A.rigid (A.R (A.R (repeatStep A.L l (A.mul (M A I k) (I.a (k+1)))))) := by
  have lt : I.c < I.c+2+l := Nat.lt_of_lt_of_le
    (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_add_right _ _)
  have aux : A.rigid (A.R (I.b k)) := by
    rw [hk, I.change]
    have good := I.next (I.c+2+l) lt
    rw [A.right good]
    exact A.append good _
  have ltK : I.c < k := by rw [hk]; exact Nat.lt_succ_of_lt lt
  have r := I.next k ltK
  have u := I.next (k+1) (Nat.lt_succ_of_lt ltK)
  cases l with
  | zero =>
    rw [repeatStep, A.right (head A I k), I.advance]
    exact aux
  | succ l =>
    rw [repeatStep,A.left (head A I k)]
    unfold M B
    cases l with
    | zero =>
      rw [repeatStep, A.right (I.first k)]
      unfold D
      rw [A.right (A.append r _)]
      exact A.append r _
    | succ l =>
      rw [repeatStep, A.left (I.first k)]
      cases l with
      | zero =>
        rw [repeatStep,A.right u]
        exact aux
      | succ l =>
        rw [repeatStep,A.left u]
        have he : k+1 = I.c+7+l := by
          rw [hk]
          clear hk ltK r u aux lt
          induction l with
          | zero => rfl
          | succ _ ih => exact congrArg Nat.succ ih
        have h5 : I.c < I.c+5 := Nat.lt_add_of_pos_right (by decide)
        have h7 : I.c < I.c+7 := Nat.lt_add_of_pos_right (by decide)
        rw [he,walk A I l (I.c+7) h7,pair A I (I.c+5) (Nat.le_of_lt h5)]
        exact I.next _ h5


def probe (k l : Nat) (v : V) :=
  A.R (A.R (repeatStep A.L l (repeatStep A.R (k+1) v)))

theorem distinguish (k l : Nat) (hk : k = I.c+2+l+1) :
    Agree A (k+1) (root A I k) (root A I (k+1)) ∧
    ¬A.rigid (probe A k l (root A I k)) ∧
    A.rigid (probe A k l (root A I (k+1))) := by
  refine ⟨beginning A I k, ?_, ?_⟩
  · unfold probe
    rw [(split A I k).1,hk]
    exact lastLeft A I l
  · unfold probe
    rw [(split A I k).2]
    exact lastRight A I k l hk

theorem different (k l : Nat) (hk : k = I.c+2+l+1) :
    root A I k ≠ root A I (k+1) := by
  intro e
  obtain ⟨_,left,right⟩ := distinguish A I k l hk
  rw [e] at left
  exact left right

#print axioms beginning
#print axioms split
#print axioms lastLeft
#print axioms lastRight
#print axioms distinguish
#print axioms different

end SoleUniformDepth
