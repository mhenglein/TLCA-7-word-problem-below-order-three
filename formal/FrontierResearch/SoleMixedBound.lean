import FrontierResearch.SoleCancel

/-! A mixed update may attach a copy of the first input, or another
permitted update, to an application. A direct y-headed fork can also
be y x. No bound is imposed on the shapes of the input words. -/
namespace FrontierResearch.SoleMixedBound
open Lambda Head SoleRank SoleClock SoleBound Shape

inductive Safe : Body → Prop
  | unary (A : Shape) : Safe (update A)
  | pair : Safe (.fork .y .x)
  | moreX {a c : Body} : Safe (.fork a c) → Safe (.fork (.fork a c) .x)
  | more {a c z : Body} : Safe (.fork a c) → Safe z → Safe (.fork (.fork a c) z)

def substShape (u v : Shape) : Body → Shape
  | .x => u
  | .y => v
  | .fork a c => .fork (substShape u v a) (substShape u v c)

def size : Body → Nat
  | .x | .y => 0
  | .fork a c => max (size a) (size c) + 1

def levels : Body → Nat
  | .x | .y => 0
  | .fork a _ => levels a + 1

variable {k : Nat} {s t l u v A : Shape} {b a c : Body}

theorem shape (p : Safe b) : FromY b (levels b) := by
  induction p with
  | unary A =>
    induction A with
    | x => exact .here
    | fork _ _ l _ => exact .more l
  | pair => exact .more .here
  | moreX _ l => exact .more l
  | more _ _ l _ => exact .more l

theorem word_substShape (b u v a) :
    word b (substShape u v a) = body (word b u) (word b v) a := by
  induction a with
  | x | y => rfl
  | fork _ _ l r => exact congr (congrArg W.ap l) r

theorem height_substShape (u v a) :
    ht (substShape u v a) ≤ max (ht u) (ht v) + size a := by
  induction a with
  | x | y => simp [substShape,size]; omega
  | fork _ _ l r => rw [substShape,ht,size]; omega

theorem slope (p : Good k v) (z : ht u < k) (h : size b ≤ k)
    (g : r v < r (substShape u v b)) :
    ht (substShape u v b) ≤ k * (r (substShape u v b) + 1) := by
  have w := height_bound p
  have j := Nat.mul_le_mul_left k (Nat.succ_le_succ g)
  change k * (r v + 1 + 1) ≤ k * (r (substShape u v b) + 1) at j
  rw [Nat.mul_succ k (r v+1)] at j
  have l := Nat.le_add_left 1 (r v)
  have m := Nat.mul_le_mul_left k l
  rw [Nat.mul_one] at m
  have f := height_substShape u v b
  omega

theorem rises (e : Safe (.fork a c)) (u v : Shape) :
    r v < r (substShape u v (.fork a c)) := by
  have h : FromY (.fork a c) (levels a + 1) := shape e
  have g := SoleCancel.grow h (word (.fork a c) u) (word (.fork a c) v)
  rw [← word_substShape,rank_word,rank_word] at g
  exact g

theorem unary_word (u v A) : substShape u v (update A) = applyTo A v := by
  induction A with
  | x => rfl
  | fork _ _ l r => exact congr (congrArg Shape.fork l) r

theorem unary_size (A) : size (update A) = ht A := by
  induction A with
  | x => rfl
  | fork _ _ l r => exact congrArg (· + 1) (congr (congrArg max l) r)

theorem guard (e : Safe b) (p : Good k v) (z : ht u < k) (h : size b ≤ k) :
    Good k (substShape u v b) := by
  induction e with
  | unary A => rw [unary_word]; rw [unary_size] at h; exact factor p h
  | pair =>
    cases v with
    | x => exact .small (by simp [substShape,ht]; omega)
    | fork i j =>
      exact .node p (.small (Nat.le_of_lt z)) (pos _ _)
        (slope p z h (rises .pair u _))
  | @moreX a c f l =>
    have w := slope p z h (rises (.moreX f) u v)
    rw [size] at h
    exact .node (l (by omega)) (.small (Nat.le_of_lt z)) (pos _ _) w
  | @more a c t f q l m =>
    have w := slope p z h (rises (.more f q) u v)
    rw [size] at h
    exact .node (l (by omega)) (m (by omega)) (pos _ _) w

def iterate (b : Body) : Nat → Shape → Shape
  | 0,s => s
  | i+1,s => iterate b i (substShape .x s b)

theorem iterated (b i s) :
    word b (iterate b i s) = (loop b).state i (word b s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => rw [iterate,ih,word_substShape]; rfl

theorem powers (e : Safe b) (p : Good k v) (g : 1 ≤ k) (h : size b ≤ k) (i : Nat) :
    Good k (iterate b i v) := by
  induction i generalizing v with
  | zero => exact p
  | succ _ ih => exact ih (guard e p (show ht .x < k from g) h)

end FrontierResearch.SoleMixedBound
