/-!
No return in the prefix specialization of the two-argument layer proof.
Slots in this file are stored in *written* order (penultimate, last).
An application J and a layer B can have the same class. The hypotheses
of Model say how a single exposed pair compares. No computable class
map or minimum representative is needed.
-/

namespace SoleUniformLayer

private theorem leftMax (a b : Nat) : a ≤ max a b := by
  by_cases c : a ≤ b
  · rw [Nat.max_def,if_pos c]
    exact c
  rw [Nat.max_def,if_neg c]
  exact Nat.le_refl _

private theorem rightMax (a b : Nat) : b ≤ max a b := by
  by_cases c : a ≤ b
  · rw [Nat.max_def,if_pos c]
    exact Nat.le_refl _
  rw [Nat.max_def,if_neg c]
  exact Nat.le_of_not_ge c

private theorem bothMax {a b k : Nat} (w : a ≤ k ∧ b ≤ k) : max a b ≤ k := by
  by_cases c : a ≤ b
  · rw [Nat.max_def,if_pos c]
    exact w.2
  rw [Nat.max_def,if_neg c]
  exact w.1

inductive T where
  | atom (i tag : Nat)  -- level and identity
  | other (t : T)
  | p (k : Nat) (t : T)  -- k+1 ordinary prefixes
  | j (t v : T)
  | b (e f : T)

open T

/-- Tree height, counting the endpoints. -/
def nodes : T → Nat
  | atom _ _ => 1
  | other t | p _ t => nodes t + 1
  | j a c | b a c => max (nodes a) (nodes c) + 1

def level : T → Nat
  | atom i _ => i
  | other t => level t
  | p k t => max (k+1) (level t)
  | j a c | b a c => max (level a) (level c)

structure Model (α : Type) (h : Nat) where
  val : T → α
  layers : ∀ {e f e' f'}, val e = val e' → val f = val f' →
    val (b e f) = val (b e' f')
  strip : ∀ {k u t}, val (p k u) = val t →
    ∃ x, t = p k x ∧ val u = val x
  app : ∀ {l v t}, val (j l v) = val t →
    (∃ x y, t = j x y ∧ val l = val x ∧ val v = val y) ∨
    (∃ e f, t = b e f)
  layer : ∀ {e f t}, val (b e f) = val t →
    (∃ a d, t = b a d ∧ val e = val a ∧ val f = val d) ∨
    (∃ l v, t = j l v)
  /-- When the layer meets J it opens with both arguments intact.
      The remaining part has ordinary levels at most h above its inputs. -/
  cross : ∀ {l v e f}, val (j l v) = val (b e f) →
    ∃ t, val l = val (j t e) ∧ val v = val f ∧
         level t ≤ max (level e) (level f) + h

variable {α : Type} {h m : Nat} {r l v e f u t : T} (A : Model α h)

/-- An actual crossing cannot silently lose the earlier slot. -/
theorem jPair {x y : T} (eq : A.val (j l v) = A.val (j x y)) :
    A.val l = A.val x ∧ A.val v = A.val y := by
  rcases A.app eq with ⟨_, _, w, hx, hy⟩ | ⟨_, _, w⟩
  · cases w
    exact ⟨hx,hy⟩
  cases w

/-- Each chosen argument has a smaller representative within the
    same level bound. We use height for size. -/
def Below (a t : T) : Prop :=
  ∃ x, A.val a = A.val x ∧ nodes x < nodes t ∧ level x ≤ level t

theorem projB (eq : A.val (b e f) = A.val t) :
    Below A e t ∧ Below A f t := by
  rcases A.layer eq with ⟨x,y,rfl,hx,hy⟩ | ⟨x,y,rfl⟩
  · exact ⟨⟨x,hx,Nat.lt_succ_of_le (leftMax _ _),leftMax _ _⟩,
      ⟨y,hy,Nat.lt_succ_of_le (rightMax _ _),rightMax _ _⟩⟩
  obtain ⟨z,hx,hy,_⟩ := A.cross eq.symm
  obtain ⟨_,_,rfl,_,hz⟩ | ⟨_,_,rfl⟩ := A.app hx.symm
  · exact ⟨⟨_,hz,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ_of_le (rightMax _ _))
      (leftMax _ _)),Nat.le_trans (rightMax _ _) (leftMax _ _)⟩,
      ⟨_,hy.symm,Nat.lt_succ_of_le (rightMax _ _),rightMax _ _⟩⟩
  obtain ⟨_,_,hz,_⟩ := A.cross hx.symm
  exact ⟨⟨_,hz,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ_of_le (rightMax _ _))
      (leftMax _ _)),Nat.le_trans (rightMax _ _) (leftMax _ _)⟩,
    ⟨_,hy.symm,Nat.lt_succ_of_le (rightMax _ _),rightMax _ _⟩⟩

theorem projF (eq : A.val (j l v) = A.val t) : Below A v t := by
  rcases A.app eq with ⟨_,_,rfl,_,hy⟩ | ⟨_,_,rfl⟩
  · exact ⟨_,hy,Nat.lt_succ_of_le (rightMax _ _),rightMax _ _⟩
  obtain ⟨_,_,hy,_⟩ := A.cross eq
  exact ⟨_,hy,Nat.lt_succ_of_le (rightMax _ _),rightMax _ _⟩

def High (r : T) (m : Nat) (t : T) : Prop :=
  ∀ {s}, A.val t = A.val s → m+h < level s ∧
    ∃ y, A.val r = A.val y ∧ nodes y < nodes s

def Good (r : T) (m : Nat) (t : T) : Prop := level t ≤ m ∨ High A r m t

def Slot (r : T) (m : Nat) (t : T) : Prop :=
  ∀ {x y}, A.val t = A.val (j x y) → ∃ z, A.val y = A.val z ∧ Good A r m z

theorem via (a : High A r m u) (go : ∀ {s}, A.val t = A.val s → Below A u s) :
    High A r m t := by
  intro s eq
  obtain ⟨x,hx,lt,le⟩ := go eq
  obtain ⟨big,y,hy,sm⟩ := a hx
  exact ⟨Nat.lt_of_lt_of_le big le, y, hy, Nat.lt_trans sm lt⟩

theorem joinLeft (big : High A r m l) (sl : Slot A r m l)
    (right : level v ≤ m) : High A r m (j l v) := by
  intro s eq
  rcases A.app eq with ⟨x,y,rfl,hx,_⟩ | ⟨a,d,rfl⟩
  · obtain ⟨g,z,hz,lt⟩ := big hx
    exact ⟨Nat.lt_of_lt_of_le g (leftMax _ _),
      z,hz,Nat.lt_trans lt (Nat.lt_succ_of_le (leftMax _ _))⟩
  obtain ⟨q,hq,hd,_⟩ := A.cross eq
  obtain ⟨z,hz,small|large⟩ := sl hq
  · have changed := eq.trans (A.layers hz hd.symm)
    obtain ⟨c,hc,_,le⟩ := A.cross changed
    have over := (big hc).1
    have lim : max (level c) (level z) ≤ m+h :=
      bothMax ⟨Nat.le_trans le (Nat.add_le_add_right (bothMax ⟨small,right⟩) h),
        Nat.le_trans small (Nat.le_add_right _ _)⟩
    exact (Nat.not_lt_of_ge lim over).elim
  obtain ⟨g,w,hw,lt⟩ := large hz.symm
  exact ⟨Nat.lt_of_lt_of_le g (leftMax _ _),
    w,hw,Nat.lt_trans lt (Nat.lt_succ_of_le (leftMax _ _))⟩


def atCount (r : T) : Nat → T
  | 0 => r
  | k+1 => p k r

/-- true puts the first input in the last written position. -/
def arrange (rev : Bool) (a d : T) : T :=
  if rev then b d a else b a d

def sequence (rev : Bool) (r v : T) (i : Nat) : Nat → T
  | 0 => v
  | k+1 => arrange rev (atCount r i) (sequence rev r v (i+1) k)

theorem pairBelow {rev : Bool} (a d : T) (w : A.val (arrange rev a d) = A.val t) :
    Below A a t ∧ Below A d t := by
  cases rev
  · exact projB A w
  · have h' : A.val (b d a) = A.val t := w
    exact And.symm (projB A h')

theorem countBound {i : Nat} (eq : A.val (atCount r i) = A.val t) : i ≤ level t := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hp : A.val (p k r) = A.val t := eq
    obtain ⟨_,rfl,_⟩ := A.strip hp
    exact leftMax _ _

theorem lastLevel {i k : Nat} {rev : Bool}
    (eq : A.val (sequence rev r v i (k+1)) = A.val t) :
    i+k ≤ level t := by
  induction k generalizing i t with
  | zero =>
    obtain ⟨x,w,_,le⟩ := (pairBelow A (rev := rev) (atCount r i) v eq).1
    exact Nat.le_trans (countBound A w) le
  | succ k ih =>
    obtain ⟨x,w,_,le⟩ := (pairBelow A (rev := rev) (atCount r i)
      (sequence rev r v (i+1) (k+1)) eq).2
    have bound := Nat.le_trans (ih w) le
    rw [Nat.add_right_comm] at bound
    exact bound

theorem largeSequence {k : Nat} {rev : Bool} (bound : m+h < k) :
    High A r m (sequence rev r v 0 (k+1)) := by
  intro s eq
  have high := lastLevel A eq
  rw [Nat.zero_add] at high
  obtain ⟨x,w,lt,_⟩ := (pairBelow A (rev := rev) (atCount r 0)
    (sequence rev r v 1 k) eq).1
  exact ⟨Nat.lt_of_lt_of_le bound high,x,w,lt⟩

theorem slotJ (g : Good A r m v) : Slot A r m (j l v) := by
  intro x y w
  exact ⟨v,(jPair A w).2.symm,g⟩

theorem slotB (g : Good A r m f) : Slot A r m (b e f) := by
  intro x y w
  obtain ⟨_,_,hy,_⟩ := A.cross w.symm
  exact ⟨f,hy,g⟩

/-- A specialized expression with at least one high symbol.
    In left cases the right child is pure. When both sides
    contain a symbol, use a right case. -/
inductive Mark (r : T) (m h : Nat) : T → Prop where
  | high {k : Nat} : m+h < k+1 → Mark r m h (p k r)
  | image {k : Nat} {rev : Bool} {v : T} :
      m+h < k → Mark r m h (j r (sequence rev r v 0 (k+1)))
  | pre {k : Nat} {u : T} : Mark r m h u → Mark r m h (p k u)
  | jl {l v : T} : Mark r m h l → level v ≤ m → Mark r m h (j l v)
  | jr {l v : T} : Mark r m h v → Mark r m h (j l v)
  | bl {e f : T} : Mark r m h e → level f ≤ m → Mark r m h (b e f)
  | br {e f : T} : Mark r m h f → Mark r m h (b e f)

theorem slotP {i : Nat} : Slot A r m (p i u) := by
  intro x y w
  obtain ⟨_,c,_⟩ := A.strip w
  cases c

theorem separate (mark : Mark r m h t) : High A r m t ∧ Slot A r m t := by
  induction mark with
  | high big =>
    refine ⟨?_,slotP A⟩
    intro s eq
    obtain ⟨x,rfl,hx⟩ := A.strip eq
    exact ⟨Nat.lt_of_lt_of_le big (leftMax _ _),x,hx,Nat.lt_succ_self _⟩
  | @image k rev v big =>
    have g : High A r m (sequence rev r v 0 (k+1)) := largeSequence A (r := r) (v := v) (rev := rev) big
    exact ⟨via A g (projF A),slotJ A (.inr g)⟩
  | pre _ ih =>
    refine ⟨via A ih.1 ?_,slotP A⟩
    intro s eq
    obtain ⟨x,rfl,hx⟩ := A.strip eq
    exact ⟨x,hx,Nat.lt_succ_self _,rightMax _ _⟩
  | jl _ le ih => exact ⟨joinLeft A ih.1 ih.2 le,slotJ A (.inl le)⟩
  | jr _ ih => exact ⟨via A ih.1 (projF A),slotJ A (.inr ih.1)⟩
  | bl _ le ih => exact ⟨via A ih.1 (fun eq => (projB A eq).1),slotB A (.inl le)⟩
  | br _ ih => exact ⟨via A ih.1 (fun eq => (projB A eq).2),slotB A (.inr ih.1)⟩

theorem noReturn (mark : Mark r m h t) : A.val t ≠ A.val r := by
  intro eq
  have high : High A r m t := (separate A mark).1
  suffices impossible : ∀ n, ∀ s, nodes s = n → A.val r = A.val s → False from
    impossible (nodes r) r rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hs hval
    obtain ⟨_,y,w,lt⟩ := high (eq.trans hval)
    exact ih (nodes y) (Nat.lt_of_lt_of_eq lt hs) y rfl w

#print axioms projB
#print axioms joinLeft
#print axioms lastLevel
#print axioms separate
#print axioms noReturn

end SoleUniformLayer
