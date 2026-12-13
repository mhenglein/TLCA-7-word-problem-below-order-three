import FrontierResearch.TowerProducts

/-! A gate is just a Shape. At a fork we apply the left result to the right
result. Every closed word used as a constant must be made from the input. -/
namespace FrontierResearch.GateBits
open Head WeakOpen TowerProducts

def Gives (z : W) (u : Shape) (a : W) := Path (u.fill W.ap z) a

theorem Gives.next (p : Gives z u a) (q : Path a b) : Gives z u b :=
  Path.trans p q

theorem Gives.ap (p : Gives z u a) (q : Gives z v b) :
    Gives z (.fork u v) (.ap a b) :=
  (Path.left p _).trans (Path.right q _)

theorem Gives.use (p : Gives z u a) (q : Gives z v b) (h : Path (.ap a b) c) :
    Gives z (.fork u v) c := (p.ap q).next h

variable {z : W} {src u v : Shape} {n i j : Nat}

/-- Attach the same argument k times. -/
def drop (u v : Shape) : Nat → Shape
  | 0 => u
  | k+1 => .fork (drop u v k) v

theorem dropT (p : Gives z u (t i)) (q : Gives z v (t 1)) (k) (h : k < i) :
    Gives z (drop u v k) (t (i-k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [show i-(k+1) = mul (i-k) 1 by unfold mul; split <;> omega]
    exact (ih (by omega)).use q (tt _ _)

theorem dropG (p : Gives z u (g i)) (q : Gives z v (t 1)) (k) (h : k < i) :
    Gives z (drop u v k) (g (i-k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [show i-(k+1) = i-k-1 by omega]
    exact (ih (by omega)).use q (gtPast (by omega))

def top (src : Shape) := Shape.fork src src
def one (src) := Shape.fork (top src) (top src)
def constT (src i) := drop (top src) (one src) (25-i)
def constG (src i) := drop (.fork (.fork src (constT src 7)) src) (one src) (12-i)

theorem top_ok (p : Gives z src (g n)) : Gives z (top src) (t 25) := by
  apply (p.use p (gg (Nat.le_refl n))).next
  rw [Nat.sub_self]
  exact small (by decide)

theorem one_ok (p : Gives z src (g n)) : Gives z (one src) (t 1) :=
  (top_ok p).use (top_ok p) (tt 25 25)

theorem constT_ok (p : Gives z src (g n)) (lo : 1 ≤ i) (hi : i ≤ 25) :
    Gives z (constT src i) (t i) := by
  have a := dropT (top_ok p) (one_ok p) (25-i) (by omega)
  rwa [show 25-(25-i) = i by omega] at a

theorem constG_ok (p : Gives z src (g n)) (h : 8 ≤ n) (lo : 1 ≤ i) (hi : i ≤ 12) :
    Gives z (constG src i) (g i) := by
  have b := p.ap (constT_ok (i := 7) p (by decide) (by decide))
  have a := dropG (b.use p (twelve h)) (one_ok p) (12-i) (by omega)
  rwa [show 12-(12-i) = i by omega] at a

def bit (b : Bool) := t (1+b.toNat)
def neg (src u : Shape) := Shape.fork u (constT src 2)
def both (src u v) := Shape.fork (neg src u) v

theorem neg_ok (p : Gives z src (g n)) (q : Gives z u (bit b)) :
    Gives z (neg src u) (bit (!b)) := by
  have a := constT_ok (i := 2) p (by decide) (by decide)
  cases b <;> exact q.use a (tt _ _)

theorem both_ok (p : Gives z src (g n)) (q : Gives z u (bit b)) (r : Gives z v (bit c)) :
    Gives z (both src u v) (bit (b && c)) := by
  have a := neg_ok p q
  cases b <;> cases c <;> exact a.use r (tt _ _)

/-- A false bit is the identity even at height one. -/
theorem down (q : Gives z u (bit b)) (p : Gives z v (g i)) (h : b.toNat < i) :
    Gives z (.fork u v) (g (i-b.toNat)) := by
  unfold bit at q
  have a := q.use p (tg (by omega : 1+b.toNat ≤ i))
  rwa [show i-(1+b.toNat)+1 = i-b.toNat by omega] at a

def lower (b u : Shape) : Nat → Shape
  | 0 => u
  | k+1 => .fork b (lower b u k)

theorem lower_ok (q : Gives z u (bit b)) (p : Gives z v (g i)) (k)
    (h : (if b then k else 0) < i) :
    Gives z (lower u v k) (g (i-(if b then k else 0))) := by
  induction k with
  | zero => simpa only [lower, ite_self, Nat.sub_zero] using p
  | succ k ih =>
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
    · exact down q (ih h) h
    · rw [show i-(k+1) = i-k-1 by omega]
      exact down q (ih (by omega)) (by simp; omega)

end FrontierResearch.GateBits
