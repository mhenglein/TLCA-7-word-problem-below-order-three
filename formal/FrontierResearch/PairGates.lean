import FrontierResearch.GateBits

/-! The compiler needs these few word operations. The later instantiation
proves them for every parameter body of the new letter. -/
namespace FrontierResearch.PairGates
open Head WeakOpen
open TowerProducts (T t tower tt mul cancel past)
open GateBits (Gives drop dropT top one bit lower)

def g (G : W) (i : Nat) : W := tower i G
def F (G : W) (i : Nat) : W := .ap G (g G i)

structure Laws (G : W) : Prop where
  gT_zero : Path (.ap G (t 0)) (t 8)
  gT_high : ∀ {n : Nat}, 1 ≤ n → Path (.ap G (t n)) (t (n + 7))
  f_zero : Path (F G 0) (t 26)
  f_six : Path (F G 6) (g G 8)
  f_twelve : Path (F G 12) (g G 15)
  f_mul_six : ∀ {m : Nat}, 1 ≤ m → Path (F G (6 * m)) (g G (7 * m + 1))
  f_mul_six_two : ∀ (m : Nat), Path (F G (6 * m + 2)) (t (7 * m + 24))
  f_pair : ∀ {n : Nat}, 1 ≤ n →
    Path (.ap (F G (n + 6)) (F G n))
      (if n % 6 = 0 then g G 8 else t 7)

theorem tg {G : W} {i j : Nat} (bound : i ≤ j) :
    Path (.ap (t i) (g G j)) (g G (j-i+1)) := cancel T G bound

theorem gtPast {G : W} {i j : Nat} (h : j < i) :
    Path (.ap (g G i) (t j)) (g G (i-j)) := by
  rw [show i-j = i-j-1+1 by omega]
  exact past G T h

theorem gg {G : W} {i j : Nat} (h : i ≤ j) :
    Path (.ap (g G i) (g G j)) (F G (j-i)) := cancel G G h

variable {G z : W} {src u v : Shape} {i n : Nat}

theorem dropG (p : Gives z u (g G i)) (q : Gives z v (t 1)) (k : Nat) (h : k < i) :
    Gives z (drop u v k) (g G (i-k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [show i-(k+1) = i-k-1 by omega]
    exact (ih (by omega)).use q (gtPast (by omega))

def constT (src : Shape) (i : Nat) := drop (top src) (one src) (26-i)
def constG (src : Shape) (i : Nat) :=
  drop (.fork (.fork src (constT src 12)) src) (one src) (15-i)

theorem top_ok (h : Laws G) (p : Gives z src (g G n)) : Gives z (top src) (t 26) := by
  have c := p.use p (gg (Nat.le_refl n))
  rw [Nat.sub_self] at c
  exact c.next h.f_zero

theorem one_ok (h : Laws G) (p : Gives z src (g G n)) : Gives z (one src) (t 1) :=
  (top_ok h p).use (top_ok h p) (tt 26 26)

theorem constT_ok (h : Laws G) (p : Gives z src (g G n))
    (lo : 1 ≤ i) (hi : i ≤ 26) : Gives z (constT src i) (t i) := by
  have a := dropT (top_ok h p) (one_ok h p) (26-i) (by omega)
  rwa [show 26-(26-i) = i by omega] at a

theorem constG_ok (h : Laws G) (p : Gives z src (g G n)) (hn : 13 ≤ n)
    (lo : 1 ≤ i) (hi : i ≤ 15) : Gives z (constG src i) (g G i) := by
  have c := constT_ok h p (i:=12) (by decide) (by decide)
  have b := p.use c (gtPast (by omega))
  have e := b.use p (gg (by omega))
  rw [show n - (n - 12) = 12 by omega] at e
  have a := dropG (e.next h.f_twelve) (one_ok h p) (15-i) (by omega)
  rwa [show 15-(15-i) = i by omega] at a

def neg (src u : Shape) := Shape.fork u (constT src 2)

theorem neg_ok (h : Laws G) (p : Gives z src (g G n)) (q : Gives z u (bit b)) :
    Gives z (neg src u) (bit (!b)) := by
  have a := constT_ok h p (i:=2) (by decide) (by decide)
  cases b <;> exact q.use a (tt _ _)

theorem down (q : Gives z u (bit b)) (p : Gives z v (g G i)) (bound : b.toNat < i) :
    Gives z (.fork u v) (g G (i - b.toNat)) := by
  unfold bit at q
  have a := q.use p (tg (by omega))
  rwa [show i-(1+b.toNat)+1=i-b.toNat by omega] at a

theorem lower_ok (q : Gives z u (bit b)) (p : Gives z v (g G i)) (k : Nat)
    (bound : (if b then k else 0) < i) :
    Gives z (lower u v k) (g G (i - (if b then k else 0))) := by
  induction k with
  | zero => simpa only [lower, ite_self, Nat.sub_zero] using p
  | succ k ih =>
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
    · exact down q (ih bound) bound
    · rw [show i-(k+1) = i-k-1 by omega]
      exact down q (ih (by omega)) (by simp; omega)

end FrontierResearch.PairGates
