import FrontierResearch.TowerProducts

/-! Parametric gates for a second binary head.

The stack algebra is generic in the word `G`.  The concrete head is used only
through `Laws`; this keeps the compiler honest about which reductions it needs.
-/
namespace FrontierResearch.PairGates

open Head WeakOpen TowerProducts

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
    Path (.ap (t i) (g G j)) (g G (j - i + 1)) := by
  exact cancel T G bound

theorem gtPast {G : W} {i j : Nat} (h : j < i) :
    Path (.ap (g G i) (t j)) (g G (i - j)) := by
  rw [show i - j = i - j - 1 + 1 by omega]
  have q := tg (G := G) (i := 0) (j := i-j-1) (by omega)
  have q' : Path (.ap T (tower (i-j-1) G)) (g G (i-j-1+1)) := by
    simpa [t, g, tower] using q
  exact (past G T h).trans q'

theorem gg {G : W} {i j : Nat} (h : i ≤ j) :
    Path (.ap (g G i) (g G j)) (F G (j - i)) :=
  cancel G G h

theorem gT_zero {G : W} (h : Laws G) :
    Path (.ap G (t 0)) (t 8) := h.gT_zero

theorem gT_high {G : W} (h : Laws G) {n : Nat} (hn : 1 ≤ n) :
    Path (.ap G (t n)) (t (n + 7)) := h.gT_high hn

theorem gtHigh {G : W} (h : Laws G) {i j : Nat} (bound : i + 8 ≤ j) :
    Path (.ap (g G i) (t j)) (t (j - i + 7)) := by
  have c := cancel G T (show i ≤ j by omega)
  have c' : Path (.ap (g G i) (t j)) (G.ap (t (j-i))) := by
    simpa [g, t] using c
  exact c'.trans (gT_high h (by omega))

theorem gT {G : W} (h : Laws G) (n : Nat) :
    Path (.ap G (t n)) (if n = 0 then t 8 else t (n + 7)) := by
  cases n with
  | zero => simpa using h.gT_zero
  | succ n => simpa using h.gT_high (by omega)

theorem gt {G : W} (h : Laws G) {i j : Nat} (bound : i ≤ j) :
    Path (.ap (g G i) (t j))
      (if j = i then t 8 else t (j - i + 7)) := by
  have c := cancel G T bound
  by_cases e : j = i
  · subst j
    rw [Nat.sub_self] at c
    have c' : Path (.ap (g G i) (t i)) (t 8) :=
      c.trans h.gT_zero
    simpa [g, t] using c'
  · have hn : 1 ≤ j - i := by omega
    have c' : Path (.ap (g G i) (t j)) (G.ap (t (j-i))) := by
      simpa [g, t] using c
    simpa [e] using c'.trans (h.gT_high hn)

theorem body_t1 (b : Lambda.Body) :
    Path (Head.body (t 1) (t 1) b) (t 1) := by
  induction b with
  | x => exact .refl _
  | y => exact .refl _
  | fork l r il ir =>
    exact (il.left _).trans ((ir.right _).trans (tt 1 1))

def Gives (G z : W) (u : Shape) (a : W) := Path (u.fill W.ap z) a

theorem Gives.next (p : Gives G z u a) (q : Path a b) : Gives G z u b :=
  p.trans q

theorem Gives.ap (p : Gives G z u a) (q : Gives G z v b) :
    Gives G z (.fork u v) (.ap a b) :=
  (p.left _).trans (q.right _)

theorem Gives.use (p : Gives G z u a) (q : Gives G z v b)
    (h : Path (.ap a b) c) : Gives G z (.fork u v) c :=
  (p.ap q).next h

def drop (u v : Shape) : Nat → Shape
  | 0 => u
  | k + 1 => .fork (drop u v k) v

theorem dropT {G z : W} (p : Gives G z u (t i)) (q : Gives G z v (t 1))
    (k : Nat) (h : k < i) : Gives G z (drop u v k) (t (i - k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [show i - (k + 1) = mul (i-k) 1 by unfold mul; split <;> omega]
    exact (ih (by omega)).use q (tt _ _)

theorem dropG {G z : W} (p : Gives G z u (g G i)) (q : Gives G z v (t 1))
    (k : Nat) (h : k < i) : Gives G z (drop u v k) (g G (i - k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [show i - (k + 1) = i - k - 1 by omega]
    exact (ih (by omega)).use q (gtPast (by omega))

def top (src : Shape) := Shape.fork src src
def one (src : Shape) := Shape.fork (top src) (top src)
def constT (src : Shape) (i : Nat) := drop (top src) (one src) (26 - i)
def constG (src : Shape) (i : Nat) :=
  drop (.fork (.fork src (constT src 12)) src) (one src) (15 - i)

theorem top_ok {G z : W} (h : Laws G) (p : Gives G z src (g G n)) :
    Gives G z (top src) (t 26) := by
  have c := p.use p (gg (G := G) (by omega : n ≤ n))
  rw [Nat.sub_self] at c
  exact c.next h.f_zero

theorem one_ok {G z : W} (h : Laws G) (p : Gives G z src (g G n)) :
    Gives G z (one src) (t 1) :=
  (top_ok (G := G) h p).use (top_ok (G := G) h p) (tt 26 26)

theorem constT_ok {G z : W} (h : Laws G) (p : Gives G z src (g G n))
    (lo : 1 ≤ i) (hi : i ≤ 26) :
    Gives G z (constT src i) (t i) := by
  have a := dropT (top_ok (G := G) h p) (one_ok (G := G) h p) (26-i) (by omega)
  rwa [show 26-(26-i) = i by omega] at a

theorem constG_ok {G z : W} (h : Laws G) (p : Gives G z src (g G n))
    (hn : 13 ≤ n) (lo : 1 ≤ i) (hi : i ≤ 15) :
    Gives G z (constG src i) (g G i) := by
  have c := constT_ok (G := G) h p (i := 12) (by decide) (by decide)
  have b := p.ap c
  have e := b.use p (by
    exact (gtPast (G := G) (by omega)).left _ |>.trans
      (gg (G := G) (by omega : n - 12 ≤ n)) )
  rw [show n - (n - 12) = 12 by omega] at e
  have f := e.next h.f_twelve
  have a := dropG f (one_ok (G := G) h p) (15-i) (by omega)
  rwa [show 15-(15-i) = i by omega] at a

def bit (b : Bool) := t (1 + b.toNat)
def neg (src u : Shape) := Shape.fork u (constT src 2)

theorem neg_ok {G z : W} (h : Laws G) (p : Gives G z src (g G n))
    (q : Gives G z u (bit b)) :
    Gives G z (neg src u) (bit (!b)) := by
  have a := constT_ok (G := G) h p (i := 2) (by decide) (by decide)
  cases b <;> exact q.use a (tt _ _)

def lower (b u : Shape) : Nat → Shape
  | 0 => u
  | k + 1 => .fork b (lower b u k)

theorem down {G z : W} (h : Laws G) (q : Gives G z u (bit b))
    (p : Gives G z v (g G i)) (bound : b.toNat < i) :
    Gives G z (.fork u v) (g G (i - b.toNat)) := by
  unfold bit at q
  have a := q.use p (tg (G := G) (by omega))
  rwa [show i - (1+b.toNat) + 1 = i - b.toNat by omega] at a

theorem lower_ok {G z : W} (h : Laws G) (q : Gives G z u (bit b))
    (p : Gives G z v (g G i)) (k : Nat)
    (bound : (if b then k else 0) < i) :
    Gives G z (lower u v k) (g G (i - (if b then k else 0))) := by
  induction k with
  | zero => simpa only [lower, ite_self, Nat.sub_zero] using p
  | succ k ih =>
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
    · have hi : (Bool.false).toNat < i := by simp_all
      exact down h q (ih bound) hi
    · rw [show i - (k+1) = i-k-1 by omega]
      have hi : 1 < i-k := by omega
      exact down h q (ih (by omega)) hi

end FrontierResearch.PairGates
