import FrontierResearch.GateDigit

/-! Growth needs only the low digit, constants and downward shifts.
It precedes every use of addition. -/
namespace FrontierResearch.GateReference
open Head WeakOpen TowerProducts GateBits GateDigit
variable {z : W} {src u v : Shape} {n L a b : Nat}

structure Ref where
  high : Shape
  low : Shape

structure At (z : W) (r : Ref) (L : Nat) : Prop where
  high : Gives z r.high (g L)
  low : Gives z r.low (t (L-6))

def grow (src : Shape) : Ref :=
  ⟨.fork (constG src 6) (rounded src),
   drop (.fork (constG src 4) (rounded src)) (one src) 28⟩

def height (n : Nat) := 7*(n/6)-6

theorem grow_ok (p : Gives z src (g n)) (h : 240 ≤ n) :
    At z (grow src) (height n) := by
  have q := rounded_ok p h
  have c (i) (lo : 1 ≤ i) (hi : i ≤ 12) := constG_ok p (by omega) lo hi
  have high := (c 6 (by decide) (by decide)).use q (gg (by omega))
  have low := (c 4 (by decide) (by decide)).use q (gg (by omega))
  rw [show 6*(n/6)-6 = 6*(n/6-1) by omega] at high
  rw [show 6*(n/6)-4 = 6*(n/6-1)+2 by omega] at low
  have a := high.next (mulSix _ (by omega))
  have b := dropT (low.next (mulSixTwo _)) (one_ok p) 28 (by omega)
  rw [show 7*(n/6-1)+1 = height n by unfold height; omega] at a
  rw [show 7*(n/6-1)+23-28 = height n-6 by unfold height; omega] at b
  exact ⟨a,b⟩

def repeatGrow (src : Shape) : Nat → Ref
  | 0 => grow src
  | k+1 => grow (repeatGrow src k).high

theorem repeat_ok (p : Gives z src (g n)) (h : 240 ≤ n) (k : Nat) :
    ∃ L, n ≤ L ∧ k*n ≤ 12*L ∧ At z (repeatGrow src k) L := by
  induction k with
  | zero =>
    refine ⟨height n, ?_, ?_, grow_ok p h⟩
    · unfold height; omega
    · simp
  | succ k ih =>
    obtain ⟨L, hL, le, q⟩ := ih
    refine ⟨height L, ?_, ?_, grow_ok q.high (by omega)⟩
    · unfold height; omega
    · rw [Nat.succ_mul]; unfold height; omega

def large (src c) := repeatGrow src (12*c)

theorem large_ok (p : Gives z src (g n)) (h : 240 ≤ n) (c : Nat) :
    ∃ L, c*n ≤ L ∧ At z (large src c) L := by
  obtain ⟨L, _, le, q⟩ := repeat_ok p h (12*c)
  rw [Nat.mul_assoc] at le
  exact ⟨L, by omega, q⟩

variable {r : Ref}

def complement (r : Ref) (u) := Shape.fork u r.low
def inc (r : Ref) (u) := Shape.fork (complement r u) r.high
def copy (r : Ref) (u) := Shape.fork r.low (complement r u)
def add (src : Shape) (r : Ref) (u v) :=
  let d := drop (.fork v (complement r u)) (one src) 6
  Shape.fork (.fork d r.high) (one src)

theorem complement_ok (e : At z r L) (q : Gives z u (g a)) (h : a+14 ≤ L) :
    Gives z (complement r u) (t (L-a)) := by
  have s := q.use e.low (gtHigh (by omega))
  rwa [show L-6-a+6 = L-a by omega] at s

theorem inc_ok (e : At z r L) (q : Gives z u (g a)) (h : a+14 ≤ L) :
    Gives z (inc r u) (g (a+1)) := by
  have s := (complement_ok e q h).use e.high (tg (by omega))
  rwa [show L-(L-a)+1 = a+1 by omega] at s

theorem copy_ok (e : At z r L) (q : Gives z u (g a)) (lo : 7 ≤ a) (h : a+14 ≤ L) :
    Gives z (copy r u) (t (a-6)) := by
  have s := e.low.use (complement_ok e q h) (tt _ _)
  rwa [show mul (L-6) (L-a) = a-6 by unfold mul; split <;> omega] at s

theorem add_ok (p : Gives z src (g n)) (e : At z r L)
    (q : Gives z u (g a)) (f : Gives z v (g b)) (lo : 1 ≤ a+b) (h : a+b+14 ≤ L) :
    Gives z (add src r u v) (g (a+b)) := by
  have c := f.use (complement_ok e q (by omega)) (gtHigh (by omega))
  have d := dropT c (one_ok p) 6 (by omega)
  have s := d.use e.high (tg (by omega))
  have ans := s.use (one_ok p) (gtPast (by omega))
  rwa [show L-(L-a-b+6-6)+1-1 = a+b by omega] at ans

end FrontierResearch.GateReference
