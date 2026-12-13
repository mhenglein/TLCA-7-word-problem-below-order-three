import FrontierResearch.GateBits

/-! Two overlapping pairs of residues select one base-six digit. -/
namespace FrontierResearch.GateDigit
open Head WeakOpen TowerProducts GateBits
variable {z : W} {src : Shape} {n i : Nat}

def probeAt (src i) := Shape.fork (constG src i) src

def band (src i) :=
  let pair := Shape.fork (probeAt src i) (probeAt src (i+6))
  drop (.fork (.fork pair (top src)) (constT src 19)) (one src) 2

theorem probeAt_ok (p : Gives z src (g n)) (h : 240 ≤ n) (lo : 1 ≤ i) (hi : i ≤ 12) :
    Gives z (probeAt src i) (F (n-i)) :=
  (constG_ok p (by omega) lo hi).use p (gg (by omega))

theorem band_ok (p : Gives z src (g n)) (h : 240 ≤ n) (lo : 1 ≤ i) (hi : i ≤ 6) :
    Gives z (band src i) (bit (decide ((n-i)%6 ≤ 1))) := by
  have a := probeAt_ok p h lo (by omega)
  have b := probeAt_ok (i := i+6) p h (by omega) (by omega)
  have d := testPair (by omega : 2 ≤ n-(i+6))
  rw [show n-(i+6)+6 = n-i by omega, show (n-(i+6))%6 = (n-i)%6 by omega] at d
  have pair := a.use b d
  have ref := constT_ok (i := 19) p (by decide) (by decide)
  have endTest : ∀ {w}, Gives z w (t 1) →
      Gives z (drop w (one src) 2) (t 1) :=
    fun {_} r => (r.use (one_ok p) (tt 1 1)).use (one_ok p) (tt 1 1)
  by_cases e : (n-i)%6 ≤ 1
  · rw [if_pos e] at pair
    rw [decide_eq_true e]
    have c : Gives z _ (t 23) := pair.use (top_ok p) (gt (by decide : 8 ≤ 25))
    exact dropT (c.use ref (tt 23 19)) (one_ok p) 2 (by decide)
  · rw [if_neg e] at pair
    rw [decide_eq_false e]
    have c := pair.use (top_ok p) (tt 7 25)
    exact endTest (c.use ref (tt 19 19))

def index (r : Nat) := (r+5)%6+1
def digit (src r) := both src (band src (index r)) (band src (index (r+5)))

theorem digit_ok (p : Gives z src (g n)) (h : 240 ≤ n) (r : Nat) (hr : r < 6) :
    Gives z (digit src r) (bit (decide (n%6 = r))) := by
  have a (k) := band_ok (i := index k) p h (by unfold index; omega) (by unfold index; omega)
  have e : (decide ((n-index r)%6 ≤ 1) && decide ((n-index (r+5))%6 ≤ 1)) =
      decide (n%6 = r) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff]
    unfold index
    omega
  rw [← e]
  exact both_ok p (a r) (a (r+5))

def trim (src : Shape) : Nat → Shape
  | 0 => src
  | k+1 => lower (digit src (k+1)) (trim src k) (k+1)

theorem trim_ok (p : Gives z src (g n)) (h : 240 ≤ n) (k : Nat) (hk : k < 6) :
    Gives z (trim src k) (g (n - (if n%6 ≤ k then n%6 else 0))) := by
  induction k with
  | zero => rw [show (if n%6 ≤ 0 then n%6 else 0) = 0 by split <;> omega]; exact p
  | succ k ih =>
    have q := digit_ok p h (k+1) hk
    have a := lower_ok q (ih (by omega)) (k+1) (by split <;> split <;> omega)
    simp only [decide_eq_true_eq] at a
    rw [show n - (if n%6 ≤ k then n%6 else 0) - (if n%6 = k+1 then k+1 else 0) =
      n - (if n%6 ≤ k+1 then n%6 else 0) by split <;> split <;> split <;> omega] at a
    exact a

def rounded (src) := trim src 5

theorem rounded_ok (p : Gives z src (g n)) (h : 240 ≤ n) :
    Gives z (rounded src) (g (6*(n/6))) := by
  have a := trim_ok p h 5 (by decide)
  rwa [if_pos (by omega : n%6 ≤ 5), show n-n%6 = 6*(n/6) by omega] at a

end FrontierResearch.GateDigit
