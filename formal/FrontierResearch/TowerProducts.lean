import FrontierResearch.WeakOpen

/-! Computation by two binary letters. The paths here are directed, and each
step is a contraction of a saturated letter in an application context. -/
namespace FrontierResearch.TowerProducts
open Lambda Head WeakOpen

def reverseBody := Body.fork .y .x

def nest : Nat → Body → Body
  | 0, a => a
  | n+1, a => .fork .x (nest n a)

/-- D x y = x⁷ (((y (x⁷ x)) y) (x⁶ y)), with powers nested to the right. -/
def sevenBody := nest 7 (.fork (.fork (.fork .y (nest 7 .x)) .y) (nest 6 .y))

def T := W.two reverseBody
def G := W.ap (.two sevenBody) T

def tower : Nat → W → W
  | 0, a => a
  | i+1, a => .ap T (tower i a)

def t (i) := tower i T
def g (i) := tower i G
def F (i) := W.ap G (g i)

/-- The actual word given as data to the recursive head. -/
def seed : Nat → Mix
  | 0 => .app (.binary sevenBody) (.binary reverseBody)
  | i+1 => .app (.binary reverseBody) (seed i)

theorem closed_seed (i) : closed (seed i) = g i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (W.ap T) ih

theorem turn (a b) : Path (.ap (.ap T a) b) (.ap b a) :=
  .step (.two reverseBody a b) (.refl _)

theorem unfoldG (a) :
    Path (.ap G a) (tower 7 (.ap (.ap (.ap a (t 7)) a) (tower 6 a))) :=
  .step (.two sevenBody T a) (.refl _)

theorem under (n) (p : Path a b) : Path (tower n a) (tower n b) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact ih.right T

theorem join (i j a) : tower i (tower j a) = tower (j+i) a := by
  induction i with
  | zero => rfl
  | succ _ ih => exact congrArg (W.ap T) ih

theorem cancel (a b) {i j} (h : i ≤ j) :
    Path (.ap (tower i a) (tower j b)) (.ap a (tower (j-i) b)) := by
  induction i generalizing j with
  | zero => exact .refl _
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact (turn _ _).trans ((turn _ _).trans (ih (Nat.le_of_succ_le_succ h)))

theorem past (a b) {i j} (h : j < i) :
    Path (.ap (tower i a) (tower j b)) (.ap b (tower (i-j-1) a)) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [show i+1-j-1 = i-j by omega]
    exact (turn _ _).trans (cancel b a (by omega : j ≤ i))

def mul (i j : Nat) := if i ≤ j then j-i+1 else i-j

theorem tt (i j) : Path (.ap (t i) (t j)) (t (mul i j)) := by
  unfold mul
  split
  · exact cancel T T (by assumption : i ≤ j)
  · rw [show i-j = i-j-1+1 by omega]
    exact past T T (by omega : j < i)

theorem tg {i j} (h : i ≤ j) :
    Path (.ap (t i) (g j)) (g (j-i+1)) := cancel T G h

theorem gtPast {i j} (h : j < i) :
    Path (.ap (g i) (t j)) (g (i-j)) := by
  rw [show i-j = i-j-1+1 by omega]
  exact past G T h

theorem gg {i j} (h : i ≤ j) :
    Path (.ap (g i) (g j)) (F (j-i)) := cancel G G h

/-- Index after applying G to a stack ending in T. -/
def d (n) := mul (mul (mul n 7) n) (n+6) + 7

theorem gT (n) : Path (.ap G (t n)) (t (d n)) := by
  apply (unfoldG _).trans
  rw [show tower 6 (t n) = t (n+6) from join 6 n T]
  unfold d t
  rw [← join 7]
  apply under
  exact (((tt n 7).left _).trans (tt _ n) |>.left _).trans (tt _ _)

theorem dHigh {n} (h : 8 ≤ n) : d n = n+6 := by
  have first : mul n 7 = n - 7 := if_neg (by omega)
  have second : mul (n-7) n = 8 := by
    rw [mul, if_pos (by omega)]
    omega
  rw [d, first, second, mul, if_pos (by omega)]
  omega

theorem gt {i j} (h : i ≤ j) :
    Path (.ap (g i) (t j)) (t (d (j-i))) :=
  (cancel G T h).trans (gT _)

theorem gtHigh {i j} (h : i+8 ≤ j) :
    Path (.ap (g i) (t j)) (t (j-i+6)) := by
  rw [← dHigh (by omega : 8 ≤ j-i)]
  exact gt (by omega)

theorem tgPast {i j} (h : j < i) :
    Path (.ap (t i) (g j)) (t (d (i-j-1))) :=
  (past T G h).trans (gT _)

def r (n) := d (7-n)
def s (n) := d (r n - n - 1)

def boundary (n) :=
  if s n > n+6 then t (d (s n - (n+6) - 1) + 7)
  else g (n+6-s n+1+7)

theorem small {n} (h : n ≤ 7) : Path (F n) (boundary n) := by
  have hr : n < r n := (by decide : ∀ i : Fin 8, i.val < r i.val) ⟨n, by omega⟩
  have p : Path (.ap (.ap (g n) (t 7)) (g n)) (t (s n)) :=
    ((gt h).left _).trans (tgPast hr)
  apply (unfoldG (g n)).trans
  rw [show tower 6 (g n) = g (n+6) from join 6 n G]
  apply (under 7 (p.left _)).trans
  unfold boundary
  split
  · unfold t
    rw [← join]
    exact under 7 (tgPast (by omega))
  · unfold g
    rw [← join 7]
    exact under 7 (tg (by omega : s n ≤ n+6))

theorem six : Path (F 6) (g 8) := small (by decide)
theorem seven : Path (F 7) (g 12) := small (by decide)

theorem twelve {n} (h : 8 ≤ n) :
    Path (.ap (.ap (g n) (t 7)) (g n)) (g 12) := by
  apply ((gtPast (by omega : 7 < n)).left _).trans
  apply (gg (by omega : n-7 ≤ n)).trans
  rw [show n-(n-7) = 7 by omega]
  exact seven

theorem recur {n} (h : 2 ≤ n) : Path (F (n+6)) (tower 7 (F n)) := by
  apply (unfoldG (g (n+6))).trans
  rw [show tower 6 (g (n+6)) = g (n+6+6) from join 6 (n+6) G]
  apply under
  apply ((twelve (by omega : 8 ≤ n+6)).left _).trans
  apply (gg (by omega : 12 ≤ n+6+6)).trans
  rw [show n+6+6-12 = n by omega]
  exact .refl _

theorem recurTo {n k : Nat} {b : W} (h : 2 ≤ n) (p : Path (F n) (tower k b)) :
    Path (F (n+6)) (tower (k+7) b) := by
  rw [← join 7]
  exact (recur h).trans (under 7 p)

/-- The two progressions used for growth and for copying a height. -/
theorem mulSix (m : Nat) (h : 1 ≤ m) : Path (F (6*m)) (g (7*m+1)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m; exact six
    rw [Nat.mul_succ, Nat.mul_succ, show 7*m+7+1 = 7*m+1+7 by omega]
    exact recurTo (by omega : 2 ≤ 6*m) (ih (by omega))

theorem mulSixTwo (m : Nat) : Path (F (6*m+2)) (t (7*m+23)) := by
  induction m with
  | zero => exact small (by decide)
  | succ m ih =>
    rw [Nat.mul_succ, Nat.mul_succ, show 6*m+6+2 = 6*m+2+6 by omega,
      show 7*m+7+23 = 7*m+23+7 by omega]
    exact recurTo (by omega : 2 ≤ 6*m+2) ih

def base (n : Nat) := if n % 6 ≤ 1 then G else T

theorem kind (n : Nat) (h : 2 ≤ n) : ∃ k, Path (F n) (tower k (base n)) := by
  by_cases b : n ≤ 7
  · have e : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨23, small b⟩
    · exact ⟨22, small b⟩
    · exact ⟨23, small b⟩
    · exact ⟨22, small b⟩
    · exact ⟨8, six⟩
    · exact ⟨12, seven⟩
  obtain ⟨k, p⟩ := kind (n-6) (by omega)
  have e : base (n-6) = base n := by unfold base; rw [show (n-6)%6 = n%6 by omega]
  rw [e] at p
  refine ⟨k+7, ?_⟩
  have a := recurTo (by omega : 2 ≤ n-6) p
  rwa [show n-6+6 = n by omega] at a
termination_by n

/-- Only the shared base survives cancellation of these two stacks. -/
theorem testPair {n} (h : 2 ≤ n) :
    Path (.ap (F (n+6)) (F n)) (if n%6 ≤ 1 then g 8 else t 7) := by
  obtain ⟨k,p⟩ := kind n h
  apply (((recur h).trans (under 7 p)).left _).trans
  apply (p.right _).trans
  rw [join]
  apply (past (base n) (base n) (by omega : k < k+7)).trans
  rw [show k+7-k-1 = 6 by omega]
  unfold base
  split
  · exact six
  · exact .refl _

end FrontierResearch.TowerProducts
