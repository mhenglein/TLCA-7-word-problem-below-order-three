import FrontierResearch.TowerProducts

/-! A single binary letter with two uses. Its body is a finite tree even
when the parameter m is a large circuit. No stack law is assumed here. -/
namespace FrontierResearch.Dual
open Lambda Head WeakOpen
open TowerProducts (T t tower turn mul tt nest cancel past join under)

def substB (a b : Body) : Body → Body
  | .x => a
  | .y => b
  | .fork l r => .fork (substB a b l) (substB a b r)

def dec {α : Type} (ap : α → α → α) (one : α) : Nat → α → α
  | 0, a => a
  | i+1, a => ap (dec ap one i a) one

/-- Wiring shared by raw syntax and evaluation on words. -/
def wire {α : Type} (ap : α → α → α) (M : α → α → α) (c y : α) : α :=
  let one := ap (ap c c) (ap c c)
  let d := dec ap one
  let a := d 25 c
  let u := d 26 (ap (ap y (d 29 c)) y)
  let bit := d 93 (ap a u)
  let z := ap (ap (ap (ap y (d 20 c)) y) (d 24 c)) y
  ap (M a bit) (ap a z)

def switch (m : Body) : Body :=
  wire Body.fork (fun a b => substB a b m) (.fork (.fork .y .x) .y) .y

def letter (m : Body) := nest 7 (.fork (.fork .x .x) (switch m))
def X (m : Body) := W.two (letter m)
def G (m : Body) := W.ap (X m) T
def g (m : Body) (i : Nat) := tower i (G m)
def F (m : Body) (i : Nat) := W.ap (G m) (g m i)
def C (x y : W) := W.ap (.ap y x) y
def B (m : Body) (x y : W) := body x y (switch m)

theorem eval_subst (x y : W) (a b m : Body) :
    body x y (substB a b m) = body (body x y a) (body x y b) m := by
  induction m with
  | x | y => rfl
  | fork l r p q => simp only [substB,body,p,q]

theorem eval_dec (x y : W) (a b : Body) (k : Nat) :
    body x y (dec Body.fork b k a) = dec W.ap (body x y b) k (body x y a) := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (fun z => W.ap z (body x y b)) ih

theorem eval_switch (m : Body) (x y : W) :
    B m x y = wire W.ap (fun a b => body a b m) (C x y) y := by
  simp only [B,switch,wire,eval_subst,eval_dec,body,C]

variable {m : Body} {a b c e : W} {i j : Nat}

theorem pair (p : Path a b) (q : Path c e) : Path (.ap a c) (.ap b e) :=
  (p.left _).trans (q.right _)

theorem self (p : Path a b) : Path (.ap a a) (.ap b b) := pair p p

theorem decT (p : Path a (t i)) (q : Path c (t 1)) (k : Nat) (hi : 1 ≤ i) :
    Path (dec W.ap c k a) (t (max 1 (i-k))) := by
  induction k with
  | zero => rwa [Nat.sub_zero,Nat.max_eq_right hi]
  | succ k ih =>
    rw [show max 1 (i-(k+1)) = mul (max 1 (i-k)) 1 by unfold mul; split <;> omega]
    exact (pair ih q).trans (tt _ _)

theorem gtPast (m : Body) (h : j < i) :
    Path (.ap (g m i) (t j)) (g m (i-j)) := by
  rw [show i-j = i-j-1+1 by omega]
  exact past (G m) T h

theorem tg (m : Body) (h : i ≤ j) :
    Path (.ap (t i) (g m j)) (g m (j-i+1)) := cancel T (G m) h

theorem gg (m : Body) (h : i ≤ j) :
    Path (.ap (g m i) (g m j)) (F m (j-i)) := cancel (G m) (G m) h

theorem ggPast (m : Body) (h : j < i) :
    Path (.ap (g m i) (g m j)) (F m (i-j-1)) := past (G m) (G m) h

theorem decG (p : Path a (g m i)) (q : Path c (t 1)) (k : Nat) (h : k < i) :
    Path (dec W.ap c k a) (g m (i-k)) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [show i-(k+1) = i-k-1 by omega]
    exact (pair (ih (by omega)) q).trans (gtPast m (by omega))

theorem idem (m : Body) : Path (body (t 1) (t 1) m) (t 1) := by
  induction m with
  | x | y => exact .refl _
  | fork _ _ a b => exact (pair a b).trans (tt 1 1)

theorem leftOne (a : W) : Path (.ap (t 1) (.ap T a)) (.ap T a) :=
  (turn _ _).trans (turn _ _)

theorem unfoldG (m : Body) (y : W) :
    Path (.ap (G m) y) (tower 7 (.ap (B m T y) T)) :=
  .step (.two _ _ _) (under 7 (turn T _))

end FrontierResearch.Dual
