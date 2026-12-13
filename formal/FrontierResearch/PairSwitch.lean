import FrontierResearch.PairStacks
import FrontierResearch.GateCompiler

/-! Two uses of the same switch. The first row supplies the argument
for computing C in the second. Both only require previously proved stack
products. In particular no termination of arbitrary words is needed. -/
namespace FrontierResearch.PairSwitch
open Dual PairStacks Lambda Head WeakOpen Heights
open TowerProducts (T t tower turn tt)

variable {m : Body} {i j k n : Nat}

theorem falls (m : Body) {r : Nat} (h : j < i) (e : i-j-1 = r)
    (p : 1 ≤ r) (q : out m r = t k) : Path (.ap (g m i) (g m j)) (t k) := by
  apply (ggPast m h).trans
  rw [e,← q]; exact products m p

theorem rises (m : Body) {r : Nat} (h : i ≤ j) (e : j-i = r)
    (p : 1 ≤ r) (q : out m r = t k) : Path (.ap (g m i) (g m j)) (t k) := by
  apply (gg m h).trans
  rw [e,← q]; exact products m p

/-- s = offset of C, r = height controlling U, h = raw bit before the
93 decrements. The two products in Z have indices s+19 and 23. -/
theorem row (m : Body) {x : W} {s r h : Nat} (hn : 340 ≤ n)
    (c : Path (C x (g m n)) (g m (n-s))) (lo : 25 ≤ s) (hi : s ≤ 75)
    (sr : s+1 < r) (hp : 1 ≤ h) (hr : r ≤ 146)
    (p₁ : out m (s+28) = t r) (p₂ : out m (r-s-1) = t h)
    (p₃ : out m (s+19) = t (s+48)) (p₄ : out m (s-10) = t (s+10)) :
    Path (B m x (g m n))
      (.ap (body (g m (n-(s+25))) (t (max 1 (h-93))) m) (t (s+10))) := by
  have cc := (self c).trans (gg m (Nat.le_refl _))
  rw [Nat.sub_self] at cc
  have one := (self (cc.trans (zero m))).trans (tt 26 26)
  have di (i : Nat) (hi : i ≤ 29) := decG c one i (by omega)
  have a := di 25 (by decide)
  have start := ((di 29 (by decide)).right (g m n)).trans
    (falls m (by omega) (by omega) (by omega) p₁)
  have u := decG ((start.left _).trans (tg m (by omega : r ≤ n))) one 26 (by omega)
  have raw := (pair a u).trans (falls m (by omega) (by omega) (by omega) p₂)
  have bit := decT raw one 93 (by omega)
  have f := ((di 20 (by decide)).right (g m n)).trans
    (falls m (by omega) (by omega) (by omega) p₃)
  have w := (f.left _).trans (tg m (by omega : s+48 ≤ n))
  have l := (pair w (di 24 (by decide))).trans (rises m (by omega)
    (by omega : _ = 23) (by decide) (show out m 23 = t 36 by rfl))
  have z := (l.left _).trans (tg m (by omega : 36 ≤ n))
  have v := (pair a z).trans (rises m (by omega) (by omega) (by omega) p₄)
  rw [show n-s-25=n-(s+25) by omega] at a
  rw [eval_switch]
  exact pair (a.body bit m) v

/-- Conditional circuit specification. The data lemmas themselves do
not take this as a hypothesis. -/
structure Codes (m : Body) (tab : Table) : Prop where
  off : ∀ i, GateCompiler.limit tab ≤ i → Path (body (g m i) (t 1) m) (g m 1)
  on : ∀ i, GateCompiler.limit tab ≤ i → Path (body (g m i) (t 2) m) (g m (tab.step i+185))

variable {tab : Table}

theorem firstRow (e : Codes m tab) (hn : 340 ≤ n) (hi : GateCompiler.limit tab ≤ n-50) :
    Path (B m (g m (n-1)) (g m n)) (t 41) := by
  have a := ggPast m (by omega : n-1 < n)
  rw [show n-(n-1)-1 = 0 by omega] at a
  have c := ((a.trans (zero m)).left _).trans (tg m (by omega : 26 ≤ n))
  rw [show n-26+1 = n-25 by omega] at c
  have p := row m (s:=25) (r:=71) (h:=70) hn c (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
  exact p.trans (((e.off _ hi).left _).trans (gt m (by decide : 1 ≤ 35)))

/-- Two successive applications of the same high stack. -/
theorem twice (m : Body) (hn : 340 ≤ n) {a : W} (p : Path a (t i))
    (hi : i ≤ 53) (lo : 2 ≤ i) (v : out m (i-1) = t j) :
    Path (.ap (g m (n-1)) (.ap (g m (n-1)) a)) (t j) := by
  have first := (p.right _).trans (gtPast m (by omega : i < n-1))
  exact (first.right _).trans (falls m (by omega) (by omega) (by omega) v)

theorem secondC (e : Codes m tab) (hn : 340 ≤ n) (hi : GateCompiler.limit tab ≤ n-50) :
    Path (C (X m) (g m n)) (g m (n-75)) := by
  have a := gg m (Nat.le_refl (n-1))
  rw [Nat.sub_self] at a
  have b := (pair (a.trans (zero m)) (firstRow e hn hi)).trans (tt 26 41)
  have p := twice m (i:=16) (j:=35) hn b (by decide) (by decide) rfl
  have q := twice m (j:=53) hn p (by decide) (by decide) rfl
  have r := twice m (j:=74) hn q (by decide) (by decide) rfl
  have s := (r.right _).trans (gtPast m (by omega : 74 < n-1))
  rw [show n-1-74 = n-75 by omega] at s
  have first : Path (.ap (g m n) (X m)) (.ap (X m) (g m (n-1))) := by
    cases n with
    | zero => omega
    | succ n => exact turn _ _
  exact (first.left _).trans (.step (.two _ _ _) s)

/-- One update with no assumptions on the output height. -/
theorem update (e : Codes m tab) (h : GateCompiler.limit tab ≤ n) :
    Path (B m (X m) (g m (n+100))) (g m (tab.step n+100)) := by
  have le := GateCompiler.ample h
  have hn : 340 ≤ n+100 := by omega
  have c := secondC e hn (by omega)
  have p := row m (s:=75) (r:=146) (h:=95) hn c (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
  rw [show n+100-(75+25) = n by omega] at p
  have q := ((e.on n h).left _).trans (gtPast m (by omega : 85 < tab.step n+185))
  rw [show tab.step n+185-85 = tab.step n+100 by omega] at q
  exact p.trans q

end FrontierResearch.PairSwitch
