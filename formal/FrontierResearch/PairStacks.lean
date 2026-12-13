import FrontierResearch.Dual

/-! The stack calculations work for *every* circuit, including projections.
The only fact about m needed in this file is idempotence on T₁. -/
namespace FrontierResearch.PairStacks
open Dual Lambda Head WeakOpen
open TowerProducts (T t tower turn mul tt cancel past join under)

def cut (y : W) (i j : Nat) := W.ap (.ap (.ap (.ap y (t i)) y) (t j)) y
def d (i : Nat) := max 1 i + 7

variable {m : Body} {a y : W} {i j n : Nat}

/-- Strip the two identities and the final application to T, but
only once the inner value has been shown to have a T prefix. -/
theorem data (m : Body) (p : Path (C T y) (t i)) (lo : 1 ≤ i) (hi : i ≤ 26)
    (q : Path (.ap (.ap y (t 1)) y) (t j)) (lj : 1 ≤ j) (hj : j ≤ 27)
    (z : Path (cut y (max 1 (i-20)) (max 1 (i-24))) (.ap T a)) :
    Path (.ap (G m) y) (tower 7 (.ap T a)) := by
  have cc : Path _ (t 1) := (self p).trans ((tt i i).trans (by
    rw [show mul i i = 1 by simp [mul]]
    exact .refl _))
  have one := (self cc).trans (tt 1 1)
  have da := decT p one 25 lo
  have dd := decT p one 29 lo
  rw [show max 1 (i-25) = 1 by omega] at da
  rw [show max 1 (i-29) = 1 by omega] at dd
  have u := decT (((dd.right y).left y).trans q) one 26 lj
  rw [show max 1 (j-26) = 1 by omega] at u
  have b := decT ((pair da u).trans (tt 1 1)) one 93 (by decide)
  have mask := (da.body b m).trans (idem m)
  have z' := ((pair (((decT p one 20 lo).right y).left y)
    (decT p one 24 lo)).left y).trans z
  have v := (pair da z').trans (leftOne _)
  have w := (pair mask v).trans (leftOne _)
  apply (unfoldG m y).trans
  rw [eval_switch]
  exact under 7 ((w.left T).trans (turn _ _))

theorem hitT (n : Nat) :
    Path (.ap (.ap (t n) (t 1)) (t n)) (t (if n = 1 then 1 else 2)) := by
  have p := ((tt n 1).left (t n)).trans (tt _ _)
  rw [show mul (mul n 1) n = (if n = 1 then 1 else 2) by
    unfold mul; split <;> split <;> split <;> omega] at p
  exact p

theorem gT (m : Body) (n : Nat) : Path (.ap (G m) (t n)) (t (d n)) := by
  have c : Path (C T (t n)) (t 1) := by
    have p := ((tt n 0).left (t n)).trans (tt _ _)
    rw [show mul (mul n 0) n = 1 by unfold mul; split <;> split <;> omega] at p
    exact p
  have q := hitT n
  have z := ((q.left _).trans (tt _ 1) |>.left (t n)).trans (tt _ _)
  rw [show mul (mul (if n = 1 then 1 else 2) 1) n = max 1 n by
    unfold mul; split <;> split <;> split <;> omega] at z
  rw [d, show t (max 1 n+7) = tower 7 (t (max 1 n)) from (join _ _ _).symm]
  have h : max 1 n = (max 1 n-1)+1 := by omega
  rw [h] at z ⊢
  exact data m c (by decide) (by decide) q (by split <;> decide) (by split <;> decide) z

theorem gt (m : Body) (h : i ≤ j) :
    Path (.ap (g m i) (t j)) (t (d (j-i))) :=
  (cancel (G m) T h).trans (gT m _)

theorem tgPast (m : Body) (h : j < i) :
    Path (.ap (t i) (g m j)) (t (d (i-j-1))) :=
  (past T (G m) h).trans (gT m _)

theorem zero (m : Body) : Path (F m 0) (t 26) := by
  have c : Path (C T (g m 0)) (t 14) :=
    ((gT m 0).left _).trans (tgPast m (by decide : 0 < 8))
  have q : Path (.ap (.ap (g m 0) (t 1)) (g m 0)) (t 14) :=
    ((gT m 1).left _).trans (tgPast m (by decide : 0 < 8))
  have z := (((q.left _).trans (tt 14 1)).left _).trans (tgPast m (by decide : 0 < 13))
  exact data m c (by decide) (by decide) q (by decide) (by decide) z

theorem posC (m : Body) (h : 0 < n) : Path (C T (g m n)) (t 26) := by
  have p := gtPast m h
  rw [Nat.sub_zero] at p
  apply (p.left _).trans
  apply (gg m (Nat.le_refl n)).trans
  rw [Nat.sub_self]
  exact zero m

theorem one (m : Body) : Path (F m 1) (t 27) := by
  have q : Path (.ap (.ap (g m 1) (t 1)) (g m 1)) (t 13) :=
    ((gt m (by decide : 1 ≤ 1)).left _).trans (tgPast m (by decide : 1 < 8))
  have p := ((gt m (by decide : 1 ≤ 6)).left _).trans (tgPast m (by decide : 1 < 12))
  have z := (((p.left _).trans (tt 17 2)).left _).trans (tgPast m (by decide : 1 < 15))
  exact data m (posC m (by decide : 0 < 1)) (by decide) (by decide) q
    (by decide) (by decide) z

theorem core (m : Body) (h : 2 ≤ n)
    (z : Path (cut (g m n) 6 2) (.ap T a)) : Path (F m n) (tower 7 (.ap T a)) := by
  have q := ((gtPast m (by omega : 1 < n)).left _).trans (gg m (by omega : n-1 ≤ n))
  rw [show n-(n-1)=1 by omega] at q
  exact data m (posC m (by omega : 0 < n)) (by decide) (by decide) (q.trans (one m))
    (by decide) (by decide) z

def out (m : Body) (n : Nat) :=
  if n%6 = 0 then g m (7*(n/6)+1) else t (7*(n/6)+30-3*(n%6))

def endIndex (n : Nat) := mul (d (d (6-n)-n-1)) 2

theorem boundary (m : Body) (h : 1 ≤ n) (le : n ≤ 6) :
    Path (F m n) (out m n) := by
  by_cases e : n = 1
  · subst n; exact one m
  have q := ((gt m le).left _).trans (tgPast m (by unfold d; omega : n < d (6-n)))
  have w : Path (.ap (.ap (.ap (g m n) (t 6)) (g m n)) (t 2)) (t (endIndex n)) :=
    (q.left _).trans (tt _ _)
  have h' : 2 ≤ n := by omega
  have z := w.left (g m n)
  have e' : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases e' with rfl|rfl|rfl|rfl|rfl
  · exact core m h' (z.trans (tgPast m (by decide : 2 < 13)))
  · exact core m h' (z.trans (tgPast m (by decide : 3 < 11)))
  · exact core m h' (z.trans (tgPast m (by decide : 4 < 9)))
  · exact core m h' (z.trans (tgPast m (by decide : 5 < 7)))
  · exact core m h' (z.trans (tg m (by decide : 6 ≤ 6)))

theorem six (m : Body) : Path (F m 6) (g m 8) := boundary m (by decide) (by decide)

theorem positive (m : Body) (n : Nat) : ∃ u, out m n = W.ap T u := by
  unfold out
  split
  · exact ⟨_,rfl⟩
  · have e : 7*(n/6)+30-3*(n%6) = 7*(n/6)+30-3*(n%6)-1+1 := by omega
    rw [e]; exact ⟨_,rfl⟩

theorem out_more (m : Body) (n : Nat) : out m (n+6) = tower 7 (out m n) := by
  unfold out
  rw [show (n+6)%6 = n%6 by omega]
  split
  · unfold g; rw [join]; congr 1; omega
  · unfold t; rw [join]; congr 1; omega

theorem advance (m : Body) (h : 1 ≤ n) (p : Path (F m n) (out m n)) :
    Path (F m (n+6)) (out m (n+6)) := by
  have a := ((gtPast m (by omega : 6 < n+6)).left _).trans (gg m (by omega : n+6-6 ≤ n+6))
  rw [show n+6-(n+6-6)=6 by omega] at a
  have b := (((a.trans (six m)).left _).trans (gtPast m (by decide : 2 < 8))).left (g m (n+6))
  have z := b.trans (gg m (by omega : 6 ≤ n+6))
  rw [Nat.add_sub_cancel] at z
  obtain ⟨u,hu⟩ := positive m n
  rw [out_more,hu]
  rw [hu] at p
  exact core m (by omega) (z.trans p)

/-- Closed form on all positive inputs. Zero has a different base. -/
theorem products (m : Body) {n : Nat} (h : 1 ≤ n) : Path (F m n) (out m n) := by
  by_cases l : n ≤ 6
  · exact boundary m h l
  have v := advance m (by omega : 1 ≤ n-6) (products m (by omega : 1 ≤ n-6))
  rwa [Nat.sub_add_cancel (by omega : 6 ≤ n)] at v
termination_by n

theorem mulSix (m : Body) (n : Nat) (h : 1 ≤ n) :
    Path (F m (6*n)) (g m (7*n+1)) := by
  have p := products m (by omega : 1 ≤ 6*n)
  rwa [out, if_pos (by omega : 6*n%6=0),show 6*n/6=n by omega] at p

theorem mulSixTwo (m : Body) (n : Nat) :
    Path (F m (6*n+2)) (t (7*n+24)) := by
  have p := products m (by omega : 1 ≤ 6*n+2)
  rwa [out, if_neg (by omega : ¬(6*n+2)%6=0),
    show 7*((6*n+2)/6)+30-3*((6*n+2)%6)=7*n+24 by omega] at p

theorem testPair (m : Body) (h : 1 ≤ n) :
    Path (.ap (F m (n+6)) (F m n)) (if n%6=0 then g m 8 else t 7) := by
  apply (pair (products m (by omega : 1 ≤ n+6)) (products m h)).trans
  rw [out_more,out]
  split
  · unfold g; rw [join]
    apply (ggPast m (by omega : 7*(n/6)+1 < 7*(n/6)+1+7)).trans
    rw [show 7*(n/6)+1+7-(7*(n/6)+1)-1 = 6 by omega]
    exact six m
  · unfold t; rw [join]
    apply (tt _ _).trans
    rw [show mul (7*(n/6)+30-3*(n%6)+7) (7*(n/6)+30-3*(n%6)) = 7 by
      unfold mul; split <;> omega]
    exact .refl _

end FrontierResearch.PairStacks
