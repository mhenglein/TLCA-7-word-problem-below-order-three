import FrontierResearch.Packed

namespace FrontierResearch.Search

open Virtual Registers Frame Decoder Numbering PreludeCode Machine ReductionSource
open Assembler Block Emulate Hardness

def iter (f : Nat → Nat) (x k : Nat) : Nat := Nat.repeat f k x

def Meets (f : Nat → Nat) (x y : Nat) : Prop :=
  ∃ i j, iter f x i = iter f y j

def state0 (x m : Nat) : Store := frame x x m 0 0 0 0 0 0 0
def entry (x m : Nat) : Store := frame x x m 0 1 0 0 0 0 0
def hit (x m : Nat) : Store := frame 0 x m 0 0 0 0 0 0 0

def decrement6 : Cmd := .test 6 .skip .skip

theorem decrement6_ok (a b i p d w n q r t : Nat) :
    Eval decrement6 (frame a b i p d w (n+1) q r t)
      (frame a b i p d w n q r t) := by
  unfold decrement6
  refine .pos (Nat.zero_lt_succ _) ?_
  rw [write6]
  exact .skip

theorem move60 (a b i p d w n q r t : Nat) :
    Eval (move 6 0) (frame a b i p d w n q r t)
      (frame (a+n) b i p d w 0 q r t) := by
  unfold move
  have h := transfer 6 (.add 0)
    (fun l z => frame (a+z) b i p d w l q r t)
    (fun _ _ => rfl) (by
      intro l z
      rw [write6]
      exact add (by rw [write0]; rfl)) n 0
  simpa only [Nat.add_zero, Nat.zero_add] using h

def decode : Cmd :=
  .seq move05 (.seq peel (.seq decrement6 (move 6 0)))

theorem decode_ok (p : Nat) (n : Nat) :
    Eval decode (frame (2^n) 0 0 p 1 0 0 0 0 0)
      (frame n 0 0 p 1 0 0 0 0 0) := by
  refine .seq (move05_ok (a:=2^n) (b:=0) (i:=0) (p:=p) (f:=1)
    (w:=0) (n:=0) (q:=0) (r:=0) (t:=0)) ?_
  rw [Nat.zero_add]
  rw [show 2^n = cell n 0 by simp [cell]]
  refine .seq (peel_ok (a:=0) (b:=0) (i:=0) (p:=p) (f:=1)
    (w:=0) n) ?_
  refine .seq (decrement6_ok 0 0 0 p 1 0 0 0 0 (n:=n)) ?_
  simpa only [Nat.zero_add] using
    (move60 0 0 0 p 1 0 n 0 0 0)

def double : Cmd := scale0 2

theorem double_ok (a b p d w n q r t : Nat) :
    Eval double (frame a b 0 p d 0 n q r t)
      (frame (2*a) b 0 p d 0 n q r t) := by
  simpa [double, Nat.mul_comm] using
    (scale0_ok (a:=a) (b:=b) (p:=p) (f:=d) (n:=n) (q:=q) (r:=r) (t:=t) 2)

def copy25 : Cmd := copy 2 5
def copy10 : Cmd := copy 1 0
def copy90 : Cmd := copy 9 0

theorem move71 (a b i p d w n q r t : Nat) :
    Eval (move 7 1) (frame a b i p d w n q r t)
      (frame a (b+q) i p d w n 0 r t) := by
  have h := transfer 7 (.add 1)
    (fun l z => frame a z i p d w n l r t)
    (fun _ _ => rfl) (by
      intro l z
      rw [write7]
      exact add (by rw [write1]; rfl)) q b
  unfold move
  simpa only [Nat.add_zero, Nat.zero_add] using h

theorem move79 (a b i p d w n q r t : Nat) :
    Eval (move 7 9) (frame a b i p d w n q r t)
      (frame a b i p d w n 0 r (t+q)) := by
  have h := transfer 7 (.add 9)
    (fun l z => frame a b i p d w n l r z)
    (fun _ _ => rfl) (by
      intro l z
      rw [write7]
      exact add (by rw [write9]; rfl)) q t
  unfold move
  simpa only [Nat.add_zero, Nat.zero_add] using h

theorem copy25_ok (a b i p d w n q r t : Nat) :
    Eval copy25 (frame a b i p d 0 n 0 r t)
      (frame a b i p d i n 0 r t) := by
  unfold copy25 copy
  have h := transfer 2 (.seq (.add 5) (.add 7))
    (fun l z => frame a b l p d z n z r t) (fun _ _ => rfl)
    (by
      intro l z
      rw [write2]
      refine .seq .add ?_
      rw [write5]
      exact add (by rw [write7]; rfl)) i 0
  simp only [Nat.zero_add] at h
  refine .seq h ?_
  simpa only [Nat.zero_add] using
    (move72 (a:=a) (b:=b) (i:=0) (p:=p) (f:=d) (w:=i) (n:=n)
      (q:=i) (r:=r) (t:=t))

theorem copy10_ok (a b i p d w n q r t : Nat) :
    Eval copy10 (frame 0 b i p d w n 0 r t)
      (frame b b i p d w n 0 r t) := by
  unfold copy10 copy
  have h := transfer 1 (.seq (.add 0) (.add 7))
    (fun l z => frame z l i p d w n z r t) (fun _ _ => rfl)
    (by
      intro l z
      rw [write1]
      refine .seq .add ?_
      rw [write0]
      exact add (by rw [write7]; rfl)) b 0
  simp only [Nat.zero_add] at h
  refine .seq h ?_
  simpa only [Nat.zero_add] using
    (move71 (a:=b) (b:=0) (i:=i) (p:=p) (d:=d) (w:=w) (n:=n)
      (q:=b) (r:=r) (t:=t))

theorem copy90_ok (a b i p d w n q r t : Nat) :
    Eval copy90 (frame 0 b i p d w n 0 r t)
      (frame t b i p d w n 0 r t) := by
  unfold copy90 copy
  have h := transfer 9 (.seq (.add 0) (.add 7))
    (fun l z => frame z b i p d w n z r l) (fun _ _ => rfl)
    (by
      intro l z
      rw [write9]
      refine .seq .add ?_
      rw [write0]
      exact add (by rw [write7]; rfl)) t 0
  simp only [Nat.zero_add] at h
  refine .seq h ?_
  simpa only [Nat.zero_add] using
    (move79 (a:=t) (b:=b) (i:=i) (p:=p) (d:=d) (w:=w) (n:=n)
      (q:=t) (r:=r) (t:=0))

theorem iter_succ (f : Nat → Nat) (a k : Nat) :
    iter f a (k+1) = f (iter f a k) := by
  induction k with
  | zero => simp [iter, Nat.repeat]
  | succ k ih =>
    simp [iter, Nat.repeat, ih]

theorem iter_comm (f : Nat → Nat) (a k : Nat) :
    iter f (f a) k = f (iter f a k) := by
  induction k with
  | zero => simp [iter, Nat.repeat]
  | succ k ih =>
    simp only [iter, Nat.repeat]
    exact congrArg f ih

theorem loop3_ok {f : Nat → Nat} {c : Cmd}
    (hc : ∀ a b i p d r t, Eval c (frame a b i p d 0 0 0 r t)
      (frame (f a) b i p d 0 0 0 r t))
    (a b i d r t k : Nat) :
    Eval (.loop 3 c) (frame a b i k d 0 0 0 r t)
      (frame (iter f a k) b i 0 d 0 0 0 r t) := by
  induction k generalizing a with
  | zero => simpa [iter, Nat.repeat, Nat.zero_sub, Nat.add_zero] using
      (Eval.stop (s:=frame a b i 0 d 0 0 0 r t) (r:=3) rfl)
  | succ k ih =>
    refine .more (t:=frame (f a) b i k d 0 0 0 r t)
      (Nat.zero_lt_succ _) ?_ ?_
    · rw [write3]
      exact hc a b i k d r t
    · have h := ih (f a)
      rw [iter_succ]
      rw [iter_comm] at h
      exact h

theorem loop4_ok {f : Nat → Nat} {c : Cmd}
    (hc : ∀ a b i p d r t, Eval c (frame a b i p d 0 0 0 r t)
      (frame (f a) b i p d 0 0 0 r t))
    (a b i p r t k : Nat) :
    Eval (.loop 4 c) (frame a b i p k 0 0 0 r t)
      (frame (iter f a k) b i p 0 0 0 0 r t) := by
  induction k generalizing a with
  | zero => simpa [iter, Nat.repeat, Nat.zero_sub, Nat.add_zero] using
      (Eval.stop (s:=frame a b i p 0 0 0 0 r t) (r:=4) rfl)
  | succ k ih =>
    refine .more (t:=frame (f a) b i p k 0 0 0 r t)
      (Nat.zero_lt_succ _) ?_ ?_
    · rw [write4]
      exact hc a b i p k r t
    · have h := ih (f a)
      rw [iter_succ]
      rw [iter_comm] at h
      exact h

def cmpLoop : Cmd := .loop 0 (.test 8 (.add 9) .skip)

theorem cmpLoop_ok (a b x m p d t : Nat) :
    Eval cmpLoop (frame b x m p d 0 0 0 a t)
      (frame 0 x m p d 0 0 0 (a-b) (t+(b-a))) := by
  unfold cmpLoop
  induction b generalizing a t with
  | zero => simpa [Nat.zero_sub, Nat.add_zero] using
      (Eval.stop (s:=frame 0 x m p d 0 0 0 a t) (r:=0) rfl)
  | succ b ih =>
    cases a with
    | zero =>
      refine .more (t:=frame b x m p d 0 0 0 0 (t+1))
        (Nat.zero_lt_succ _) ?_ ?_
      · rw [write0]
        simp [frame]
        exact .zero rfl (add (by rw [write9]; rfl))
      · simpa [Nat.zero_sub, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          using (ih (a:=0) (t:=t+1))
    | succ a =>
      refine .more (t:=frame b x m p d 0 0 0 a t)
        (Nat.zero_lt_succ _) ?_ ?_
      · rw [write0]
        simp [frame]
        exact .pos (Nat.zero_lt_succ _) (by rw [write8]; exact .skip)
      · simpa [Nat.succ_sub_succ_eq_sub, Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using (ih (a:=a) (t:=t))

def clear8 : Cmd := .loop 8 .skip
def clear9 : Cmd := .loop 9 .skip

theorem clear8_ok (a b i p d w n q r t : Nat) :
    Eval clear8 (frame a b i p d w n q r t)
      (frame a b i p d w n q 0 t) := by
  unfold clear8
  refine transfer 8 .skip (fun l _ => frame a b i p d w n q l t)
    (fun _ _ => rfl) ?_ r 0
  intro l z
  rw [write8]
  exact .skip

theorem clear9_ok (a b i p d w n q r t : Nat) :
    Eval clear9 (frame a b i p d w n q r t)
      (frame a b i p d w n q r 0) := by
  unfold clear9
  refine transfer 9 .skip (fun l _ => frame a b i p d w n q r l)
    (fun _ _ => rfl) ?_ t 0
  intro l z
  rw [write9]
  exact .skip

def clear89 : Cmd := .seq clear8 clear9

theorem clear89_ok (a b i p d w n q r t : Nat) :
    Eval clear89 (frame a b i p d w n q r t)
      (frame a b i p d w n q 0 0) := by
  unfold clear89
  exact .seq (clear8_ok a b i p d w n q r t)
    (clear9_ok a b i p d w n q 0 t)

def mismatch : Cmd :=
  .seq clear89 (.seq copy10 (.seq (.add 2) (.add 4)))

def compare : Cmd :=
  .seq cmpLoop (.seq (.test 8 .skip (.add 9))
    (.test 9 clear89 mismatch))

theorem mismatch_ok (x m p d r t : Nat) :
    Eval mismatch (frame 0 x m p d 0 0 0 r t)
      (frame x x (m+1) p (d+1) 0 0 0 0 0) := by
  unfold mismatch
  refine .seq (clear89_ok 0 x m p d 0 0 0 r t) ?_
  refine .seq (copy10_ok 0 x m p d 0 0 0 0 0) ?_
  refine .seq (t:=frame x x (m+1) p d 0 0 0 0 0) ?_ ?_
  · exact add (by rw [write2]; rfl)
  · exact add (by rw [write4]; rfl)

theorem compare_hit (x m p d : Nat) :
    Eval compare (frame m x m p d 0 0 0 m 0)
      (frame 0 x m p d 0 0 0 0 0) := by
  unfold compare
  refine .seq (cmpLoop_ok m m x m p d 0) ?_
  simp only [Nat.sub_self, Nat.zero_add]
  refine .seq (.zero rfl .skip) ?_
  exact .zero rfl (clear89_ok 0 x m p d 0 0 0 0 0)

theorem compare_miss {x m p d a b : Nat} (hne : a ≠ b) :
    Eval compare (frame b x m p d 0 0 0 a 0)
      (frame x x (m+1) p (d+1) 0 0 0 0 0) := by
  unfold compare
  refine .seq (cmpLoop_ok a b x m p d 0) ?_
  by_cases hab : a < b
  · have hp : 0 < b-a := by omega
    have hz : a-b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hab)
    rw [hz]
    refine .seq (.zero rfl .skip) ?_
    simp only [Nat.zero_add]
    refine .pos hp ?_
    rw [write9]
    exact mismatch_ok x m p d 0 ((b-a)-1)
  · have hba : b < a := by omega
    have hp : 0 < a-b := by omega
    have hz : b-a = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hba)
    rw [hz]
    simp only [Nat.zero_add]
    refine .seq (t:=frame 0 x m p d 0 0 0 ((a-b)-1) 1) ?_ ?_
    · refine .pos hp ?_
      rw [write8]
      exact add (by rw [write9]; rfl)
    · refine .pos (Nat.zero_lt_succ _) ?_
      rw [write9]
      exact mismatch_ok x m p d ((a-b)-1) 0

end FrontierResearch.Search
