import FrontierResearch.CeerCode

/-! Destructive comparison for independent iteration counts. A failed
comparison restores the input, increments the index and sets the guard. -/
namespace FrontierResearch.Search
open Virtual Registers Frame CeerCode

def Meets (f : Nat → Nat) (x y : Nat) : Prop :=
  ∃ i j, Nat.repeat f i x = Nat.repeat f j y

def Runs (c : Cmd) (f : Nat → Nat) :=
  ∀ a b i p d r t, Eval c (frame a b i p d 0 0 0 r t)
    (frame (f a) b i p d 0 0 0 r t)

variable {c : Cmd} {f : Nat → Nat}

theorem loop3_ok (h : Runs c f) (a b i d r t k : Nat) :
    Eval (.loop 3 c) (frame a b i k d 0 0 0 r t)
      (frame (Nat.repeat f k a) b i 0 d 0 0 0 r t) := by
  have e := transfer 3 c (fun l z => frame (Nat.repeat f z a) b i l d 0 0 0 r t)
    (fun _ _ => rfl) (by intro l z; rw [write3]; exact h _ _ _ _ _ _ _) k 0
  rw [Nat.zero_add] at e
  exact e

theorem loop4_ok (h : Runs c f) (a b i p r t k : Nat) :
    Eval (.loop 4 c) (frame a b i p k 0 0 0 r t)
      (frame (Nat.repeat f k a) b i p 0 0 0 0 r t) := by
  have e := transfer 4 c (fun l z => frame (Nat.repeat f z a) b i p l 0 0 0 r t)
    (fun _ _ => rfl) (by intro l z; rw [write4]; exact h _ _ _ _ _ _ _) k 0
  rw [Nat.zero_add] at e
  exact e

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
  .seq clear89 (.seq (copy 1 0) (.seq (.add 2) (.add 4)))

def compare : Cmd :=
  .seq cmpLoop (.seq (.test 8 .skip (.add 9))
    (.test 9 clear89 mismatch))

theorem mismatch_ok (x m p d r t : Nat) :
    Eval mismatch (frame 0 x m p d 0 0 0 r t)
      (frame x x (m+1) p (d+1) 0 0 0 0 0) := by
  unfold mismatch
  refine .seq (clear89_ok 0 x m p d 0 0 0 r t) ?_
  have dup := duplicate 1 0 (fun l z u => frame z l m p d 0 0 u 0 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write1]; refine .seq .add ?_; rw [write0]; exact add (by rw [write7]; rfl))
    (fun _ _ _ => rfl) (by intro l j z; rw [write7]; exact add (by rw [write1]; rfl)) x
  refine .seq dup ?_
  refine .seq (t:=frame x x (m+1) p d 0 0 0 0 0) ?_ ?_
  · exact add (by rw [write2]; rfl)
  · exact add (by rw [write4]; rfl)

theorem compare_hit (x m p d a : Nat) :
    Eval compare (frame a x m p d 0 0 0 a 0)
      (frame 0 x m p d 0 0 0 0 0) := by
  unfold compare
  refine .seq (cmpLoop_ok a a x m p d 0) ?_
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
