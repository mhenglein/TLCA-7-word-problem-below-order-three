import FrontierResearch.Frame

/-! The code for a nonempty list is a positive number. Its first instruction
counts factors of two. Removing the last odd digit exposes the tail. -/
namespace FrontierResearch.Decoder
open Virtual Registers Frame

def cell (h t : Nat) := 2^h * (2*t+1)

def pairs : Cmd := .loop 5 (.test 8 (.add 8) (.add 7))

def half : Cmd := .seq pairs (move 7 5)

variable {a b i p f w n q r t : Nat}

theorem pairs_ok (hr : r ≤ 1) :
    Eval pairs (frame a b i p f (2*w+r) n q 0 t)
      (frame a b i p f 0 n (q+w) r t) := by
  induction w generalizing q with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl|rfl
    · exact .stop rfl
    · refine .more (t := frame a b i p f 0 n q 1 t) (by exact Nat.zero_lt_succ _) ?_ (.stop rfl)
      rw [write5]
      exact .zero rfl (add (by rw [write8]; rfl))
  | succ w ih =>
    rw [show 2*(w+1)+r = (2*w+r+1)+1 by omega, show q+(w+1) = q+1+w by omega]
    refine .more (t := frame a b i p f (2*w+r+1) n q 1 t) (Nat.zero_lt_succ _) ?_ ?_
    · rw [write5]
      exact .zero rfl (add (by rw [write8]; rfl))
    refine .more (Nat.zero_lt_succ _) ?_ (ih (q:=q+1))
    rw [write5]
    refine .pos (Nat.zero_lt_succ _) ?_
    rw [write8]
    exact add (by rw [write7]; rfl)

theorem half_ok (hr : r ≤ 1) :
    Eval half (frame a b i p f (2*w+r) n 0 0 t)
      (frame a b i p f w n 0 r t) := by
  have e := pairs_ok (a:=a) (b:=b) (i:=i) (p:=p) (f:=f) (n:=n) (t:=t) (q:=0) (w:=w) hr
  rw [Nat.zero_add] at e
  refine .seq e ?_
  simpa only [Nat.zero_add] using (move75 (a:=a) (b:=b) (i:=i) (p:=p) (f:=f)
    (w:=0) (n:=n) (q:=w) (r:=r) (t:=t))

/-- Each even digit schedules another halving. Count the odd one too, so
opcode zero is distinguished from the absent instruction. -/
def scan : Cmd :=
  .loop 9 (.seq (.add 6) (.seq half (.test 8 (.add 9) .skip)))

theorem scan_ok (h : Nat) :
    Eval scan (frame a b i p f (cell h w) n 0 0 1)
      (frame a b i p f w (n+h+1) 0 0 0) := by
  induction h generalizing n with
  | zero =>
    rw [show cell 0 w = 2*w+1 by simp [cell]]
    refine .more (t := frame a b i p f w (n+1) 0 0 0) (Nat.zero_lt_succ _) ?_ (.stop rfl)
    rw [write9]
    refine .seq .add ?_
    rw [write6]
    refine .seq (half_ok (w:=w) (r:=1) (by decide)) (.pos (Nat.zero_lt_succ _) ?_)
    rw [write8]
    exact .skip
  | succ h ih =>
    rw [show cell (h+1) w = 2*cell h w + 0 by
          simp [cell, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm],
        show n+(h+1)+1 = n+1+h+1 by omega]
    refine .more (Nat.zero_lt_succ _) ?_ (ih (n:=n+1))
    rw [write9]
    refine .seq .add ?_
    rw [write6]
    exact .seq (half_ok (w:=cell h w) (r:=0) (by decide)) (.zero rfl (add (by rw [write9]; rfl)))

def peel : Cmd :=
  .test 5 .skip (.seq (.add 5) (.seq (.add 9) scan))

theorem empty :
    Eval peel (frame a b i p f 0 0 0 0 0) (frame a b i p f 0 0 0 0 0) :=
  .zero rfl .skip

theorem peel_ok (h : Nat) :
    Eval peel (frame a b i p f (cell h w) 0 0 0 0)
      (frame a b i p f w (h+1) 0 0 0) := by
  have l : 0 < cell h w := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.zero_lt_succ _)
  refine .pos l ?_
  rw [write5]
  refine .seq .add ?_
  rw [write5]
  change Eval _ (frame a b i p f (cell h w - 1 + 1) 0 0 0 0) _
  rw [Nat.sub_add_cancel l]
  refine .seq .add ?_
  rw [write9]
  change Eval _ (frame a b i p f (cell h w) 0 0 0 1) _
  simpa only [Nat.zero_add] using
    (scan_ok (a:=a) (b:=b) (i:=i) (p:=p) (f:=f) (w:=w) (n:=0) h)

end FrontierResearch.Decoder
