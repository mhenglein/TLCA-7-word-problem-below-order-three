import FrontierResearch.Virtual

/-! A frame names the four simulated fields and six working registers. -/
namespace FrontierResearch.Frame
open Registers Virtual

def frame (a b i p f w n q r t : Nat) : Store := fun j => match j.val with
  | 0 => a
  | 1 => b
  | 2 => i
  | 3 => p
  | 4 => f
  | 5 => w
  | 6 => n
  | 7 => q
  | 8 => r
  | _ => t

theorem ext (s u : Store) (h : s 0 = u 0 ∧
    s 1 = u 1 ∧
    s 2 = u 2 ∧
    s 3 = u 3 ∧
    s 4 = u 4 ∧
    s 5 = u 5 ∧
    s 6 = u 6 ∧
    s 7 = u 7 ∧
    s 8 = u 8 ∧
    s 9 = u 9) : s = u := by
  funext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
    simp only [Fin.ext_iff]
    omega
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

variable {a b i p f w n q r t x : Nat}

@[simp] theorem write0 : put (frame a b i p f w n q r t) 0 x =
    frame x b i p f w n q r t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write1 : put (frame a b i p f w n q r t) 1 x =
    frame a x i p f w n q r t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write2 : put (frame a b i p f w n q r t) 2 x =
    frame a b x p f w n q r t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write3 : put (frame a b i p f w n q r t) 3 x =
    frame a b i x f w n q r t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write4 : put (frame a b i p f w n q r t) 4 x =
    frame a b i p x w n q r t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write5 : put (frame a b i p f w n q r t) 5 x =
    frame a b i p f x n q r t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write6 : put (frame a b i p f w n q r t) 6 x =
    frame a b i p f w x q r t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write7 : put (frame a b i p f w n q r t) 7 x =
    frame a b i p f w n x r t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write8 : put (frame a b i p f w n q r t) 8 x =
    frame a b i p f w n q x t := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem write9 : put (frame a b i p f w n q r t) 9 x =
    frame a b i p f w n q r x := by
  apply ext
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def move (j k : Reg) : Cmd := .loop j (.add k)

def clear (j : Reg) : Cmd := .loop j .skip

def copy (j k : Reg) : Cmd :=
  .seq (.loop j (.seq (.add k) (.add 7))) (move 7 j)


theorem add {s u : Store} {j : Reg} (e : put s j (s j + 1) = u) :
    Eval (.add j) s u := e ▸ Eval.add

/-- Run a loop which transfers units, with an optional second destination. -/
theorem transfer (j : Reg) (c : Cmd) (st : Nat → Nat → Store)
    (get : ∀ n k, st n k j = n)
    (one : ∀ n k, Eval c (put (st (n+1) k) j n) (st n (k+1))) (n k : Nat) :
    Eval (.loop j c) (st n k) (st 0 (k+n)) := by
  induction n generalizing k with
  | zero => exact .stop (get 0 k)
  | succ n ih =>
    refine .more (t := st n (k+1)) (by rw [get]; omega) ?_ ?_
    · rw [get]
      exact one n k
    · rw [show k+(n+1) = k+1+n by omega]
      exact ih (k+1)

theorem move75 : Eval (move 7 5) (frame a b i p f w n q r t)
    (frame a b i p f (w+q) n 0 r t) := by
  refine transfer 7 (.add 5) (fun l z => (frame a b i p f z n l r t)) (fun _ _ => rfl) ?_ q w
  intro l z
  rw [write7]
  exact add (by rw [write5]; rfl)

theorem move72 : Eval (move 7 2) (frame a b i p f w n q r t)
    (frame a b (i+q) p f w n 0 r t) := by
  refine transfer 7 (.add 2) (fun l z => (frame a b z p f w n l r t)) (fun _ _ => rfl) ?_ q i
  intro l z
  rw [write7]
  exact add (by rw [write2]; rfl)

theorem move73 : Eval (move 7 3) (frame a b i p f w n q r t)
    (frame a b i (p+q) f w n 0 r t) := by
  refine transfer 7 (.add 3) (fun l z => (frame a b i z f w n l r t)) (fun _ _ => rfl) ?_ q p
  intro l z
  rw [write7]
  exact add (by rw [write3]; rfl)

theorem move65 : Eval (move 6 5) (frame a b i p f w n q r t)
    (frame a b i p f (w+n) 0 q r t) := by
  refine transfer 6 (.add 5) (fun l z => (frame a b i p f z l q r t)) (fun _ _ => rfl) ?_ n w
  intro l z
  rw [write6]
  exact add (by rw [write5]; rfl)

theorem move52 : Eval (move 5 2) (frame a b i p f w n q r t)
    (frame a b (i+w) p f 0 n q r t) := by
  refine transfer 5 (.add 2) (fun l z => (frame a b z p f l n q r t)) (fun _ _ => rfl) ?_ w i
  intro l z
  rw [write5]
  exact add (by rw [write2]; rfl)

theorem clear2 : Eval (clear 2) (frame a b i p f w n q r t)
    (frame a b 0 p f w n q r t) := by
  refine transfer 2 .skip (fun l _ => (frame a b l p f w n q r t)) (fun _ _ => rfl) ?_ i 0
  intro l z
  rw [write2]
  exact .skip

theorem clear5 : Eval (clear 5) (frame a b i p f w n q r t)
    (frame a b i p f 0 n q r t) := by
  refine transfer 5 .skip (fun l _ => (frame a b i p f l n q r t)) (fun _ _ => rfl) ?_ w 0
  intro l z
  rw [write5]
  exact .skip

theorem clear6 : Eval (clear 6) (frame a b i p f w n q r t)
    (frame a b i p f w 0 q r t) := by
  refine transfer 6 .skip (fun l _ => (frame a b i p f w l q r t)) (fun _ _ => rfl) ?_ n 0
  intro l z
  rw [write6]
  exact .skip

theorem copy35 : Eval (copy 3 5) (frame a b i p f 0 n 0 r t)
    (frame a b i p f p n 0 r t) := by
  have h := transfer 3 (.seq (.add 5) (.add 7)) (fun l z => (frame a b i l f z n z r t)) (fun _ _ => rfl)
    (by
      intro l z
      rw [write3]
      refine .seq .add ?_
      rw [write5]
      exact add (by rw [write7]; rfl)) p 0
  simp only [Nat.zero_add] at h
  refine .seq h ?_
  simpa only [Nat.zero_add] using (move73 (a:=a) (b:=b) (i:=i) (p:=0) (f:=f) (w:=p) (n:=n) (q:=p) (r:=r) (t:=t))

theorem copy24 : Eval (copy 2 4) (frame a b i p 0 w n 0 r t)
    (frame a b i p i w n 0 r t) := by
  have h := transfer 2 (.seq (.add 4) (.add 7)) (fun l z => (frame a b l p z w n z r t)) (fun _ _ => rfl)
    (by
      intro l z
      rw [write2]
      refine .seq .add ?_
      rw [write4]
      exact add (by rw [write7]; rfl)) i 0
  simp only [Nat.zero_add] at h
  refine .seq h ?_
  simpa only [Nat.zero_add] using (move72 (a:=a) (b:=b) (i:=0) (p:=p) (f:=i) (w:=w) (n:=n) (q:=i) (r:=r) (t:=t))

end FrontierResearch.Frame
