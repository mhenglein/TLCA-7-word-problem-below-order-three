import FrontierResearch.Search

/-! A trial starts with two copies of the input n and the trial number m.
Seed construction varies, the two independent clocks and comparison do not. -/
namespace FrontierResearch.TimePairs
open Virtual Frame Registers Search CeerCode Decoder PreludeCode Numbering

def ready (n m : Nat) := frame n n m 0 0 0 0 0 0 0
def again (n m : Nat) := frame n n (m+1) 0 1 0 0 0 0 0

def Seeds (cmd : Cmd) (a b : Nat → Nat) :=
  ∀ n m, Eval cmd (ready n m) (frame (2*a n) n m (2*b n) 0 0 0 0 0 0)

def twice (i j : Reg) := Cmd.loop i (adds j 2)

theorem twice50 (n m p k : Nat) :
    Eval (twice 5 0) (frame 0 n m p 0 k 0 0 0 0) (frame (2*k) n m p 0 0 0 0 0 0) := by
  have h := transfer 5 (adds 0 2) (fun l z => frame (2*z) n m p 0 l 0 0 0 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write5,Nat.mul_succ]
      exact counted 0 (fun a => frame a n m p 0 l 0 0 0 0)
        (fun _ => add (by rw [write0]; rfl)) _ _) k 0
  rw [Nat.zero_add] at h
  exact h

def left : Cmd := .seq move05 (twice 5 0)

theorem left_ok (n m : Nat) : Eval left (ready n m) (frame (2*n) n m 0 0 0 0 0 0 0) := by
  refine .seq move05_ok ?_
  rw [Nat.zero_add]
  exact twice50 _ _ _ _

theorem fixed (H : Nat) : Seeds (.seq left (adds 3 (2*H))) id (fun _ => H) := by
  intro n m
  refine .seq (left_ok _ _) ?_
  have h := counted 3 (fun z => frame (2*n) n m z 0 0 0 0 0 0)
    (fun _ => add (by rw [write3]; rfl)) 0 (2*H)
  rw [Nat.zero_add] at h
  exact h

theorem adjacent : Seeds (.seq left (.seq (copy 0 3) (adds 3 2))) id Nat.succ := by
  intro n m
  have h := duplicate 0 3 (fun l z u => frame l n m z 0 0 0 u 0 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write0]; refine .seq .add ?_; rw [write3]; exact add (by rw [write7]; rfl))
    (fun _ _ _ => rfl) (by intro l j z; rw [write7]; exact add (by rw [write0]; rfl)) (2*n)
  refine .seq (left_ok _ _) (.seq h ?_)
  rw [Nat.mul_succ]
  exact counted 3 (fun z => frame (2*n) n m z 0 0 0 0 0 0)
    (fun _ => add (by rw [write3]; rfl)) _ _

def paired : Cmd := .seq move05 (.seq (.add 5) (.seq peel
  (.test 6 .skip (.seq (twice 6 3) (twice 5 0)))))

/-- Put the tail first. The pair comparison is symmetric. -/
theorem both : Seeds paired (fun n => (parts n).2) (fun n => (parts n).1) := by
  intro n m
  refine .seq move05_ok ?_
  rw [Nat.zero_add]
  refine .seq .add ?_
  rw [write5]
  change Eval _ (frame 0 n m 0 0 (n+1) 0 0 0 0) _
  rw [← restore n]
  refine .seq (peel_ok _) (.pos (Nat.zero_lt_succ _) ?_)
  rw [write6]
  have h := transfer 6 (adds 3 2) (fun l z => frame 0 n m (2*z) 0 (parts n).2 l 0 0 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write6,Nat.mul_succ]
      exact counted 3 (fun a => frame 0 n m a 0 (parts n).2 l 0 0 0)
        (fun _ => add (by rw [write3]; rfl)) _ _) (parts n).1 0
  rw [Nat.zero_add] at h
  exact .seq h (twice50 _ _ _ _)

def clocks : Cmd := .seq (copy 2 5) (.seq (.add 5) (.seq peel
  (.test 6 .skip (.seq (move 3 8) (.seq (move 6 3) (move 5 4))))))

theorem clocks_ok (a b n m : Nat) :
    Eval clocks (frame a n m b 0 0 0 0 0 0)
      (frame a n m (parts m).1 (parts m).2 0 0 0 b 0) := by
  have h := duplicate 2 5 (fun l z u => frame a n l b 0 z 0 u 0 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write2]; refine .seq .add ?_; rw [write5]; exact add (by rw [write7]; rfl))
    (fun _ _ _ => rfl) (by intro l j z; rw [write7]; exact add (by rw [write2]; rfl)) m
  refine .seq h (.seq .add ?_)
  rw [write5]
  change Eval _ (frame a n m b 0 (m+1) 0 0 0 0) _
  rw [← restore m]
  refine .seq (peel_ok _) (.pos (Nat.zero_lt_succ _) ?_)
  rw [write6]
  have q := shift 3 8 (fun l z => frame a n m l 0 (parts m).2 (parts m).1 0 z 0)
    (fun _ _ => rfl) (by intro l z; rw [write3]; exact add (by rw [write8]; rfl)) b
  have r := shift 6 3 (fun l z => frame a n m z 0 (parts m).2 l 0 b 0)
    (fun _ _ => rfl) (by intro l z; rw [write6]; exact add (by rw [write3]; rfl)) (parts m).1
  exact .seq q (.seq r (shift 5 4 (fun l z => frame a n m (parts m).1 z l 0 0 b 0)
    (fun _ _ => rfl) (by intro l z; rw [write5]; exact add (by rw [write4]; rfl)) (parts m).2))

def runBoth (c : Cmd) := Cmd.seq (.loop 3 c) (.seq (move 0 9)
  (.seq (move 8 0) (.seq (.loop 4 c) (move 9 8))))

variable {c prep : Cmd} {f a b : Nat → Nat}

theorem run_ok (h : Runs c f) (a b n m i j : Nat) :
    Eval (runBoth c) (frame a n m i j 0 0 0 b 0)
      (frame (Nat.repeat f j b) n m 0 0 0 0 0 (Nat.repeat f i a) 0) := by
  let u := Nat.repeat f i a
  let v := Nat.repeat f j b
  have q := shift 0 9 (fun l z => frame l n m 0 j 0 0 0 b z)
    (fun _ _ => rfl) (by intro l z; rw [write0]; exact add (by rw [write9]; rfl)) u
  have r := shift 8 0 (fun l z => frame z n m 0 j 0 0 0 l u)
    (fun _ _ => rfl) (by intro l z; rw [write8]; exact add (by rw [write0]; rfl)) b
  have s := shift 9 8 (fun l z => frame v n m 0 0 0 0 0 z l)
    (fun _ _ => rfl) (by intro l z; rw [write9]; exact add (by rw [write8]; rfl)) u
  exact .seq (loop3_ok h _ _ _ _ _ _ _) (.seq q (.seq r (.seq (loop4_ok h _ _ _ _ _ _ _) s)))

def trial (prep c : Cmd) := Cmd.seq prep (.seq clocks (.seq (runBoth c) Search.compare))

def hit (f a b : Nat → Nat) (n m : Nat) :=
  Nat.repeat f (parts m).1 (2*a n) = Nat.repeat f (parts m).2 (2*b n)

theorem yes (g : Seeds prep a b) (h : Runs c f) (n m : Nat) (e : hit f a b n m) :
    ∃ z, Eval (trial prep c) (ready n m) z ∧ z 4 = 0 := by
  refine ⟨frame 0 n m 0 0 0 0 0 0 0,
    .seq (g _ _) (.seq (clocks_ok _ _ _ _) (.seq (run_ok h _ _ _ _ _ _) ?_)),rfl⟩
  unfold hit at e
  rw [e]
  exact compare_hit _ _ _ _ _

theorem no (g : Seeds prep a b) (h : Runs c f) (n m : Nat) (e : ¬ hit f a b n m) :
    Eval (trial prep c) (ready n m) (again n m) :=
  .seq (g _ _) (.seq (clocks_ok _ _ _ _) (.seq (run_ok h _ _ _ _ _ _) (compare_miss e)))

theorem complete (f a b : Nat → Nat) (n) :
    (∃ m, hit f a b n m) ↔ Meets f (2*a n) (2*b n) := by
  refine ⟨fun ⟨m,h⟩ => ⟨_,_,h⟩,?_⟩
  rintro ⟨i,j,h⟩
  exact ⟨pair i j,by rwa [hit,parts_pair]⟩

theorem unequal_times : Meets Nat.succ 0 2 ∧ ∀ i, Nat.repeat Nat.succ i 0 ≠ Nat.repeat Nat.succ i 2 := by
  refine ⟨⟨2,0,rfl⟩,?_⟩
  intro i
  induction i with
  | zero => exact by decide
  | succ i ih => exact fun h => ih (Nat.succ.inj h)

end FrontierResearch.TimePairs
