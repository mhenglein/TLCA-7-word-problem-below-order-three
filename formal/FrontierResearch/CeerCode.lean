import FrontierResearch.Budget

/-! One bounded trial and its next stage on a single encoded input.
At the test, registers 3, 4 and 8 hold x, t and the candidate y. -/
namespace FrontierResearch.CeerCode
open Machine Frame Virtual Registers PreludeCode Decoder Numbering Hardness Ceer

/-- A transfer into a fresh register, with the two fields made explicit. -/
theorem shift (i j : Reg) (s : Nat → Nat → Store)
    (get : ∀ l z, s l z i = l)
    (one : ∀ l z, Eval (.add j) (put (s (l+1) z) i l) (s l (z+1))) (n : Nat) :
    Eval (move i j) (s n 0) (s 0 n) := by
  have h := transfer i (.add j) s get one n 0
  rwa [Nat.zero_add] at h

theorem duplicate (i j : Reg) (s : Nat → Nat → Nat → Store)
    (get : ∀ l z, s l z z i = l)
    (one : ∀ l z, Eval (.seq (.add j) (.add 7))
      (put (s (l+1) z z) i l) (s l (z+1) (z+1)))
    (back : ∀ l m z, s z m l 7 = l)
    (undo : ∀ l m z, Eval (.add i) (put (s z m (l+1)) 7 l) (s (z+1) m l)) (n : Nat) :
    Eval (copy i j) (s n 0 0) (s n n 0) := by
  have h := transfer i (.seq (.add j) (.add 7)) (fun l z => s l z z) get one n 0
  rw [Nat.zero_add] at h
  exact .seq h (shift 7 i (fun l z => s z n l) (fun l z => back l n z)
    (fun l z => undo l n z) n)

variable {x y t a b : Nat}

def pairUp : Cmd := .seq Packed.oddCode (.seq (.loop 1 (scale0 2)) Packed.pred0)

theorem pair_ok : Eval pairUp (frame a b 0 x t 0 0 0 y 0)
    (frame (pair b a) 0 0 x t 0 0 0 y 0) := by
  refine .seq (t:=frame (a*2+1) b 0 x t 0 0 0 y 0)
    (.seq (scale0_ok _) (add (by rw [write0]; rfl))) (.seq (loop_scale1 2 b) ?_)
  rw [Nat.mul_comm a 2,Nat.mul_comm _ (2^b)]
  refine .pos (Numbering.pos b a) ?_
  rw [write0]
  exact .skip

def unpack : Cmd := .seq Packed.split (.seq (move 0 3) (move 1 4))

theorem unpack_ok (m : Nat) :
    Eval unpack (single m) (frame 0 0 0 (parts m).2 (parts m).1 0 0 0 0 0) := by
  refine .seq (Packed.split_ok m) (.seq (t:=frame 0 (parts m).1 0 (parts m).2 0 0 0 0 0 0) ?_ ?_)
  · exact shift 0 3 (fun l z => frame l (parts m).1 0 z 0 0 0 0 0 0)
      (fun _ _ => rfl) (by intro l z; rw [write0]; exact add (by rw [write3]; rfl)) _
  · exact shift 1 4 (fun l z => frame 0 l 0 (parts m).2 z 0 0 0 0 0)
      (fun _ _ => rfl) (by intro l z; rw [write1]; exact add (by rw [write4]; rfl)) _

def candidate : Cmd := .seq (copy 4 5) (.seq (.add 5)
  (.seq peel (.seq (clear 5) (.test 6 .skip (move 6 8)))))

theorem candidate_ok (x t : Nat) :
    Eval candidate (frame 0 0 0 x t 0 0 0 0 0)
      (frame 0 0 0 x t 0 0 0 (parts t).1 0) := by
  have h := duplicate 4 5 (fun l z u => frame 0 0 0 x l z 0 u 0 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write4]; refine .seq .add ?_; rw [write5]; exact add (by rw [write7]; rfl))
    (fun _ _ _ => rfl) (by intro l m z; rw [write7]; exact add (by rw [write4]; rfl)) t
  refine .seq h (.seq .add ?_)
  rw [write5]
  change Eval _ (frame 0 0 0 x t (t+1) 0 0 0 0) _
  rw [← restore t]
  refine .seq (peel_ok _) (.seq clear5 (.pos (Nat.zero_lt_succ _) ?_))
  rw [write6]
  exact shift 6 8 (fun l z => frame 0 0 0 x t 0 l 0 z 0)
    (fun _ _ => rfl) (by intro l z; rw [write6]; exact add (by rw [write8]; rfl)) _

def prepare : Cmd := .seq (copy 8 0) (.seq (copy 3 1)
  (.seq pairUp (.seq pow2 (copy 4 9))))

theorem prepare_ok (x t y : Nat) :
    Eval prepare (frame 0 0 0 x t 0 0 0 y 0)
      (Budget.live x t y t (unary (pair x y))) := by
  have a := duplicate 8 0 (fun l z u => frame z 0 0 x t 0 0 u l 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write8]; refine .seq .add ?_; rw [write0]; exact add (by rw [write7]; rfl))
    (fun _ _ _ => rfl) (by intro l m z; rw [write7]; exact add (by rw [write8]; rfl)) y
  have b := duplicate 3 1 (fun l z u => frame y z 0 l t 0 0 u y 0)
    (fun _ _ => rfl) (by
      intro l z
      rw [write3]; refine .seq .add ?_; rw [write1]; exact add (by rw [write7]; rfl))
    (fun _ _ _ => rfl) (by intro l m z; rw [write7]; exact add (by rw [write3]; rfl)) x
  refine .seq a (.seq b (.seq pair_ok (.seq pow2_ok ?_)))
  exact duplicate 4 9 (fun l z u => frame (2^(pair x y)) 0 0 x l 0 0 u y z)
    (fun _ _ => rfl) (by
      intro l z
      rw [write4]; refine .seq .add ?_; rw [write9]; exact add (by rw [write7]; rfl))
    (fun _ _ _ => rfl) (by intro l m z; rw [write7]; exact add (by rw [write4]; rfl)) t

def smaller : Cmd := .loop 3 (.test 8 .skip (.add 0))

theorem smaller_ok (a x y : Nat) :
    Eval smaller (frame a 0 0 x t 0 0 0 y 0)
      (frame (a+min x y) 0 0 0 t 0 0 0 (y-x) 0) := by
  induction x generalizing a y with
  | zero =>
    rw [Nat.zero_min,Nat.add_zero,Nat.sub_zero]
    exact .stop rfl
  | succ x ih =>
    cases y with
    | zero =>
      have h := ih a 0
      rw [show min (x+1) 0 = min x 0 by omega, show 0-(x+1) = 0-x by omega]
      refine .more (Nat.zero_lt_succ _) ?_ h
      rw [write3]
      exact .zero rfl .skip
    | succ y =>
      rw [show a+min (x+1) (y+1) = a+1+min x y by omega,
        show y+1-(x+1) = y-x by omega]
      refine .more (Nat.zero_lt_succ _) ?_ (ih (a+1) y)
      rw [write3]
      refine .pos (Nat.zero_lt_succ _) ?_
      rw [write8]
      exact add (by rw [write0]; rfl)

theorem discard (a t y : Nat) :
    Eval (clear 8) (frame a 0 0 0 t 0 0 0 y 0) (frame a 0 0 0 t 0 0 0 0 0) := by
  refine transfer 8 .skip (fun l _ => frame a 0 0 0 t 0 0 0 l 0) (fun _ _ => rfl) ?_ y 0
  intro l z
  rw [write8]
  exact .skip

def choose : Cmd := .seq (.test 7 (move 3 0) smaller) (clear 8)

theorem choose_ok (p : List Instr) (t x y : Nat) :
    Eval choose (frame 0 0 0 x t 0 0 (accepts p t (unary (pair x y))).toNat y 0)
      (frame (trial p t x y) 0 0 0 t 0 0 0 0 0) := by
  unfold trial
  cases accepts p t (unary (pair x y)) with
  | false =>
    have h := shift 3 0 (fun l z => frame z 0 0 l t 0 0 0 y 0)
      (fun _ _ => rfl) (by intro l z; rw [write3]; exact add (by rw [write0]; rfl)) x
    exact .seq (.zero rfl h) (discard _ _ _)
  | true =>
    have h := smaller_ok (t:=t) 0 x y
    rw [Nat.zero_add] at h
    refine .seq (.pos (Nat.zero_lt_succ _) ?_) (discard _ _ (y-x))
    rw [write7]
    exact h

def finish : Cmd := .seq (move 4 1) (.seq (.add 1) pairUp)

theorem finish_ok (a t : Nat) :
    Eval finish (frame a 0 0 0 t 0 0 0 0 0) (single (pair (t+1) a)) := by
  have h := shift 4 1 (fun l z => frame a z 0 0 l 0 0 0 0 0)
    (fun _ _ => rfl) (by intro l z; rw [write4]; exact add (by rw [write1]; rfl)) t
  refine .seq h (.seq .add ?_)
  rw [write1]
  exact pair_ok

def round (p : List Instr) : Cmd :=
  .seq unpack (.seq candidate (.seq prepare (.seq (Budget.check p) (.seq choose finish))))

theorem round_ok (p : List Instr) (m : Nat) :
    Eval (round p) (single m) (single (advance p m)) :=
  .seq (unpack_ok m) (.seq (candidate_ok _ _) (.seq (prepare_ok _ _ _)
    (.seq (Budget.check_ok p _) (.seq (choose_ok p _ _ _) (finish_ok _ _)))))

theorem computable (p : List Instr) : Computes (advance p) := arithmetic (round_ok p)

end FrontierResearch.CeerCode
