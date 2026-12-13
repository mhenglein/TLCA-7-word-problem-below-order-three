import FrontierResearch.PreludeCode

namespace FrontierResearch.AffineCode
open Virtual Frame Registers PreludeCode

/-! A finite prefix followed by a periodic affine tail.  Registers 5 and 7
are the only scratch registers used by the tail. -/

def output (f slope : Nat → Nat) (cut r : Nat) : Cmd :=
  .seq (adds 0 (f (cut + r))) (.loop 5 (adds 0 (slope r)))

def chunk (f slope : Nat → Nat) (cut : Nat) : Nat → Nat → Cmd
  | 0, _ => .seq (.add 5) (.add 7)
  | k + 1, r => .test 0 (output f slope cut r) (chunk f slope cut k (r + 1))

def periodic (f slope : Nat → Nat) (cut period : Nat) : Cmd :=
  .seq (.add 7) (.loop 7 (chunk f slope cut period 0))

def peel (f slope : Nat → Nat) (cut period : Nat) : Nat → Nat → Cmd
  | 0, _ => periodic f slope cut period
  | k + 1, r => .test 0 (adds 0 (f r)) (peel f slope cut period k (r + 1))

variable {f slope : Nat → Nat} {cut period : Nat}
variable {a b i p d w n q r t : Nat}

theorem adds0 (k : Nat) :
    Eval (adds 0 k) (frame a b i p d w n q r t)
      (frame (a + k) b i p d w n q r t) := by
  exact counted 0 (fun l => frame l b i p d w n q r t)
    (fun l => add (by rw [write0]; rfl)) a k

theorem adds5 (k : Nat) :
    Eval (adds 5 k) (frame a b i p d w n q r t)
      (frame a b i p d (w + k) n q r t) := by
  exact counted 5 (fun l => frame a b i p d l n q r t)
    (fun l => add (by rw [write5]; rfl)) w k

theorem adds7 (k : Nat) :
    Eval (adds 7 k) (frame a b i p d w n q r t)
      (frame a b i p d w n (q + k) r t) := by
  exact counted 7 (fun l => frame a b i p d w n l r t)
    (fun l => add (by rw [write7]; rfl)) q k

theorem loop5_adds0 (k : Nat) :
    Eval (.loop 5 (adds 0 k)) (frame a b i p d w n q r t)
      (frame (a + w * k) b i p d 0 n q r t) := by
  simpa only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] using
    (transfer 5 (adds 0 k)
      (fun l z => frame (a + z * k) b i p d l n q r t)
      (fun _ _ => rfl) (by
        intro l z
        rw [write5]
        have h := adds0 (a := a + z * k) (b := b) (i := i) (p := p)
          (d := d) (w := l) (n := n) (q := q) (r := r) (t := t) k
        simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h)
      w 0)

theorem output_ok (x : Nat) :
    Eval (output f slope cut x)
      (frame 0 b i p d q n 0 r t)
      (frame (f (cut + x) + q * slope x) b i p d 0 n 0 r t) := by
  unfold output
  have h0 := adds0 (a := 0) (b := b) (i := i) (p := p) (d := d)
    (w := q) (n := n) (q := 0) (r := r) (t := t) (f (cut + x))
  have h1 := loop5_adds0 (a := f (cut + x)) (b := b) (i := i) (p := p)
    (d := d) (w := q) (n := n) (q := 0) (r := r) (t := t) (slope x)
  have h0' : Eval (adds 0 (f (cut + x)))
      (frame 0 b i p d q n 0 r t)
      (frame (f (cut + x)) b i p d q n 0 r t) := by
    simpa only [Nat.zero_add] using h0
  have h1' : Eval (.loop 5 (adds 0 (slope x)))
      (frame (f (cut + x)) b i p d q n 0 r t)
      (frame (f (cut + x) + q * slope x) b i p d 0 n 0 r t) := h1
  exact .seq h0' h1'

theorem chunk_success (x k q s : Nat) :
    Eval (chunk f slope cut k s)
      (frame (k + x) b i p d q n 0 r t)
      (frame x b i p d (q + 1) n 1 r t) := by
  induction k generalizing x q s with
  | zero =>
      unfold chunk
      have h5 : Eval (.add 5)
          (frame x b i p d q n 0 r t)
          (frame x b i p d (q + 1) n 0 r t) := by
        exact add (by rw [write5]; rfl)
      have h7 : Eval (.add 7)
          (frame x b i p d (q + 1) n 0 r t)
          (frame x b i p d (q + 1) n 1 r t) := by
        exact add (by rw [write7]; rfl)
      simpa only [Nat.zero_add] using (.seq h5 h7)
  | succ k ih =>
      unfold chunk
      refine .pos (show 0 < k + 1 + x by omega) ?_
      rw [write0]
      change Eval (chunk f slope cut k (s + 1))
        (frame (k + 1 + x - 1) b i p d q n 0 r t)
        (frame x b i p d (q + 1) n 1 r t)
      have hx : k + 1 + x - 1 = k + x := by omega
      rw [hx]
      simpa using (ih (x := x) (q := q) (s := s + 1))

theorem chunk_fail (k s x q : Nat) (hx : x < k) :
    Eval (chunk f slope cut k s)
      (frame x b i p d q n 0 r t)
      (frame (f (cut + (s + x)) + q * slope (s + x)) b i p d 0 n 0 r t) := by
  induction x generalizing k s q with
  | zero =>
      cases k with
      | zero => omega
      | succ k =>
          unfold chunk
          refine .zero rfl ?_
          simpa [Nat.add_zero] using
            (output_ok (f := f) (slope := slope) (cut := cut)
              (b := b) (i := i) (p := p) (d := d) (n := n)
              (q := q) (r := r) (t := t) s)
  | succ x ih =>
      cases k with
      | zero => omega
      | succ k =>
          unfold chunk
          refine .pos (show 0 < x + 1 by omega) ?_
          rw [write0]
          change Eval (chunk f slope cut k (s + 1))
            (frame (x + 1 - 1) b i p d q n 0 r t)
            (frame (f (cut + (s + (x + 1))) + q * slope (s + (x + 1)))
              b i p d 0 n 0 r t)
          have hx' : x + 1 - 1 = x := by omega
          rw [hx']
          have h := ih (k := k) (s := s + 1) (q := q) (by omega)
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem periodic_loop (x q s : Nat) (hr : x < period) :
    Eval (.loop 7 (chunk f slope cut period 0))
      (frame (x + period * q) b i p d s n 1 r t)
      (frame (f (cut + x) + (s + q) * slope x) b i p d 0 n 0 r t) := by
  induction q generalizing x s with
  | zero =>
      refine .more (show 0 < 1 by omega) ?_ (.stop rfl)
      rw [write7]
      change Eval (chunk f slope cut period 0)
        (frame (x + period * 0) b i p d s n 0 r t)
        (frame (f (cut + x) + (s + 0) * slope x) b i p d 0 n 0 r t)
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using
        (chunk_fail (f := f) (slope := slope) (cut := cut)
          (b := b) (i := i) (p := p) (d := d) (n := n)
          (r := r) (t := t) (k := period) (s := 0) (x := x) (q := s) hr)
  | succ q ih =>
      refine .more (t := frame (x + period * q) b i p d (s + 1) n 1 r t)
        (show 0 < 1 by omega) ?_ ?_
      · rw [write7]
        change Eval (chunk f slope cut period 0)
          (frame (x + period * (q + 1)) b i p d s n 0 r t)
          (frame (x + period * q) b i p d (s + 1) n 1 r t)
        have h := chunk_success (f := f) (slope := slope) (cut := cut)
          (b := b) (i := i) (p := p) (d := d) (n := n)
          (r := r) (t := t) (k := period)
          (x := x + period * q) (q := s) (s := 0)
        simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
      · have h := ih (x := x) (s := s + 1) hr
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem periodic_affine (x q : Nat) (hr : x < period) :
    Eval (periodic f slope cut period)
      (frame (x + period * q) b i p d 0 n 0 r t)
      (frame (f (cut + x) + q * slope x) b i p d 0 n 0 r t) := by
  unfold periodic
  have h7 : Eval (.add 7)
      (frame (x + period * q) b i p d 0 n 0 r t)
      (frame (x + period * q) b i p d 0 n 1 r t) := by
    exact add (by rw [write7]; rfl)
  have hl := periodic_loop (f := f) (slope := slope) (cut := cut)
    (period := period) (b := b) (i := i) (p := p) (d := d)
    (n := n) (r := r) (t := t) x q 0 hr
  have hl' : Eval (.loop 7 (chunk f slope cut period 0))
      (frame (x + period * q) b i p d 0 n 1 r t)
      (frame (f (cut + x) + q * slope x) b i p d 0 n 0 r t) := by
    simpa only [Nat.zero_add] using hl
  exact .seq h7 hl'

theorem periodic_ok (hp : 0 < period)
    (h : ∀ r, r < period → ∀ q,
      f (cut + r + period * q) = f (cut + r) + q * slope r)
    (x : Nat) :
    Eval (periodic f slope cut period)
      (frame x b i p d 0 n 0 r t)
      (frame (f (cut + x)) b i p d 0 n 0 r t) := by
  let rem := x % period
  let quo := x / period
  have hrem : rem < period := Nat.mod_lt _ hp
  have hx : rem + period * quo = x := Nat.mod_add_div _ _
  have ev := periodic_affine (f := f) (slope := slope) (cut := cut)
    (period := period) (b := b) (i := i) (p := p) (d := d)
    (n := n) (r := r) (t := t) rem quo hrem
  have ah := h rem hrem quo
  have ah' : f (cut + x) = f (cut + rem) + quo * slope rem := by
    rw [← hx]
    simpa [Nat.add_assoc] using ah
  rw [hx] at ev
  rw [← ah'] at ev
  simpa [rem, quo] using ev

theorem peel_small (k s : Nat) :
    ∀ {x}, x < k →
      Eval (peel f slope cut period k s)
        (frame x b i p d 0 n 0 r t)
        (frame (f (s + x)) b i p d 0 n 0 r t) := by
  induction k generalizing s with
  | zero =>
      intro x hx
      omega
  | succ k ih =>
      intro x hx
      cases x with
      | zero =>
          unfold peel
          exact .zero rfl (by
            simpa [Nat.add_zero] using
              (adds0 (a := 0) (b := b) (i := i) (p := p) (d := d)
                (w := 0) (n := n) (q := 0) (r := r) (t := t) (f s)))
      | succ x =>
          unfold peel
          refine .pos (show 0 < x + 1 by omega) ?_
          rw [write0]
          change Eval (peel f slope cut period k (s + 1))
            (frame (x + 1 - 1) b i p d 0 n 0 r t)
            (frame (f (s + (x + 1))) b i p d 0 n 0 r t)
          have hx' : x + 1 - 1 = x := by omega
          rw [hx']
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (ih (s := s + 1) (x := x) (by omega))

theorem peel_large (hp : 0 < period)
    (h : ∀ r, r < period → ∀ q,
      f (cut + r + period * q) = f (cut + r) + q * slope r)
    (k x s : Nat) (hx : k ≤ x) :
    Eval (peel f slope cut period k s)
      (frame x b i p d 0 n 0 r t)
      (frame (f (cut + (x - k))) b i p d 0 n 0 r t) := by
  induction k generalizing x s with
  | zero =>
      unfold peel
      simpa only [Nat.sub_zero] using
        (periodic_ok (f := f) (slope := slope) (cut := cut)
          (period := period) (b := b) (i := i) (p := p) (d := d)
          (n := n) (r := r) (t := t) hp h x)
  | succ k ih =>
      unfold peel
      refine .pos (show 0 < x by omega) ?_
      rw [write0]
      change Eval (peel f slope cut period k (s + 1))
        (frame (x - 1) b i p d 0 n 0 r t)
        (frame (f (cut + (x - (k + 1)))) b i p d 0 n 0 r t)
      have e := ih (s := s + 1) (x := x - 1) (by omega)
      simpa [Nat.sub_sub, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using e

theorem realize (f slope : Nat → Nat) (cut period : Nat) (hp : 0 < period)
    (h : ∀ r, r < period → ∀ q,
      f (cut + r + period * q) = f (cut + r) + q * slope r) :
    ∃ c : Cmd, ∀ a b i p d r t,
      Eval c (frame a b i p d 0 0 0 r t)
        (frame (f a) b i p d 0 0 0 r t) := by
  refine ⟨peel f slope cut period cut 0, ?_⟩
  intro a b i p d r t
  by_cases ha : a < cut
  · simpa only [Nat.zero_add] using
      (peel_small (f := f) (slope := slope) (cut := cut)
      (period := period) (b := b) (i := i) (p := p) (d := d)
      (n := 0) (r := r) (t := t) cut 0 ha)
  · have hcut : cut ≤ a := Nat.le_of_not_gt ha
    have e := peel_large (f := f) (slope := slope) (cut := cut)
      (period := period) (b := b) (i := i) (p := p) (d := d)
      (n := 0) (r := r) (t := t) hp h cut a 0 hcut
    have eq : cut + (a - cut) = a := Nat.add_sub_of_le hcut
    simpa [eq] using e

end FrontierResearch.AffineCode
