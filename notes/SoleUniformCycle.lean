import FrontierResearch.SolePrefix

/-!
Literal comparison for P x y = x (y (x x)), including open words
and arbitrary divergent arguments. The two constants e and f represent
Ω Ω and Ω (Ω Ω), where Ω = (P P) (P P).
-/
namespace SoleUniformCycle

open FrontierResearch Lambda Head Traces WeakOpen

def arg : Body := .fork .y (.fork .x .x)
def P : W := SolePrefix.letter arg
local infixl:72 " ⨳ " => W.ap
local infix:50 " ≃ " => Head.J

def pow (w : W) : Nat → W
  | 0 => w
  | i+1 => P ⨳ pow w i

def sq (w : W) := w ⨳ w
def om := sq (P ⨳ P)

theorem fire (x y : W) : P ⨳ x ⨳ y ≃ x ⨳ (y ⨳ sq x) :=
  WeakOpen.weak (.two (.fork .x arg) x y)

theorem loop : om ≃ P ⨳ om := fire P (P ⨳ P)

theorem moveOm (v : W) : om ⨳ v ≃ om ⨳ (v ⨳ sq om) :=
  chain (.split loop (same _)) (fire _ _)

/- A table certifies values for a descending list of squares. -/
variable {α : Type} {i : Nat} {x y : W} {read : α → W} {xs : List α}

def attach (read : α → W) (x : W) : List α → W
  | [] => x
  | t :: rest => attach read (x ⨳ read t) rest

theorem attachCongr (h : x ≃ y) (read : α → W) (xs : List α) :
    attach read x xs ≃ attach read y xs := by
  induction xs generalizing x y with
  | nil => exact h
  | cons t xs ih => exact ih (.split h (same _))

inductive Table (read : α → W) (x : W) : Nat → List α → Prop where
  | nil : Table read x 0 []
  | cons {i v xs} : Table read x i xs → sq (pow x i) ≃ read v →
      Table read x (i+1) (v::xs)

theorem peel (tab : Table read x i xs) (y : W) :
    pow x i ⨳ y ≃ x ⨳ attach read y xs := by
  induction tab generalizing y with
  | nil => exact same _
  | @cons i v rest _ h ih =>
    exact chain (fire _ _) (chain (.split (same _) (.split (same _) h)) (ih (y ⨳ read v)))

/-- The three J constructors record the sort of the right input. -/
inductive R where
  | atom (n : Nat)
  | e | f
  | jn (a : R) (i : Nat)
  | jo (a : R)
  | jr (a : R) (p : Nat) (c : R)
  | tag (p : Nat) (a : R)
  deriving DecidableEq

inductive V where
  | n (i : Nat)
  | o
  | val (p : Nat) (a : R)
  deriving DecidableEq

open R V

def rr : R → W
  | atom i => .var i
  | e => sq om
  | f => om ⨳ sq om
  | jn a i => rr a ⨳ pow P i
  | jo a => rr a ⨳ om
  | jr a p c => rr a ⨳ pow (rr c) p
  | tag p a => om ⨳ pow (rr a) p

def rv : V → W
  | n i => pow P i
  | o => om
  | val p a => pow (rr a) p

def app (a : R) : V → R
  | n i => jn a i
  | o => jo a
  | val p c => jr a p c

def up : V → V
  | n i => n (i+1)
  | o => o
  | val p a => val (p+1) a

theorem readApp (a : R) (v : V) : rr (app a v) = rr a ⨳ rv v := by cases v <;> rfl

theorem readUp (v : V) : P ⨳ rv v ≃ rv (up v) := by
  cases v with
  | n | val => exact same _
  | o => exact flip loop

def put (a : R) : List R → R
  | [] => a
  | c :: rest => put (jr a 0 c) rest

def fill (a : R) : List V → R
  | [] => a
  | c :: rest => fill (app a c) rest

theorem readPut (a : R) (ds : List R) : rr (put a ds) = attach rr (rr a) ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons c rest ih => exact ih _

theorem readFill (a : R) (bs : List V) : rr (fill a bs) = attach rv (rr a) bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons c rest ih =>
    change rr (fill (app a c) rest) = attach rv (rr a ⨳ rv c) rest
    rw [ih, readApp]

/- Squares with a rigid base. -/
def nextD (a : R) : List R → R
  | [] => jr a 0 a
  | s :: ds => jr a 0 (put (jr a 0 (put s (s::ds))) ds)

def D (a : R) : Nat → List R
  | 0 => []
  | p+1 => nextD a (D a p) :: D a p

variable {a c : R} {p : Nat} {ds : List R}

theorem nextDReal (h : Table rr (rr a) p ds) : sq (pow (rr a) p) ≃ rr (nextD a ds) := by
  cases h with
  | nil => exact same _
  | @cons k s rest tail ht =>
    have tab : Table rr (rr a) (k+1) (s::rest) := .cons tail ht
    let w := pow (rr a) (k+1)
    have inner : w ⨳ rr s ≃ rr (jr a 0 (put s (s::rest))) := by
      change w ⨳ rr s ≃ rr a ⨳ rr (put s (s::rest))
      rw [readPut]
      exact peel tab _
    change w ⨳ w ≃ rr a ⨳ rr (put (jr a 0 (put s (s::rest))) rest)
    rw [readPut]
    exact chain (peel tab w) (.split (same _) (attachCongr inner rr rest))

theorem dTable (a : R) (p : Nat) : Table rr (rr a) p (D a p) := by
  induction p with
  | zero => exact .nil
  | succ _ ih => exact .cons ih (nextDReal ih)

theorem rightSquare (a c : R) (p : Nat) :
    pow (rr a) p ⨳ rr c ≃ rr (jr a 0 (put c (D a p))) := by
  change _ ≃ rr a ⨳ rr (put c (D a p))
  rw [readPut]
  exact peel (dTable _ _) _


/- Test the entire proposed argument of the stream, using its left spine
   only to recover the unique candidate length. -/
def depth : R → Nat
  | jr a 0 _ => depth a + 1
  | _ => 0

theorem depthPut (a : R) (ds : List R) : depth (put a ds) = depth a + ds.length := by
  induction ds generalizing a with
  | nil => rfl
  | cons c rest ih =>
    change depth (put (jr a 0 c) rest) = depth a + (rest.length + 1)
    rw [ih, depth, Nat.add_assoc, Nat.add_comm 1]

theorem lengthD (a : R) (p : Nat) : (D a p).length = p := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg Nat.succ ih

def trim : R → R
  | e => f
  | f => e
  | jr a 0 c =>
    let k := depth c
    if c = put e (D a k) then
      if k = 0 then trim a else tag k a
    else tag 0 (jr a 0 c)
  | t => tag 0 t

theorem trimLaw (a : R) (p : Nat) :
    trim (jr a 0 (put e (D a p))) = if p = 0 then trim a else tag p a := by
  have h : depth (put e (D a p)) = p := by
    rw [depthPut, lengthD]
    exact Nat.zero_add p
  simp only [trim, h, if_true]

theorem trimReal (a : R) : om ⨳ rr a ≃ rr (trim a) := by
  induction a with
  | atom | e | jn | jo | tag => exact same _
  | f => exact flip (moveOm om)
  | jr a p c ih _ =>
    cases p with
    | succ => exact same _
    | zero =>
      by_cases h : c = put e (D a (depth c))
      · generalize hk : depth c = k at h
        clear hk
        subst c
        rw [trimLaw]
        have front := J.split (same om) (flip (rightSquare a e k))
        have back := flip (moveOm (pow (rr a) k))
        cases k with
        | zero => exact chain front (chain back ih)
        | succ => exact chain front back
      · simp only [trim, h, if_false]
        exact same _


/- Only the initial stack in a right fold needs a table. The later
   operators are nonstacks. This keeps the square definitions acyclic. -/
abbrev DB := Nat → List V
variable {db : DB} {v z : V}

def Free : V → Prop
  | n _ => False
  | _ => True

def Ready (db : DB) : V → Prop
  | n i => Table rv P i (db i)
  | _ => True

theorem readyOfFree (h : Free v) : Ready db v := by
  cases v with
  | n => exact False.elim h
  | o | val => exact True.intro

def act (db : DB) : V → R → V
  | n i, c => val 1 (fill c (db i))
  | o, c => val 0 (trim c)
  | val p a, c => val 0 (jr a 0 (put c (D a p)))

def walk (db : DB) (v : V) : List R → V
  | [] => v
  | c :: rest => walk db (act db v c) rest

def ord (db : DB) (p : Nat) (a : R) (v : V) : R := app a (walk db v (D a p))

theorem walkRigid (db : DB) (a : R) (ds : List R) :
    walk db (val 0 a) ds = val 0 (put a ds) := by
  induction ds generalizing a with
  | nil => rfl
  | cons c rest ih => exact ih _

theorem ordSquare (db : DB) (a : R) (p : Nat) :
    ord db p a (val p a) = nextD a (D a p) := by
  cases p with
  | zero => rfl
  | succ p => rw [ord, D, walk, act, walkRigid]; rfl

theorem actReal (h : Ready db v) (c : R) : rv v ⨳ rr c ≃ rv (act db v c) := by
  cases v with
  | n i =>
    change pow P i ⨳ rr c ≃ P ⨳ rr (fill c (db i))
    rw [readFill]
    exact peel h _
  | o => exact trimReal c
  | val p a => exact rightSquare a c p

theorem walkReal (h : Ready db v) (ds : List R) :
    attach rr (rv v) ds ≃ rv (walk db v ds) := by
  induction ds generalizing v with
  | nil => exact same _
  | cons c rest ih =>
    have hr : Ready db (act db v c) := by cases v <;> exact True.intro
    exact chain (attachCongr (actReal h c) rr rest) (ih hr)

theorem ordReal (h : Ready db v) (p : Nat) (a : R) :
    rv (val p a) ⨳ rv v ≃ rr (ord db p a v) := by
  rw [ord, readApp]
  exact chain (peel (dTable a p) _) (.split (same _) (walkReal h _))


def stream (db : DB) : V → R
  | n i => tag 1 (fill e (db i))
  | o => e
  | val 0 a => trim a
  | val (p+1) a => tag (p+1) a

theorem streamReal (h : Ready db v) : om ⨳ rv v ≃ rr (stream db v) := by
  cases v with
  | n i =>
    change om ⨳ pow P i ≃ om ⨳ (P ⨳ rr (fill e (db i)))
    rw [readFill]
    exact chain (moveOm _) (.split (same _) (peel h _))
  | o => exact same _
  | val p a =>
    cases p with
    | zero => exact trimReal a
    | succ => exact same _

/-- Application of a nonstack always yields a rigid value. -/
def nst (db : DB) : V → V → R
  | o, v => stream db v
  | val p a, v => ord db p a v
  | n _, _ => e  -- excluded by Free

def square : V → R
  | val p a => nextD a (D a p)
  | _ => e

theorem nstReal (h : Free v) (g : Ready db z) : rv v ⨳ rv z ≃ rr (nst db v z) := by
  cases v with
  | n => exact False.elim h
  | o => exact streamReal g
  | val p a => exact ordReal g p a

theorem nstSquare (db : DB) (v : V) : nst db v v = square v := by
  cases v with
  | n | o => rfl
  | val p a => exact ordSquare db a p

theorem squareReal (h : Free v) : sq (rv v) ≃ rr (square v) := by
  cases v with
  | n => exact False.elim h
  | o => exact same _
  | val p a => exact nextDReal (dTable a p)

/- Descending lists of stack squares. Only n₁ can appear as a stack
   operand while building the next entry. -/
def seed : DB := fun _ => [n 1]

def nextG : List V → V
  | [] => n 1
  | [_] => o
  | u :: v :: rest =>
    let r := fill (square u) (v :: rest)
    val 1 (fill (app r (act seed v (jr r 0 r))) rest)

def B : Nat → List V
  | 0 => []
  | i+1 => nextG (B i) :: B i

theorem nextFree (i : Nat) : Free (nextG (B (i+1))) := by
  cases i <;> exact True.intro

theorem nextReady (i : Nat) : Ready seed (nextG (B i)) := by
  cases i with
  | zero => exact Table.cons .nil (same _)
  | succ i => exact readyOfFree (nextFree i)

theorem nextGReal (h : Table rv P i (B i)) : sq (pow P i) ≃ rv (nextG (B i)) := by
  match i with
  | 0 | 1 => exact same _
  | i+2 =>
    let u := nextG (B (i+1))
    let v := nextG (B i)
    let r := fill (square u) (v :: B i)
    let w := pow P (i+2)
    have inner : w ⨳ rv u ≃ rv (val 1 r) := by
      change w ⨳ rv u ≃ P ⨳ rr (fill (square u) (v :: B i))
      rw [readFill]
      exact chain (peel h _) (.split (same _)
        (attachCongr (squareReal (nextFree i)) rv (v :: B i)))
    have mid : w ⨳ rv u ⨳ rv v ≃ rr (app r (act seed v (jr r 0 r))) :=
      chain (.split inner (same _)) (ordReal (nextReady i) 1 r)
    change w ⨳ w ≃ P ⨳ rr (fill (app r (act seed v (jr r 0 r))) (B i))
    rw [readFill]
    exact chain (peel h w) (.split (same _) (attachCongr mid rv (B i)))

theorem bTable (i : Nat) : Table rv P i (B i) := by
  induction i with
  | zero => exact .nil
  | succ i ih => exact .cons ih (nextGReal ih)

theorem ready (v : V) : Ready B v := by
  cases v with
  | n i => exact bTable i
  | o | val => exact True.intro


/- Applying a stack to a nonstack, then to another stack. -/
def stackNS : Nat → V → V
  | 0, v => up v
  | i+1, v => val 1 (fill (nst B v (nextG (B i))) (B i))

def high (i j : Nat) : V :=
  let u := nextG (B (i+1))
  let v := nextG (B i)
  val 1 (fill (nst B (stackNS j u) v) (B i))

def stk : Nat → V → V
  | i, o => stackNS i o
  | i, val p a => stackNS i (val p a)
  | 0, n j => n (j+1)
  | 1, n 0 => n 3
  | 1, n 1 => o
  | 1, n (j+2) => up (high j 1)
  | i+2, n j => high i j

def mul : V → V → V
  | n i, v => stk i v
  | o, v => val 0 (stream B v)
  | val p a, v => val 0 (ord B p a v)

theorem stackNSFree (h : Free v) (i : Nat) : Free (stackNS i v) := by
  cases i with
  | zero =>
    cases v with
    | n => exact False.elim h
    | o | val => exact True.intro
  | succ => exact True.intro

theorem stackNSReal (h : Free v) (i : Nat) : pow P i ⨳ rv v ≃ rv (stackNS i v) := by
  cases i with
  | zero => exact readUp v
  | succ i =>
    change pow P (i+1) ⨳ rv v ≃ P ⨳ rr (fill (nst B v (nextG (B i))) (B i))
    rw [readFill]
    exact chain (peel (bTable _) _) (.split (same _)
      (attachCongr (nstReal h (ready _)) rv (B i)))

theorem highReal (i j : Nat) : pow P (i+2) ⨳ pow P j ≃ rv (high i j) := by
  let u := nextG (B (i+1))
  let v := nextG (B i)
  have mid : pow P j ⨳ rv u ⨳ rv v ≃ rr (nst B (stackNS j u) v) :=
    chain (.split (stackNSReal (nextFree i) j) (same _))
      (nstReal (stackNSFree (nextFree i) j) (ready _))
  change _ ≃ P ⨳ rr (fill (nst B (stackNS j u) v) (B i))
  rw [readFill]
  exact chain (peel (bTable _) _) (.split (same _) (attachCongr mid rv (B i)))

theorem stkReal (i : Nat) (v : V) : pow P i ⨳ rv v ≃ rv (stk i v) := by
  match i, v with
  | 0, n j => exact readUp (n j)
  | 1, n 0 => exact fire P P
  | 1, n 1 => exact same _
  | 1, n (j+2) =>
    exact chain (fire P _) (chain (.split (same _) (highReal j 1)) (readUp _))
  | i+2, n j => exact highReal i j
  | i, o => exact stackNSReal (v := o) True.intro i
  | i, val p a => exact stackNSReal (v := val p a) True.intro i

theorem mulReal (v z : V) : rv v ⨳ rv z ≃ rv (mul v z) := by
  cases v with
  | n i => exact stkReal i z
  | o => exact streamReal (ready z)
  | val p a => exact ordReal (ready z) p a


/- Literal laws of the finite computations. -/
theorem nstMul (h : Free v) (z : V) : mul v z = val 0 (nst B v z) := by
  cases v with
  | n => exact False.elim h
  | o | val => rfl

theorem stackMul (h : Free v) (i : Nat) : mul (n i) v = stackNS i v := by
  cases v with
  | n => exact False.elim h
  | o | val => rfl

theorem rigidMul (a : R) (v : V) : mul (val 0 a) v = val 0 (app a v) := rfl

theorem mulAct (v : V) (c : R) : mul v (val 0 c) = act B v c := by
  cases v with
  | o => rfl
  | n i => cases i <;> rfl
  | val p a => rw [mul, ord, walkRigid]; rfl

theorem seedAct (i : Nat) (c : R) :
    act B (nextG (B i)) c = act seed (nextG (B i)) c := by
  match i with
  | 0 | 1 | _+2 => rfl

theorem stackSquare (i : Nat) : mul (n i) (n i) = nextG (B i) := by
  match i with
  | 0 | 1 => rfl
  | i+2 =>
    let u := nextG (B (i+1))
    let v := nextG (B i)
    let r := fill (square u) (v :: B i)
    have eq : stackNS (i+2) u = val 1 r := by
      change val 1 (fill (nst B u u) (v :: B i)) = val 1 r
      rw [nstSquare]
    change val 1 (fill (nst B (stackNS (i+2) u) v) (B i)) =
      val 1 (fill (app r (act seed v (jr r 0 r))) (B i))
    rw [eq]
    change val 1 (fill (app r (act B (nextG (B i)) (jr r 0 r))) (B i)) = _
    rw [seedAct]

def star (v : V) : List V → V
  | [] => v
  | t :: ts => star (mul v t) ts

theorem starRigid (a : R) (bs : List V) : star (val 0 a) bs = val 0 (fill a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons c rest ih => exact ih _


theorem stackLaw (i : Nat) (v : V) : mul (n i) v = up (star v (B i)) := by
  match i, v with
  | 0, v => cases v <;> rfl
  | 1, n 0 | 1, n 1 | 1, n (_+2) => rfl
  | i+2, n j =>
    change high i j = up (star (mul (mul (n j) (nextG (B (i+1)))) (nextG (B i))) (B i))
    rw [stackMul (nextFree i), nstMul (stackNSFree (nextFree i) j), starRigid]
    rfl
  | i+1, o =>
    rw [B, star, nstMul (v := o) True.intro, starRigid]
    rfl
  | i+1, val p a =>
    rw [B, star, nstMul (v := val p a) True.intro, starRigid]
    rfl

theorem streamLaw (v : V) : stream B v = stream B (mul v (val 0 e)) := by
  rw [mulAct]
  cases v with
  | n | o => rfl
  | val p a =>
    change stream B (val p a) = trim (jr a 0 (put e (D a p)))
    rw [trimLaw]
    cases p <;> rfl

theorem prefixMul (v : V) : mul (n 0) v = up v := stackLaw 0 v

theorem contract (v z : V) : mul (up v) z = mul v (mul z (mul v v)) := by
  cases v with
  | n i =>
    change mul (n (i+1)) z = _
    rw [stackSquare, stackLaw, stackLaw, B, star]
  | o => exact congrArg (val 0) (streamLaw z)
  | val p a =>
    change val 0 (app a (walk B z (D a (p+1)))) =
      val 0 (app a (walk B (mul z (val 0 (ord B p a (val p a)))) (D a p)))
    rw [ordSquare, mulAct, D, walk]

/- Connection with the original word problem. No normalization hypothesis. -/
def eval : W → V
  | .var i => val 0 (atom i)
  | .one _ | .two _ => n 0
  | .ap s t => mul (eval s) (eval t)

abbrev Uses := SolePrefix.Uses arg

variable {s t : W}

theorem real (h : Uses s) : s ≃ rv (eval s) := by
  induction s with
  | var => exact same _
  | one => exact False.elim h
  | two b =>
    have hb : b = .fork .x arg := h
    subst b
    exact same _
  | ap _ _ f g => exact chain (.split (f h.1) (g h.2)) (mulReal _ _)

theorem preserves (m : Weak s t) (h : Uses s) : eval s = eval t := by
  induction m with
  | one => exact h.1.elim
  | two b x y =>
    have hb : b = .fork .x arg := h.1.1
    subst b
    change mul (mul (n 0) (eval x)) (eval y) =
      mul (eval x) (mul (eval y) (mul (eval x) (eval x)))
    rw [prefixMul, contract]
  | left _ ih => exact congrArg (fun a => mul a _) (ih h.1)
  | right _ ih => exact congrArg (fun a => mul _ a) (ih h.2)

theorem pathEq (w : Path s t) (h : Uses s) : eval s = eval t := by
  induction w with
  | refl => rfl
  | step m _ ih => exact (preserves m h).trans (ih (SolePrefix.allowed m h))

theorem criterion (hs : Uses s) (ht : Uses t) :
    Convert s.term t.term ↔ eval s = eval t := by
  constructor
  · intro h
    obtain ⟨_,p,q⟩ := (SolePrefix.criterion (s := s) (t := t) (d := 0) (.more .here) hs ht).mp h
    exact (pathEq p hs).trans (pathEq q ht).symm
  · intro e
    have step := real hs
    rw [e] at step
    exact (chain step (flip (real ht))).sound


def compareWords (s t : W) : Bool := decide (eval s = eval t)

theorem correct (hs : Uses s) (ht : Uses t) :
    compareWords s t = true ↔ Convert s.term t.term :=
  decide_eq_true_iff.trans (criterion hs ht).symm

theorem usesOm : Uses om := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem separate : ¬ Convert (om ⨳ om).term (om ⨳ (om ⨳ om)).term := by
  have h := usesOm
  intro c
  have bad : e = f := V.val.inj ((criterion
    (s := om ⨳ om) (t := om ⨳ (om ⨳ om)) ⟨h,h⟩ ⟨h,h,h⟩).mp c) |>.2
  cases bad

theorem returnAfterTwo :
    Convert (om ⨳ om).term (om ⨳ (om ⨳ (om ⨳ om))).term :=
  (criterion (s := om ⨳ om) (t := om ⨳ (om ⨳ (om ⨳ om)))
    ⟨usesOm,usesOm⟩ ⟨usesOm,usesOm,usesOm,usesOm⟩).mpr rfl

#print axioms mulReal
#print axioms contract
#print axioms criterion
#print axioms correct
#print axioms separate
#print axioms returnAfterTwo
end SoleUniformCycle
