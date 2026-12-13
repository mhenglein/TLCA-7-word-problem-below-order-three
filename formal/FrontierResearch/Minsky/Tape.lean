import FrontierResearch.Minsky.Trace

/-! The tape is given by two finite windows on an otherwise blank line.
In particular the Turing step makes no reference to counters or codes. -/
namespace FrontierResearch.Minsky

structure Tape where
  left : List Bool
  here : Bool
  right : List Bool
  deriving DecidableEq

/-- Each side starts with the nearest cell. False is blank. -/
def Tape.move (t : Tape) (right write : Bool) : Tape :=
  if right then ⟨write :: t.left, t.right.headD false, t.right.tail⟩
  else ⟨t.left.tail, t.left.headD false, write :: t.right⟩

structure Action (k : Nat) where
  next : Fin k
  right : Bool
  write : Bool
  deriving DecidableEq

structure Row (k : Nat) where
  blank : Option (Action k)
  ink : Option (Action k)
  deriving DecidableEq

structure TM (k : Nat) where
  initial : Fin k
  rows : Vector (Row k) k

structure State (k : Nat) where
  q : Fin k
  tape : Tape
  deriving DecidableEq

variable {k : Nat}

def Row.read (r : Row k) (bit : Bool) := if bit then r.ink else r.blank

def TM.row (T : TM k) (q : Fin k) := T.rows[q.val]

def TM.start (T : TM k) (t : Tape) : State k := ⟨T.initial,t⟩

def Action.apply (a : Action k) (t : Tape) : State k :=
  ⟨a.next,t.move a.right a.write⟩

/-- No transition for this state and scanned symbol means stop. -/
def TM.step (T : TM k) (s : State k) : Option (State k) :=
  ((T.row s.q).read s.tape.here).map (fun a => a.apply s.tape)

def TM.Halts (T : TM k) (s : State k) : Prop := ∃ z, StopsAt T.step s z

def bits : List Bool → Nat
  | [] => 0
  | b :: l => b.toNat + 2 * bits l

def encode (t : Tape) := 2^t.here.toNat * 3^bits t.left * 5^bits t.right

/-- The empty side and every explicit blank beyond the last mark
give the same quotient and remainder. -/
theorem split_bits (l : List Bool) :
    bits l = (l.headD false).toNat + 2 * bits l.tail := by
  cases l <;> rfl

def digit : Nat → Nat → Bool
  | n, 0 => n % 2 == 1
  | n, i+1 => digit (n / 2) i

theorem digit_bits (l : List Bool) (i : Nat) :
    digit (bits l) i = l[i]?.getD false := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons b l => cases b <;> simp [digit,bits,Nat.add_mul_mod_self_left]
  | succ i ih =>
    rw [digit, split_bits, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le (Bool.toNat_le _)), Nat.zero_add, ih]
    cases l <;> rfl

/-- Natural input in §10.4. The first mark to the right follows x blanks. -/
def delimited (x : Nat) : Tape := ⟨[],false,List.replicate x false ++ [true]⟩

theorem bits_delimited (x : Nat) : bits (delimited x).right = 2^x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    simp only [delimited] at *
    rw [List.replicate_succ, List.cons_append, bits, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

/-- A second convention for recognizers. The head precedes x consecutive marks. -/
def unary (x : Nat) : Tape := ⟨[],false,List.replicate x true⟩

theorem bits_unary (x : Nat) : bits (unary x).right = 2^x - 1 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    simp only [unary] at *
    rw [List.replicate_succ, bits, ih, Nat.pow_succ]
    have : 0 < 2^x := Nat.pow_pos (by decide)
    change 1 + 2 * (2^x - 1) = _
    omega

end FrontierResearch.Minsky
