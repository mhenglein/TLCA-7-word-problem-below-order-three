/-! A finite table indexed by a fixed number of low base-six digits.
Only the entries below 6^digits are read. -/
namespace FrontierResearch.Heights

/-- The coefficient is one more than `extra`. The offset is `add - sub`.
Subtraction truncates at zero, after addition. -/
structure Row where
  extra : Nat
  add : Nat
  sub : Nat

def Row.eval (r : Row) (n : Nat) : Nat :=
  (r.extra + 1) * (n / 6) + r.add - r.sub

structure Table where
  digits : Nat
  row : Nat → Row

def Table.step (t : Table) (n : Nat) : Nat :=
  (t.row (n % 6 ^ t.digits)).eval n

def Table.orbit (t : Table) (seed : Nat) : Nat → Nat
  | 0 => seed
  | i+1 => t.step (t.orbit seed i)

end FrontierResearch.Heights
