/-!
Finite calculation in sole-uniform-pair-blocks. Code x-oriented E,T
as 0,1 and y-oriented E,T as 2,3. A large run d*m or d*f of left
choices may be replaced by five left choices for this statistic.
The reduction to these four blocks and the address semantics are
ordinary arguments.
-/
namespace SoleUniformPair

inductive Tree where
  | y
  | block (i : Nat)
  | app (l r : Tree)

open Tree
local infixl:75 " ◇ " => Tree.app

def bracket (a b c d : Tree) : List Tree :=
  [y ◇ (a ◇ (b ◇ (c ◇ d))), y ◇ (a ◇ (b ◇ c ◇ d)),
   y ◇ (a ◇ b ◇ (c ◇ d)), y ◇ (a ◇ (b ◇ c) ◇ d), y ◇ (a ◇ b ◇ c ◇ d),
   y ◇ a ◇ (b ◇ (c ◇ d)), y ◇ a ◇ (b ◇ c ◇ d),
   y ◇ (a ◇ b) ◇ (c ◇ d), y ◇ a ◇ b ◇ (c ◇ d),
   y ◇ (a ◇ (b ◇ c)) ◇ d, y ◇ (a ◇ b ◇ c) ◇ d,
   y ◇ a ◇ (b ◇ c) ◇ d, y ◇ (a ◇ b) ◇ c ◇ d, y ◇ a ◇ b ◇ c ◇ d]

def depth : Tree → Nat
  | app l _ => depth l + 1
  | _ => 0

def has (i : Nat) : Tree → Bool
  | y => false
  | block n => i == n
  | app l r => has i l || has i r

/-- g for ground, q for the second source. At y this number is
    unused. All other nodes are nonstacks on this assignment. -/
def count (d : Nat) (g q : Bool) : Tree → Nat
  | y => 0
  | block i =>
    if i == (if q then 2 else 0) then (if g && d == 1 then 2 else 1)
    else if g && i == (if q then 3 else 1) then 1 else 0
  | app y r => if q then count d g q r + 1 else if g then 1 else 0
  | app _ _ => 0

abbrev Word := List Bool

def left (n : Nat) : Word := List.replicate n false

def enter (d : Nat) (g q : Bool) : Tree → Word
  | y => if q then [] else if g then left 5 else true :: left 5
  | l => true :: left (d * count d g q l)

def inside (d : Nat) (g q : Bool) (i : Nat) : Tree → Word
  | app l r =>
    if has i l then false :: inside d g q i l
    else enter d g q l ++ inside d g q i r
  | _ => []

def addr (t : Tree) (g q : Bool) (i : Nat) : Word :=
  let out := if q then (if g then left 5 else true :: left 5) else []
  out ++ inside (depth t) g q i t

def rights : Word → Nat
  | [] => 0
  | true :: w => rights w + 1
  | false :: w => rights w

def agree (v w : Word) : Bool :=
  let n := min 5 (min v.length w.length)
  v.reverse.take n == w.reverse.take n

def collision (g : Bool) (t : Tree) : Bool :=
  let p := addr t g false 0
  let r := addr t g false 1
  let q := addr t g true 2
  let s := addr t g true 3
  rights p + rights s == rights q + rights r && agree p q && agree r s

def passes (a b c d : Nat) : Bool :=
  (bracket (block a) (block b) (block c) (block d)).all
    fun t => !(collision true t || collision false t)

def six (a b c d : Nat) : Bool :=
  passes a b c d && passes a b d c && passes a c b d &&
  passes a c d b && passes a d b c && passes a d c b

set_option maxHeartbeats 600000 in
theorem firstE : six 0 1 2 3 = true := by decide +kernel

set_option maxHeartbeats 600000 in
theorem firstT : six 1 0 2 3 = true := by decide +kernel

set_option maxHeartbeats 600000 in
theorem secondE : six 2 0 1 3 = true := by decide +kernel

set_option maxHeartbeats 600000 in
theorem secondT : six 3 0 1 2 = true := by decide +kernel

#print axioms firstE
#print axioms firstT
#print axioms secondE
#print axioms secondT

end SoleUniformPair
