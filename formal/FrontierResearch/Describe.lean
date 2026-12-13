import FrontierResearch.Diagonal

/-! Describe a word by exposing a call without reducing its arguments.
Only the size of each base is bounded. Offsets are unrestricted. -/
namespace FrontierResearch.Describe
open Lambda Head Traces Shift Orbit Tagged Diagonal

structure Arg (k : Nat) where
  base : Input
  count : Nat
  small : base.nodes ≤ k

def Arg.value (a : Arg k) := power a.count (word a.base)
def Arg.raise (a : Arg k) (n : Nat) : Arg k := ⟨a.base, a.count+n, a.small⟩

theorem Arg.raised (a : Arg k) (n) : (a.raise n).value = power n a.value :=
  power_add a.count n _

theorem Arg.inside (a : Arg k) : Inside a.value :=
  Inside.power ⟨a.base,rfl⟩ _

def Args (i) (a : Arg k) (xs : List (Arg k)) :=
  attach (core i a.value) (xs.map Arg.value)

theorem Args.call (i) (a : Arg k) (xs) : Call (Args i a xs) :=
  Runs.call ⟨_,_,_,rfl⟩

structure Spine (k : Nat) where
  index : Nat
  state : Arg k
  extra : List (Arg k)

def Spine.value (c : Spine k) := Args c.index c.state c.extra

def Spine.push (c : Spine k) (arg : Arg k) : Spine k :=
  ⟨c.index, c.state, arg :: c.extra⟩

/-- Expose the saturated prefix, using a smaller stored input if
the head step creates a self-application. No search for a normal form. -/
def expose (x y : Input) (z : Arg k) (hx : x.nodes ≤ k) (hy : y.nodes ≤ k) :
    {c : Spine k // J (.ap (.ap (word x) (word y)) z.value) c.value} := by
  let arg : Arg k := ⟨y,0,hy⟩
  cases x with
  | node a b =>
    rw [Input.nodes] at hx
    let q := expose a b arg (by omega) (by omega)
    exact ⟨q.val.push z,.split q.property (same _)⟩
  | leaf i =>
    have step : J (.ap (.ap (atom i) (word y)) z.value)
        (.ap (.ap (D (word y)) (z.raise i).value) (word y)) := by
      rw [Arg.raised]
      exact .first (unfold_atom i _ _) (same _)
    cases y with
    | leaf j => exact ⟨⟨j,z.raise i,[arg]⟩,step⟩
    | node a b =>
      have h := hy
      rw [Input.nodes] at h
      let q := expose a b arg (by omega) (by omega)
      exact ⟨(q.val.push (z.raise i)).push arg,
        chain step (.split (.split q.property (same _)) (same _))⟩
termination_by sizeOf x + sizeOf y

inductive View (k : Nat) where
  | bare (i : Nat)
  | part (i : Nat) (x : Input) (small : x.nodes ≤ k)
  | full (c : Spine k)

def View.value : View k → W
  | .bare i => atom i
  | .part i x _ => .ap (atom i) (word x)
  | .full c => c.value

def plain (x : Input) : {v : View (x.nodes - 1) // J (word x) v.value} := by
  cases x with
  | leaf i => exact ⟨.bare i,same _⟩
  | node x y =>
    cases x with
    | leaf i => exact ⟨.part i y (by simp [Input.nodes]),same _⟩
    | node a b =>
      let k := (Input.node (.node a b) y).nodes - 1
      let arg : Arg k := ⟨y,0,by simp [k,Input.nodes]⟩
      let q := expose a b arg (by simp [k,Input.nodes]; omega) (by simp [k,Input.nodes]; omega)
      exact ⟨.full q.val,q.property⟩

/-- Starting at a call for Dᵖ(x), take more diagonals by attaching
the old argument once per step. -/
def grow (x : Input) (p : Nat) (c : Spine x.nodes)
    (h : J (power p (word x)) c.value) (n : Nat) :
    {v : View x.nodes // J (power (p+n) (word x)) v.value} :=
  match n with
  | 0 => ⟨.full c,h⟩
  | n+1 =>
    let a : Arg x.nodes := ⟨x,p,Nat.le_refl _⟩
    let v := grow x (p+1) (c.push a) (.split h (same _)) n
    ⟨v.val,by rw [show p + (n+1) = p+1+n by omega]; exact v.property⟩

def raisedView (x : Input) (n : Nat) :
    {v : View x.nodes // J (power (n+1) (word x)) v.value} := by
  cases x with
  | leaf i =>
    cases n with
    | zero => exact ⟨.part i (.leaf i) (Nat.le_refl _),same _⟩
    | succ n =>
      let a : Arg (Input.leaf i).nodes := ⟨.leaf i,1,Nat.le_refl _⟩
      let q := expose (.leaf i) (.leaf i) a (Nat.le_refl _) (Nat.le_refl _)
      rw [show n+1+1 = 2+n by omega]
      exact grow (.leaf i) 2 q.val q.property n
  | node a b =>
    let y := Input.node a b
    let z : Arg y.nodes := ⟨y,0,Nat.le_refl _⟩
    let q := expose a b z (by simp [y,Input.nodes]; omega) (by simp [y,Input.nodes]; omega)
    rw [Nat.add_comm n 1]
    exact grow y 1 q.val q.property n

def limit (x : Input) : Nat → Nat
  | 0 => x.nodes - 1
  | _+1 => x.nodes

def describe (x : Input) (n : Nat) :
    {v : View (limit x n) // J (power n (word x)) v.value} :=
  match n with
  | 0 => plain x
  | n+1 => raisedView x n

theorem descent (x y : Input) (i j : Nat) :
    limit x (i-j) + limit y (j-i) < x.nodes + y.nodes := by
  have a := x.positive
  have b := y.positive
  cases h : i-j <;> cases g : j-i <;> simp only [limit] <;> omega

end FrontierResearch.Describe
