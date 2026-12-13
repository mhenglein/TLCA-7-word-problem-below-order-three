import FrontierResearch.ReductionOrbit
import FrontierResearch.Erasure

/-! A necessary condition for expressing a letter with few repeated
variables. A target with no atoms lets us control every head proof,
including probes introduced by extensionality. -/
namespace FrontierResearch.Multiplicity
open Lambda Head Traces TowerProducts

def count (i : Nat) : W → Nat
  | .var j => if i = j then 1 else 0
  | .ap s t => count i s + count i t
  | .one _ | .two _ => 0

def plain : W → Prop
  | .var _ => True
  | .ap s t => plain s ∧ plain t
  | _ => False

def weight (a b : Nat) : Body → Nat
  | .x => a
  | .y => b
  | .fork l r => weight a b l + weight a b r

/-- Every argument is used once or more than k times. -/
def allowed (k : Nat) : W → Prop
  | .var _ => True
  | .one a => a.fill (· + ·) (1 : Nat) = 1 ∨ k < a.fill (· + ·) (1 : Nat)
  | .two b => (weight 1 0 b = 1 ∨ k < weight 1 0 b) ∧
              (weight 0 1 b = 1 ∨ k < weight 0 1 b)
  | .ap s t => allowed k s ∧ allowed k t

variable {k : Nat} {s t : W}

theorem scale {d : Nat} (h : d = 1 ∨ k < d) (n : Nat) (le : d*n ≤ k) : d*n = n := by
  rcases h with e | lt
  · rw [e, Nat.one_mul]
  cases n with
  | zero => rfl
  | succ n => rw [Nat.mul_succ] at le; omega

theorem unary (a : Shape) (hs : allowed k s) (i : Nat) :
    allowed k (a.fill W.ap s) ∧ count i (a.fill W.ap s) = a.fill (· + ·) (1 : Nat) * count i s := by
  induction a with
  | x => exact ⟨hs, (Nat.one_mul _).symm⟩
  | fork l r u v =>
    exact ⟨⟨u.1,v.1⟩, by simp only [Shape.fill,count,u.2,v.2,Nat.add_mul]⟩

theorem binary (b : Body) (hs : allowed k s) (ht : allowed k t) (i : Nat) :
    allowed k (body s t b) ∧ count i (body s t b) =
      weight 1 0 b * count i s + weight 0 1 b * count i t := by
  induction b with
  | x => exact ⟨hs, by simp [body,weight]⟩
  | y => exact ⟨ht, by simp [body,weight]⟩
  | fork l r u v =>
    exact ⟨⟨u.1,v.1⟩, by simp only [body,count,weight,u.2,v.2,Nat.add_mul]; omega⟩

theorem step (m : Move s t) (h : allowed k s) (i : Nat) :
    allowed k t ∧ (count i t ≤ k → count i t = count i s) := by
  induction m with
  | one a x =>
    obtain ⟨ok,e⟩ := unary a h.2 i
    refine ⟨ok, ?_⟩
    rw [e,count, count, Nat.zero_add]
    exact scale h.1 _
  | two b x y =>
    obtain ⟨ok,e⟩ := binary b h.1.2 h.2 i
    refine ⟨ok, ?_⟩
    rw [e,count,count,count,Nat.zero_add]
    intro le
    rw [scale h.1.1.1 (count i x) (by omega),scale h.1.1.2 (count i y) (by omega)]
  | left m ih =>
    obtain ⟨ok,e⟩ := ih h.1
    refine ⟨⟨ok,h.2⟩, ?_⟩
    simp only [count]
    intro le
    rw [e (by omega)]

theorem still (m : Move s t) : ¬ plain s := by
  induction m with
  | one | two => exact fun h => by simp [plain] at h
  | left _ ih => exact fun h => ih h.1

theorem shift (s : W) (i k : Nat) :
    count (i+1) (s.up 0) = count i s ∧
    (allowed k s → allowed k (s.up 0)) ∧ (plain s → plain (s.up 0)) := by
  induction s with
  | var j => simp [W.up,W.map,count,allowed,plain]
  | one | two => exact ⟨rfl,id,id⟩
  | ap l r a b =>
    exact ⟨by rw [up_ap,count,count,a.1,b.1],
      fun h => ⟨a.2.1 h.1,b.2.1 h.2⟩,fun h => ⟨a.2.2 h.1,b.2.2 h.2⟩⟩

theorem small (h : J s t) (a : allowed k s) (b : plain t) (i : Nat)
    (le : count i t ≤ k) : count i t = count i s := by
  induction h generalizing i with
  | var => rfl
  | split _ _ l r =>
    rw [count] at le
    rw [count,count,l a.1 b.1 i (by omega),r a.2 b.2 i (by omega)]
  | first m _ ih =>
    obtain ⟨ok,e⟩ := step m a i
    have f := ih ok b i le
    exact f.trans (e (f ▸ le))
  | second m _ _ => exact (still m b).elim
  | @test s t _ _ ih =>
    have l := shift s i k
    have r := shift t i k
    have e := ih ⟨l.2.1 a, trivial⟩ ⟨r.2.2 b, trivial⟩ (i+1)
    simpa [probe,count,l.1,r.1,le] using e

theorem pure (u : Shape) :
    plain (u.fill W.ap (.var 0)) ∧ count 1 (u.fill W.ap (.var 0)) = 0 := by
  induction u with
  | x => exact ⟨trivial,rfl⟩
  | fork _ _ a b => exact ⟨⟨a.1,b.1⟩,by simp only [Shape.fill,count,a.2,b.2]⟩

def letter (u : Shape) := Mix.binary (.fork (.fork .x .x) (u.fill Body.fork .y))

/-- Even an open left term cannot equal the recursive letter. Rename
all old variables to zero, leaving index one free for counting. -/
theorem open_obstruction (a : allowed 2 s) (u : Shape) :
    ¬ J s (closed (letter u)) := by
  intro eq
  let r := ReadyBound.rename (fun _ => 0)
  have old : allowed 2 (r s) ∧ count 1 (r s) = 0 := by
    clear eq
    induction s with
    | var => exact ⟨trivial,rfl⟩
    | one | two => exact ⟨a,rfl⟩
    | ap x y l g =>
      refine ⟨⟨(l a.1).1,(g a.2).1⟩,?_⟩
      change count 1 (r x) + count 1 (r y) = 0
      rw [(l a.1).2,(g a.2).2]
  have renamed : J (r s) (closed (letter u)) := Erasure.renamed eq (fun _ => 0)
  have h := J.split (J.split renamed (.var 1)) (.var 0)
  have h' := chain h (J.first (.two _ _ _) (same _))
  change J _ (.ap (.ap (.var 1) (.var 1)) (body _ _ (u.fill Body.fork .y))) at h'
  rw [ReductionOrbit.substitute] at h'
  have e := small h' (k:=2) ⟨⟨old.1,trivial⟩,trivial⟩
    ⟨⟨trivial,trivial⟩,(pure u).1⟩ 1 (by simp [count,(pure u).2])
  simp [count,old.2,(pure u).2] at e

theorem obstruction (w : Mix) (a : allowed 2 (closed w)) (u : Shape) :
    ¬ Equal w (letter u) := fun e => open_obstruction a u ((mixed_iff _ _).mp e)

def overTD : Mix → Prop
  | .unary _ => False
  | .binary b => b = reverseBody ∨ b = sevenBody
  | .app l r => overTD l ∧ overTD r

theorem permitted (w : Mix) (h : overTD w) : allowed 2 (closed w) := by
  induction w with
  | unary => exact h.elim
  | binary b =>
    rcases h with rfl | rfl
    · exact ⟨.inl rfl,.inl rfl⟩
    · exact ⟨.inr (by decide),.inr (by decide)⟩
  | app _ _ l r => exact ⟨l h.1,r h.2⟩

theorem no_macro (w : Mix) (h : overTD w) (u : Shape) : ¬ Equal w (letter u) :=
  obstruction _ (permitted w h) u

theorem unrestricted : overTD (.app (.binary sevenBody) (.binary sevenBody)) ∧
    ¬ Equal (.app (.binary sevenBody) (.binary sevenBody)) (letter .x) := by
  have h : overTD (.app (.binary sevenBody) (.binary sevenBody)) :=
    ⟨.inr rfl,.inr rfl⟩
  exact ⟨h,no_macro _ h _⟩

/-- The unary doubler reaches two from a single occurrence. -/
theorem double :
    let s := W.ap (.one (.fork .x .x)) (.var 1)
    count 1 s = 1 ∧ J s (.ap (.var 1) (.var 1)) ∧ ¬ allowed 2 s :=
  ⟨rfl,.first (.one _ _) (same _),fun h => (by
    have e : (2 : Nat) = 1 ∨ 2 < 2 := h.1
    omega)⟩

/-- With erasure, B x (K y) becomes (x x) y when B x z = (x x) (z x).
Neither B nor K uses a parameter twice. -/
theorem erase :
    let b := Body.fork (.fork .x .x) (.fork .y .x)
    let s := W.ap (.ap (.two b) (.var 1)) (.ap (.two .x) (.var 0))
    count 1 s = 1 ∧ weight 1 0 b = 3 ∧ weight 0 1 b = 1 ∧
      J s (.ap (.ap (.var 1) (.var 1)) (.var 0)) :=
  ⟨rfl,rfl,rfl,.first (.two _ _ _) (.split (same _) (.first (.two .x _ _) (.var 0)))⟩

end FrontierResearch.Multiplicity
