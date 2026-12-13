import FrontierResearch.Minsky.Trace

/-! Minsky, pp. 255-257. In the theorem the successor carries a go
address. A nonzero subtraction falls through. A zero branches unchanged.
Use zero-based addresses and a missing instruction for halt. -/
namespace FrontierResearch.Minsky.Book
open Machine

inductive Op where
  | incA (go : Nat)
  | incB (go : Nat)
  | decA (onZero : Nat)
  | decB (onZero : Nat)
  deriving DecidableEq

def step (p : List Op) (x : Config) : Option Config :=
  match p[x.pc]? with
  | none => none
  | some (.incA go) => some ⟨go,x.a+1,x.b⟩
  | some (.incB go) => some ⟨go,x.a,x.b+1⟩
  | some (.decA z) => match x.a with
    | 0 => some ⟨z,0,x.b⟩
    | a+1 => some ⟨x.pc+1,a,x.b⟩
  | some (.decB z) => match x.b with
    | 0 => some ⟨z,x.a,0⟩
    | b+1 => some ⟨x.pc+1,x.a,b⟩

def loc (i : Nat) := 3*i+1

def body (i : Nat) : Instr → Op
  | .incA => .incA (loc (i+1))
  | .incB => .incB (loc (i+1))
  | .decA _ => .decA (loc (i+1))
  | .decB _ => .decB (loc (i+1))

def jump (len : Nat) : Instr → Op
  | .decA q | .decB q => .incA (3 * min q len)
  | _ => .incA 0  -- unreachable after a directed successor

/-- Address 3i precedes the instruction for i. A taken CM2 jump
first adds one to A and lands here to undo that addition, even at exit. -/
def blocks (len : Nat) : Nat → List Instr → List Op
  | _, [] => [.decA 0]
  | i, x :: xs => .decA 0 :: body i x :: jump len x :: blocks len (i+1) xs

def compile (p : List Instr) := blocks p.length 0 p

def place (p : List Instr) (s : Config) : Config := ⟨loc (clip p s.pc),s.a,s.b⟩

theorem length (p : List Instr) : (compile p).length = loc p.length := by
  suffices ∀ i n, (blocks n i p).length = loc p.length from this 0 _
  induction p with
  | nil => intros; rfl
  | cons x xs ih =>
    intro i n
    simp only [blocks,List.length_cons,ih,loc]
    omega

theorem landing (p : List Instr) {j} (h : j ≤ p.length) :
    (compile p)[3*j]? = some (.decA 0) := by
  suffices ∀ i n, (blocks n i p)[3*j]? = some (.decA 0) from this 0 _
  induction p generalizing j with
  | nil =>
    have : j = 0 := Nat.eq_zero_of_le_zero h
    subst j
    intros
    rfl
  | cons x xs ih =>
    intro i n
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.mul_succ]
      exact ih (Nat.le_of_succ_le_succ h) (i+1) n

theorem fetch (p : List Instr) {j x} (h : p[j]? = some x) :
    (compile p)[loc j]? = some (body j x) ∧
    (compile p)[loc j+1]? = some (jump p.length x) := by
  suffices ∀ i n, (blocks n i p)[loc j]? = some (body (i+j) x) ∧
      (blocks n i p)[loc j+1]? = some (jump n x) by
    simpa only [compile,Nat.zero_add] using this 0 p.length
  induction p generalizing j with
  | nil => simp at h
  | cons a xs ih =>
    intro i n
    cases j with
    | zero =>
      cases Option.some.inj h
      exact ⟨rfl,rfl⟩
    | succ j =>
      have e : loc (j+1) = loc j + 3 := by unfold loc; omega
      rw [e, show i+(j+1) = i+1+j by omega]
      exact ih (j:=j) h (i+1) n

theorem restore (p : List Instr) {i a b q : Nat}
    (h : (compile p)[i]? = some (.incA (3 * clip p q))) :
    Travels (step (compile p)) ⟨i,a,b⟩ (place p ⟨q,a,b⟩) := by
  refine Travels.trans (u:=⟨3 * clip p q,a+1,b⟩) (.one ?_) (.one ?_)
  · simp only [step,h]
  · simp only [step,landing p (clip_le p q),place,loc]

theorem live (p : List Instr) (s t : Config) (e : ReductionSource.step p s = some t) :
    Travels (step (compile p)) (place p s) (place p t) := by
  rcases s with ⟨i,a,b⟩
  have lt : i < p.length := by
    apply Nat.lt_of_not_ge
    intro bad
    simp [ReductionSource.step,List.getElem?_eq_none bad] at e
  have now : clip p i = i := Nat.min_eq_left (Nat.le_of_lt lt)
  have fall : clip p (i+1) = i+1 := Nat.min_eq_left lt
  rw [place,now]
  unfold ReductionSource.step at e
  cases h : p[i]? with
  | none => simp [h] at e
  | some x =>
    obtain ⟨m,j⟩ := fetch p h
    simp only [h] at e
    cases x with
    | incA | incB =>
      cases e
      exact .one (by simp [step,m,body,place,fall])
    | decA q =>
      cases a with
      | zero =>
        cases e
        exact .one (by simp [step,m,body,place,fall])
      | succ a =>
        cases e
        exact Travels.trans (u:=⟨loc i+1,a,b⟩) (.one (by simp [step,m,body]))
          (restore p (q:=q) j)
    | decB q =>
      cases b with
      | zero =>
        cases e
        exact .one (by simp [step,m,body,place,fall])
      | succ b =>
        cases e
        exact Travels.trans (u:=⟨loc i+1,a,b⟩) (.one (by simp [step,m,body]))
          (restore p (q:=q) j)

theorem stop (p : List Instr) (s : Config) (e : ReductionSource.step p s = none) :
    step (compile p) (place p s) = none := by
  have h : clip p s.pc = p.length := ReductionSource.missing.mp e
  simp [step,place,h,← length]

theorem result (p : List Instr) (s z : Config) :
    StopsAt (step (compile p)) (place p s) z ↔
      ∃ t, StopsAt (ReductionSource.step p) s t ∧ z = place p t :=
  simulate _ _ (place p) (place p) (live p)
    (fun x h => ⟨⟨0,.nil⟩,stop p x h⟩) s z

end FrontierResearch.Minsky.Book
