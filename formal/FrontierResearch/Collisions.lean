import FrontierResearch.Disjoin
import FrontierResearch.CommonName

/-! No fixed range of names reflects conversion on the larger class of
open words whose ready occurrences stay closed. -/
namespace FrontierResearch.Collisions
open Head WeakOpen ReadyBound Shift Disjoin

def tests (n : Nat) :=
  (List.range (n+1)).flatMap fun j => (List.range j).map fun i => (i, j)

theorem mem_tests : (i,j) ∈ tests n ↔ i < j ∧ j ≤ n := by
  simp only [tests, List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,hj,_,hi,rfl,rfl⟩
    exact ⟨hi,hj⟩
  · rintro ⟨hi,hj⟩
    exact ⟨_,hj,_,hi,rfl,rfl⟩

/-- Fold the disjunction. The empty test is false. -/
def compile : List (Nat × Nat) → W × W
  | [] => (ident, loop)
  | (i,j) :: xs =>
    let (u,v) := compile xs
    (left (.var i) (.var j) u v, right (.var i) (.var j) u v)

theorem empty_bad : ¬ J ident loop :=
  not_ident (P := fun t => t = loop) (by rintro _ rfl; exact ⟨_, loop_move, rfl⟩) rfl

theorem run (xs : List (Nat × Nat)) (ρ : Nat → W) :
    J ((compile xs).1.map ρ) ((compile xs).2.map ρ) ↔
    ∃ i j, (i,j) ∈ xs ∧ J (ρ i) (ρ j) := by
  induction xs with
  | nil => simp only [compile, List.not_mem_nil, false_and, exists_const]; exact iff_false_intro empty_bad
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    let s := (compile xs).1.map ρ
    let t := (compile xs).2.map ρ
    change J (left (ρ a) (ρ b) s t) (right (ρ a) (ρ b) s t) ↔ _
    rw [gate]
    constructor
    · rintro (e | e)
      · exact ⟨a,b,.head _,e⟩
      · obtain ⟨i,j,h,g⟩ := ih.mp e
        exact ⟨i,j,.tail _ h,g⟩
    · rintro ⟨i,j,h,g⟩
      cases h with
      | head => exact .inl g
      | tail _ h => exact .inr (ih.mpr ⟨i,j,h,g⟩)

def pair (n : Nat) := compile (tests n)

theorem substitution (n) (ρ : Nat → W) :
    Lambda.Convert (((pair n).1.map ρ).term) (((pair n).2.map ρ).term) ↔
    ∃ i j, i < j ∧ j ≤ n ∧ Lambda.Convert (ρ i).term (ρ j).term := by
  simp only [← Traces.open_iff, pair, run, mem_tests, and_assoc]

theorem same_var : J (.var i) (.var j) ↔ i = j := by
  constructor
  · intro e
    cases e with
    | var => rfl
    | first m | second m => cases m
    | test r => cases r with | inl h | inr h => cases h
  · rintro rfl; exact .var _

theorem renamed_iff (n) (f : Nat → Nat) :
    J (rename f (pair n).1) (rename f (pair n).2) ↔
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  simp only [rename, pair, run, mem_tests, and_assoc, same_var]

theorem unequal (n) : ¬ J (pair n).1 (pair n).2 := by
  have e (s) : rename id s = s := by
    induction s with
    | var | one | two => rfl
    | ap x y l r => change W.ap (rename id x) (rename id y) = _; rw [l,r]
  intro p
  obtain ⟨i,j,lt,_,eq⟩ := (renamed_iff n id).mp (by rw [e,e]; exact p)
  exact (Nat.ne_of_lt lt) eq

theorem repeat_in (n) (f : Nat → Nat) (small : ∀ i, i ≤ n → f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have nd : ((List.range (n+1)).map f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]
    exact fun e => h ⟨i,j,lt,Nat.le_of_lt_succ hj,e⟩
  have incl : (List.range (n+1)).map f ⊆ List.range n := by
    intro a ha
    obtain ⟨i,k,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (small i (Nat.le_of_lt_succ (List.mem_range.mp k)))
  have bad := nd.length_le_of_subset incl
  simp only [List.length_map, List.length_range] at bad
  exact Nat.not_succ_le_self n bad

/- A recursive generator unrolls one more prefix on every weak step. -/
inductive Prefixes (b : Lambda.Body) : W → Prop where
  | base : Prefixes b (recHead b)
  | push : Prefixes b t → Prefixes b (.ap (.two b) t)

theorem Prefixes.step (a : Prefixes b s) (m : Weak s t) : Prefixes b t := by
  induction a generalizing t with
  | base =>
    cases m with
    | two => exact .push .base
    | left h => cases h with | left e | right e => cases e
    | right h => cases h
  | push _ ih =>
    cases m with
    | left e => cases e
    | right e => exact .push (ih e)

theorem Prefixes.no_stack (a : Prefixes b s) (p : Stack s) : False := by
  induction a with
  | base => cases p
  | push _ ih => cases p with | push _ k => exact ih k

theorem no_terminal_head (b) : ¬ Terminal (recHead b) := by
  have avoid {s t} (p : Path s t) (a : Prefixes b s) (k : Stack t) : False := by
    induction p with
    | refl => exact a.no_stack k
    | step m _ ih => exact ih (a.step m) k
  rintro ⟨_,p,k⟩
  exact avoid p .base k

theorem no_terminal_loop : ¬ Terminal loop := by
  have avoid {s t} (p : Path s t) (e : s = loop) (k : Stack t) : False := by
    induction p with
    | refl => subst_vars; cases k
    | step m _ ih =>
      subst_vars
      cases m with
      | one => exact ih rfl k
      | left h | right h => cases h
  rintro ⟨_,p,k⟩
  exact avoid p rfl k

theorem no_terminal_ident : ¬ Terminal ident := by
  rintro ⟨_,p,k⟩
  cases p with
  | refl => cases k
  | step m => cases m

/-- Only the individual variables need not be closed. -/
def Plain (x : W) := ∀ i, CommonName.Loose i x

theorem Plain.ap (l : Plain x) (r : Plain y) : Plain (.ap x y) :=
  fun i => .fork (l i) (r i)

theorem plain_var (j) : Plain (.var j) := fun _ => .leaf (.var _)
theorem plain_rec (b) : Plain (recHead b) :=
  fun _ => .leaf (.block ⟨⟨trivial,trivial⟩,trivial⟩ (no_terminal_head b))

theorem plain_ident : Plain ident := fun _ => .leaf (.block trivial no_terminal_ident)
theorem plain_loop : Plain loop :=
  fun _ => .leaf (.block ⟨trivial,trivial⟩ no_terminal_loop)

theorem plain_tag (p : Plain x) (q : Plain y) : Plain (tag x y) :=
  ((plain_loop.ap p).ap q).ap plain_ident

theorem plain_call (p : Plain x) (q : Plain y) (r : Plain z) : Plain (call x y z) := by
  have u := (plain_rec leafBody).ap p
  have v := (plain_rec leafBody).ap q
  have w := (plain_rec leafBody).ap r
  have a := w.ap v
  exact (plain_rec outerBody).ap ((a.ap (u.ap u)).ap (a.ap (w.ap w)))

theorem plain_compile (xs) : Plain (compile xs).1 ∧ Plain (compile xs).2 := by
  induction xs with
  | nil => exact ⟨plain_ident, plain_loop⟩
  | cons x _ ih =>
    obtain ⟨i,j⟩ := x
    have a := plain_tag (plain_var i) ih.1
    have b := plain_tag (plain_var j) ih.1
    have c := plain_tag (plain_var i) ih.2
    exact ⟨plain_call a b c, plain_call b a c⟩

def Passive (s : W) :=
  ∀ ⦃t u⦄, Path s t → CommonName.Part u t → Ready u → Uses (fun _ => False) u

theorem Plain.passive (a : Plain s) : Passive s := by
  intro t u p part r
  have uses (i : Nat) : Uses (· = i) u :=
    (CommonName.Target.all
      (CommonName.Target.after (i := i) (k := .loose) (a i) p)) part r
  have both {x} (l : Uses (· = 0) x) (h : Uses (· = 1) x) : Uses (fun _ => False) x := by
    induction x with
    | var => exact Nat.succ_ne_zero 0 (Eq.trans (Eq.symm h) l)
    | one | two => trivial
    | ap _ _ il ir => exact ⟨il l.1 h.1, ir l.2 h.2⟩
  exact both (uses 0) (uses 1)

theorem bounded (n) : Uses (· ≤ n) (pair n).1 ∧ Uses (· ≤ n) (pair n).2 := by
  have ok {a b c} (p : Uses (· ≤ n) a) (q : Uses (· ≤ n) b) (r : Uses (· ≤ n) c) :
      Uses (· ≤ n) (call a b c) := by
    have u : Uses (· ≤ n) (leaf a) := ⟨⟨⟨trivial,trivial⟩,trivial⟩,p⟩
    have v : Uses (· ≤ n) (leaf b) := ⟨⟨⟨trivial,trivial⟩,trivial⟩,q⟩
    have w : Uses (· ≤ n) (leaf c) := ⟨⟨⟨trivial,trivial⟩,trivial⟩,r⟩
    exact ⟨⟨⟨trivial,trivial⟩,trivial⟩, ⟨⟨w,v⟩,u,u⟩, ⟨w,v⟩,w,w⟩
  have mark {i t} (j : i ≤ n) (p : Uses (· ≤ n) t) : Uses (· ≤ n) (tag (.var i) t) :=
    ⟨⟨⟨⟨trivial,trivial⟩,j⟩,p⟩,trivial⟩
  have aux (xs : List (Nat × Nat)) (sub : xs ⊆ tests n) :
      Uses (· ≤ n) (compile xs).1 ∧ Uses (· ≤ n) (compile xs).2 := by
    induction xs with
    | nil => exact ⟨trivial,trivial,trivial⟩
    | cons x _ ih =>
      obtain ⟨i,j⟩ := x
      obtain ⟨lt,le⟩ := mem_tests.mp (sub (.head _))
      have hi := Nat.le_trans (Nat.le_of_lt lt) le
      obtain ⟨u,v⟩ := ih (fun _ h => sub (.tail _ h))
      have a := mark hi u
      have b := mark le u
      have c := mark hi v
      exact ⟨ok a b c, ok b a c⟩
  exact aux _ (fun _ h => h)

/-- A different pair for every proposed bound, with no free names in any
ready subword of any weak reduct. This does not claim reachability from a
closed comparison. -/
theorem no_fixed_range (n : Nat) :
    ∃ s t, Uses (· ≤ n) s ∧ Uses (· ≤ n) t ∧ Passive s ∧ Passive t ∧
      ¬ Lambda.Convert s.term t.term ∧
      ∀ f : Nat → Nat, (∀ i, i ≤ n → f i < n) →
        Lambda.Convert (rename f s).term (rename f t).term := by
  obtain ⟨a,b⟩ := plain_compile (tests n)
  exact ⟨_, _, (bounded n).1, (bounded n).2, a.passive, b.passive,
    fun p => unequal n (Traces.complete p),
    fun f p => ((renamed_iff n f).mpr (repeat_in n f p)).sound⟩

end FrontierResearch.Collisions
