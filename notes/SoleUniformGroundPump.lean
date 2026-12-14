/-!
Rank argument and finite choice of an interval in ground-pump §§2–7.
Use equality of classes at the smaller ceiling. Children of newly
activated constants are defined by the larger ceiling. For positive
prefixes repeat the stripped child and keep the count as part of shape.
-/
namespace SoleUniformGroundPump

structure View (α : Type) where
  l : α → α
  r : α → α
  shape : α → α → Prop
  link : Nat → α → α → α → α → Prop
  split : ∀ x y : α, x = y ∨ x ≠ y
  ready : α → Prop
  build : ∀ {x y}, shape x y → ready x → ready y → l x = l y → r x = r y → x = y

variable {α : Type} {V : View α} {n k : Nat} {x y a b : α}

/-- On a synchronized unary path each left-child equality suffices.
    Stop at the two parameters. -/
inductive Route (V : View α) : Nat → α → α → α → α → Prop where
  | nil (x y : α) : Route V 0 x y x y
  | next {k : Nat} {x y a b : α} : V.link (k+1) x y a b → (V.l x = V.l y → x = y) →
      Route V k (V.l x) (V.l y) a b → Route V (k+1) x y a b

/-- At a node the larger system supplies corresponding children.
    Rebuilding in the smaller system requires readiness. -/
inductive Proof (V : View α) : Nat → α → α → Prop where
  | same (x : α) : Proof V 0 x x
  | node {m n t : Nat} {x y : α} : V.shape x y → m < t → n < t →
      Proof V m (V.l x) (V.l y) → Proof V n (V.r x) (V.r y) →
      Proof V t x y
  | path {n k : Nat} {x y a b : α} :
      Route V (k+1) x y a b → Proof V n a b →
      Proof V (n+(k+1)) x y

theorem tail (p : Route V k x y a b) (h : Proof V n a b) :
    Proof V (n+k) x y := by
  cases p with
  | nil => exact h
  | next l f t => exact Proof.path (.next l f t) h

def Below (P : Nat → Prop) (n : Nat) := ∀ m, m < n → P m

def Short (V : View α) (n : Nat) (x y : α) := ∃ m, m < n ∧ Proof V m x y

theorem shorten (e : Route V k x y a b) (h : 0 < k) (p : Proof V n a b) :
    Short V (n+k) (V.l x) (V.l y) ∧ (V.l x = V.l y → x = y) := by
  cases e with
  | nil => exact (Nat.lt_irrefl _ h).elim
  | next _ f t => exact ⟨⟨_,Nat.lt_succ_self _,tail t p⟩,f⟩

theorem children (p : Proof V n x y) (ne : x ≠ y) :
    Short V n (V.l x) (V.l y) ∧
    ((V.l x = V.l y → x = y) ∨ (V.shape x y ∧ Short V n (V.r x) (V.r y))) := by
  cases p with
  | same => exact (ne rfl).elim
  | node h l r p q => exact ⟨⟨_,l,p⟩,.inr ⟨h,_,r,q⟩⟩
  | path e q =>
    obtain ⟨s,f⟩ := shorten e (Nat.succ_pos _) q
    exact ⟨s,.inl f⟩

def iter (g : α → α) : Nat → α → α
  | 0, x => x
  | k+1, x => g (iter g k x)

theorem walk (p : Proof V n x y) (ne : x ≠ y) (k : Nat) :
    Short V n (iter V.l (k+1) x) (iter V.l (k+1) y) := by
  induction k with
  | zero => exact (children p ne).1
  | succ k ih =>
    obtain ⟨m,lt,q⟩ := ih
    rcases V.split (iter V.l (k+1) x) (iter V.l (k+1) y) with same|same
    · have z := Nat.lt_of_le_of_lt (Nat.zero_le m) lt
      refine ⟨0,z,?_⟩
      change Proof V 0 (V.l (iter V.l (k+1) x)) (V.l (iter V.l (k+1) y))
      rw [same]
      exact Proof.same _
    obtain ⟨u,v,r⟩ := (children q same).1
    exact ⟨u,Nat.lt_trans v lt,r⟩

def Retain (V : View α) (small : α → Prop) (n : Nat) :=
  ∀ {x y}, Proof V n x y → small x → small y → x = y

/-- L and M are the conclusions about shifted terms. The ordinary
    proof supplies their rank steps from symbolic presentations.
    saved uses the inclusion (*) at the chosen cut. -/
structure Cut (V : View α) where
  small : α → Prop
  marked : α → Prop
  L : Nat → Prop
  M : Nat → Prop
  liftStep : ∀ n, Below L n → Below (Retain V small) n → L n
  moveStep : ∀ n, Below M n → (∀ m, m ≤ n → L m) → M n
  classify : ∀ {n x y}, Proof V n x y → x ≠ y → small x → small y →
      (V.ready x ∨ marked x) ∧ (V.ready y ∨ marked y)
  different : ∀ {n x y}, Proof V n x y → marked x → marked y → x = y
  saved : ∀ {n x y}, Proof V n x y → M n →
    (marked x → V.ready y → V.ready x) ∧ (marked y → V.ready x → V.ready y)
  descend : ∀ {x}, V.ready x → small (V.l x) ∧ small (V.r x)

variable (C : Cut V)

theorem retainStep (mv : C.M n) (prev : Below (Retain V C.small) n) :
    Retain V C.small n := by
  intro x y p sx sy
  rcases V.split x y with eq|eq
  · exact eq
  have ready : V.ready x ∧ V.ready y := by
    obtain ⟨a,b⟩ := C.classify p eq sx sy
    obtain ⟨u,v⟩ := C.saved p mv
    rcases a with a|a <;> rcases b with b|b
    · exact ⟨a,b⟩
    · exact ⟨a,v b a⟩
    · exact ⟨u a b,b⟩
    exact (eq (C.different p a b)).elim
  obtain ⟨⟨m,lt,left⟩,r⟩ := children p eq
  obtain ⟨lx,rx⟩ := C.descend ready.1
  obtain ⟨ly,ry⟩ := C.descend ready.2
  have l := prev m lt left lx ly
  rcases r with back | ⟨shape,t,le,right⟩
  · exact back l
  exact V.build shape ready.1 ready.2 l (prev t le right rx ry)

theorem transport (n : Nat) : C.L n ∧ C.M n ∧ Retain V C.small n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have prev : Below (Retain V C.small) n := fun m h => (ih m h).2.2
    have l := C.liftStep n (fun m h => (ih m h).1) prev
    have m := C.moveStep n (fun j h => (ih j h).2.1)
      (fun j h => by
        rcases Nat.eq_or_lt_of_le h with e|lt
        · exact e.symm ▸ l
        exact (ih j lt).1)
    exact ⟨l,m,retainStep C m prev⟩

/-- A count with range 0 through w that cannot increase on an
    interval of w+1 edges has two equal consecutive entries. -/
theorem plateau (f : Nat → Nat) (w : Nat) (bound : f 0 ≤ w)
    (mono : ∀ i, i ≤ w → f (i+1) ≤ f i) :
    ∃ i, i ≤ w ∧ f i = f (i+1) := by
  induction w generalizing f with
  | zero =>
    have e := Nat.le_trans (mono 0 (Nat.le_refl _)) bound
    exact ⟨0,Nat.le_refl _,Nat.le_antisymm (Nat.le_trans bound (Nat.zero_le _))
      (Nat.le_trans e (Nat.zero_le _))⟩
  | succ w ih =>
    have le := mono 0 (Nat.zero_le _)
    by_cases h : f 0 = f 1
    · exact ⟨0,Nat.zero_le _,h⟩
    have b := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne le
      (fun e => h e.symm)) bound)
    obtain ⟨i,a,e⟩ := ih (fun j => f (j+1)) b (fun j l => mono (j+1) (Nat.succ_le_succ l))
    exact ⟨i+1,Nat.succ_le_succ a,e⟩

theorem cutoff {holds : Nat → Prop} {h : Nat}
    (step : ∀ j, h ≤ j → holds (j+1) → holds j) {m : Nat} (proof : holds (h+m)) :
    holds h := by
  induction m with
  | zero => exact proof
  | succ m ih => exact ih (step _ (Nat.le_add_right h m) proof)

#print axioms children
#print axioms walk
#print axioms retainStep
#print axioms transport
#print axioms plateau
#print axioms cutoff

end SoleUniformGroundPump
