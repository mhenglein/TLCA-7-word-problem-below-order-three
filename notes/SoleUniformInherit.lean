/-!
Abstract form of the bounded-right-turn argument in
2026-12-14-sole-uniform-inherit.md. No definitions from
the concrete products are assumed by the kernel.
-/
namespace SoleUniformInherit

structure System (α : Type) where
  base : Nat
  rise : Nat
  root : α → Nat → α → Prop
  lit : α → Nat → α → Prop
  zero : α → α → Prop
  turn : α → α → Prop
  suffix : ∀ {x y n v}, zero x y → root y n v → base < n →
    ∃ m, n ≤ m ∧ lit x m v
  one : ∀ {x y n v}, turn x y → lit y n v → base + rise < n →
    ∃ m, n ≤ m + rise ∧ lit x m v

variable {α : Type} {S : System α} {x y r s v : α} {b n : Nat}

/-- A turn includes the zero-cost walk before a right choice.
    Every path ends with a possibly empty zero-cost walk. -/
inductive Path (S : System α) : α → Nat → α → Prop
  | last {x y : α} : S.zero x y → Path S x 0 y
  | next {x t y : α} {b : Nat} : S.turn x t → Path S t b y → Path S x (b+1) y

theorem origin (path : Path S x b y) (label : S.root y n v)
    (high : S.base + b * S.rise < n) :
    ∃ m, n ≤ m + b * S.rise ∧ S.base < m ∧ S.lit x m v := by
  induction path with
  | last tail =>
    rw [Nat.zero_mul, Nat.add_zero] at high
    obtain ⟨m, le, found⟩ := S.suffix tail label high
    rw [Nat.zero_mul]
    exact ⟨m, le, Nat.lt_of_lt_of_le high le, found⟩
  | @next x t y b edge path ih =>
    rw [Nat.succ_mul] at high ⊢
    have bound : S.base + b * S.rise < n :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) high
    obtain ⟨m,lm,_,inside⟩ := ih label bound
    have lower : S.base + S.rise + b * S.rise < m + b * S.rise := by
      rw [Nat.add_assoc, Nat.add_comm S.rise]
      exact Nat.lt_of_lt_of_le high lm
    have above := Nat.lt_of_add_lt_add_right lower
    obtain ⟨k,lk,endLit⟩ := S.one edge inside above
    refine ⟨k,?_,Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le above lk),endLit⟩
    rw [Nat.add_comm (b * S.rise), ← Nat.add_assoc]
    exact Nat.le_trans lm (Nat.add_le_add_right lk _)

/-- Size and the relation on the next stage. -/
structure Classes (α : Type) where
  inside : α → Prop
  rel : α → α → Prop
  size : α → Nat
  back : ∀ {r s}, rel r s → rel s r
  comp : ∀ {r s t}, rel r s → rel s t → rel r t

variable {C : Classes α}

/-- A template on a rigid argument. The transport hypothesis comes from
    a short formal path ending at a later label on that argument, plus
    separation at later stages. It applies even to a non-template match. -/
structure Template (S : System α) (C : Classes α) where
  put : α → α
  respect : ∀ {r s}, C.rel r s → C.rel (put r) (put s)
  stays : ∀ {r}, C.inside r → C.inside (put r)
  locate : ∀ {s m v}, C.inside s → S.lit (put s) m v → S.base < m →
    v = s ∨ (C.inside v ∧ C.size v < C.size s)
  transfer : ∀ {r y}, C.inside r → C.inside y → C.rel (put r) y →
    ∃ b t n v, Path S y b t ∧ S.root t n v ∧ S.base + b * S.rise < n ∧ C.rel r v

variable (X Y : Template S C)

theorem eitherSmaller (hr : C.inside r) (hs : C.inside s)
    (eq : C.rel (X.put r) (Y.put s)) :
    C.rel r s ∨ ∃ v, C.inside v ∧ C.rel r v ∧ C.size v < C.size s := by
  obtain ⟨_,_,_,v,path,root,high,rel⟩ := X.transfer hr (Y.stays hs) eq
  obtain ⟨_,_,gt,lit⟩ := origin path root high
  rcases Y.locate hs lit gt with same | ⟨inside,lt⟩
  · exact .inl (same ▸ rel)
  exact .inr ⟨v,inside,rel,lt⟩

theorem identify (hr : C.inside r) (hs : C.inside s)
    (eq : C.rel (X.put r) (Y.put s)) : C.rel r s := by
  suffices ∀ n u v, C.size u + C.size v = n → C.inside u → C.inside v →
      C.rel (X.put u) (Y.put v) → C.rel u v from this _ r s rfl hr hs eq
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v size hu hv e
    rcases eitherSmaller X Y hu hv e with yes | ⟨w,hw,uw,lt⟩
    · exact yes
    rcases eitherSmaller Y X hv hu (C.back e) with yes | ⟨t,ht,vt,gt⟩
    · exact C.back yes
    have smaller : C.size w + C.size t < n := by
      rw [← size, Nat.add_comm (C.size u)]
      exact Nat.add_lt_add lt gt
    have meet := C.comp (X.respect (C.back uw)) (C.comp e (Y.respect vt))
    exact C.comp (C.comp uw (ih _ smaller w t rfl hw ht meet)) (C.back vt)

theorem noReturn (proper : ∀ {x m v}, C.inside x → S.lit x m v → S.base < m →
    C.inside v ∧ C.size v < C.size x) (hr : C.inside r) :
    ¬ C.rel (X.put r) r := by
  suffices ∀ n u, C.size u = n → C.inside u → ¬ C.rel (X.put u) u from this _ r rfl hr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u size hu eq
    obtain ⟨_,_,_,v,path,root,high,rel⟩ := X.transfer hu hu eq
    obtain ⟨_,_,gt,lit⟩ := origin path root high
    obtain ⟨inside,lt⟩ := proper hu lit gt
    have e := C.comp (X.respect (C.back rel)) (C.comp eq rel)
    exact ih _ (Nat.lt_of_lt_of_eq lt size) v rfl inside e

#print axioms origin
#print axioms eitherSmaller
#print axioms identify
#print axioms noReturn

end SoleUniformInherit
