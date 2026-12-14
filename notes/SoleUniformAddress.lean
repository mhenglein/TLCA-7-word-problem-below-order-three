/-!
Address transport, part 2 §3. A word is a list of choices (true for right).
Cost compares the right count, then the total length, equivalently the left
count in the second comparison. A trace abstracts projections from one old
term. The hypotheses on the last hit are supplied by §§1–2.
-/
namespace SoleUniformAddress

abbrev Word := List Bool

def rights : Word → Nat
  | [] => 0
  | true :: w => rights w + 1
  | false :: w => rights w

theorem plus (u v : Word) : rights (u ++ v) = rights u + rights v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a u ih =>
    cases a <;> simp only [List.cons_append, rights, ih] <;> omega

def Cheap (w v : Word) : Prop :=
  rights w < rights v ∨ (rights w = rights v ∧ w.length ≤ v.length)

theorem chain {u v w : Word} (a : Cheap u v) (b : Cheap v w) : Cheap u w := by
  rcases a with h | ⟨e,h⟩ <;> rcases b with k | ⟨f,k⟩
  · exact Or.inl (Nat.lt_trans h k)
  · exact Or.inl (f ▸ h)
  · exact Or.inl (e.symm ▸ k)
  exact Or.inr ⟨e.trans f,Nat.le_trans h k⟩

theorem before {x y : Word} (p : Word) : Cheap (p ++ x) (p ++ y) ↔ Cheap x y := by
  unfold Cheap
  rw [plus, plus, List.length_append, List.length_append]
  constructor
  · rintro (h | ⟨h,e⟩)
    · exact Or.inl (Nat.lt_of_add_lt_add_left h)
    · exact Or.inr ⟨Nat.add_left_cancel h,Nat.le_of_add_le_add_left e⟩
  · rintro (h | ⟨h,e⟩)
    · exact Or.inl (Nat.add_lt_add_left h _)
    · exact Or.inr ⟨congrArg (Nat.add _) h,Nat.add_le_add_left e _⟩

theorem entire {p x : Word} (h : Cheap (p ++ x) x) : p = [] := by
  unfold Cheap at h
  rw [plus, List.length_append] at h
  apply List.eq_nil_of_length_eq_zero
  omega

abbrev Lang := Word → Prop
def Best (L : Lang) (w : Word) := L w ∧ ∀ u, L u → Cheap w u

/-- hit p b means that the projection after p visits the boundary name b.
    false names P and true names Q. The direct languages are on formal starts. -/
structure Trace (D : Bool → Lang) (r : Nat) where
  hit : Word → Bool → Prop
  reaches : Lang
  follow : ∀ {p b w}, hit p b → D b w → reaches (p ++ w)
  clear : ∀ {b p w}, hit [] b → D b (p ++ w) → p ≠ [] → ∀ c, ¬ hit p c
  last : ∀ {w}, reaches w → rights w ≤ r →
    ∃ p v b, w = p ++ v ∧ hit p b ∧ D b v
  unique : ∀ {p b c}, hit p b → hit p c → b = c

variable {D : Bool → Lang} {r : Nat} {T S : Trace D r}
variable {w v p z : Word} {i : Bool}

/-- Transport an actual target word to the other trace. -/
def Agree (T S : Trace D r) := ∀ u, T.reaches u → S.reaches u

theorem followStart (h : T.hit [] i) (d : D i w) : T.reaches w :=
  T.follow h d

/-- When a best word is no more expensive than any direct word from
    either source, a competing trace starts immediately at a minimum. -/
theorem atRoot (h : T.reaches w) (lim : rights w ≤ r)
    (least : ∀ b u, D b u → Cheap w u) :
    ∃ b, T.hit [] b ∧ Best (D b) w := by
  obtain ⟨p,v,b,e,hp,hv⟩ := T.last h lim
  subst w
  have nil := entire (least b v hv)
  subst p
  exact ⟨b,hp,hv,least b⟩

/-- A transported global minimum forces the opposite root to
    admit that whole word as a direct minimum. -/
theorem equalCost {j : Bool} (start : T.hit [] i) (other : S.hit [] j)
    (across : Agree T S) (hw : Best (D i) w) (lim : rights w ≤ r)
    (least : ∀ b u, D b u → Cheap w u) : Best (D j) w := by
  obtain ⟨b,hb,h⟩ := atRoot (across _ (followStart start hw.1)) lim least
  have e := S.unique hb other
  subst b
  exact h

/-- A direct path may be changed after p if the replacement z is
    globally cheapest. A new last hit cannot be strictly after p. -/
theorem replacePath (start : T.hit [] i) (d : D i (p ++ v))
    (a : T.reaches (p ++ z)) (lim : rights (p ++ z) ≤ r)
    (least : ∀ b u, D b u → Cheap z u) :
    D i (p ++ z) := by
  obtain ⟨q,u,b,e,hq,hu⟩ := T.last a lim
  have nil : q = [] := by
    have early : ∃ t, p = q ++ t := by
      rcases List.append_eq_append_iff.mp e with ⟨t,f,g⟩|h
      · rw [g] at least
        have he := entire (least b u hu)
        subst t
        exact ⟨[],by simp [f]⟩
      · obtain ⟨t,f,_⟩ := h
        exact ⟨t,f⟩
    obtain ⟨t,f⟩ := early
    subst p
    cases q with
    | nil => rfl
    | cons c q =>
      rw [List.append_assoc] at d
      exact (T.clear start d (List.cons_ne_nil _ _) b hq).elim
  subst q
  have eq := T.unique hq start
  subst b
  rw [e]
  exact hu


/-- A cover by entire nonempty left translates. For finite nonempty
    languages this is precisely L = H ⋅ M with H finite and no empty prefix. -/
def Cover (L M : Lang) :=
  ∀ w, L w → ∃ p v, p ≠ [] ∧ w = p ++ v ∧ M v ∧ ∀ u, M u → L (p ++ u)

theorem factor (start : T.hit [] false) (other : ¬ S.hit [] false)
    (across : Agree T S) (back : Agree S T)
    (lim : ∀ w, Best (D false) w → rights w ≤ r)
    (long : ∃ x, Best (D false) x) (short : Best (D true) z)
    (lt : ∀ u, D false u →
      rights z < rights u ∨ (rights z = rights u ∧ z.length < u.length)) :
    Cover (Best (D false)) (Best (D true)) := by
  have cheapest : ∀ b u, D b u → Cheap z u := by
    intro b u hu
    cases b with
    | true => exact short.2 u hu
    | false =>
      have f := lt u hu
      rcases f with a | ⟨a,b⟩
      · exact Or.inl a
      · exact Or.inr ⟨a,Nat.le_of_lt b⟩
  have noQ : ¬ S.hit [] true := by
    intro sq
    obtain ⟨x,hx⟩ := long
    have le := cheapest false x hx.1
    have h := lim x hx
    have within : rights z ≤ r := by
      unfold Cheap at le
      omega
    obtain ⟨b,hb,best⟩ := atRoot (back z (followStart sq short.1)) within cheapest
    have e := T.unique hb start
    subst b
    rcases lt z best.1 with h|h
    · exact Nat.lt_irrefl _ h
    · exact Nat.lt_irrefl _ h.2
  intro w hw
  have h := lim w hw
  obtain ⟨p,v,b,e,hp,hv⟩ := S.last (across w (followStart start hw.1)) h
  subst w
  cases b with
  | false =>
    have nil := entire (hw.2 v hv)
    subst p
    exact (other hp).elim
  | true =>
    have ne : p ≠ [] := by
      intro e
      subst p
      exact noQ hp
    have all : ∀ u, Best (D true) u → Best (D false) (p ++ u) := by
      intro u hu
      have lower := (before p).mpr (hu.2 v hv)
      have small : rights (p ++ u) ≤ r := by
        unfold Cheap at lower
        omega
      have cheap : ∀ b x, D b x → Cheap u x :=
        fun b x hx => chain (hu.2 z short.1) (cheapest b x hx)
      have reached := back _ (S.follow hp hu.1)
      exact ⟨replacePath start hw.1 reached small cheap,
        fun x hx => chain lower (hw.2 x hx)⟩
    have eq := (before p).mp (hw.2 _ (all z short).1)
    exact ⟨p,v,ne,rfl,⟨hv,fun u hu => chain eq (short.2 u hu)⟩,all⟩

#print axioms atRoot
#print axioms equalCost
#print axioms replacePath
#print axioms factor

end SoleUniformAddress
