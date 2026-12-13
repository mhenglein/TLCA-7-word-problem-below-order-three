import FrontierResearch.SoleDecide

/-! A finite domain only has to contain the children actually used.
The alternative proof of a diagonal equation need never be a search vertex. -/
namespace FrontierResearch.SoleSiteGraph
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleBound SoleMixedBound
  SoleGraph SoleDecide Shape

structure Domain (A : Body) (d k : Nat) (Q : Shape → Prop) : Prop where
  height : ∀ {s}, Q s → ht s ≤ k
  parts : ∀ {l u}, Q (.fork l u) → Q l ∧ Q u
  fire : ∀ {a u}, a ≠ .x → Q (.fork (.fork .x a) u) →
    Q (sq a) ∧ Q (substShape a u A)
  steps : ∀ {u v i}, Q (.fork R u) → Q (.fork R v) →
    i ≤ bound A d (word A u) (word A v) → Q (iterate A i u)

def Cert (A : Body) (n : Nat) (s t : Shape) :=
  D n (word A s) (word A t) ∨ D n (dup (word A s)) (dup (word A t))

variable {A : Body} {d k n : Nat} {Q : Shape → Prop} {s t a c l m : Shape}
  {test : Test} {ps : Seen} {x y : W}

theorem cert_rank (p : Cert A n s t) : r s = r t := by
  rcases p with p|p
  · exact ranks p
  have e := ranks (s := sq s) (t := sq t) p
  change r (.fork s s) = r (.fork t t) at e
  simpa [r] using e

theorem above (p : l ≠ .x) (q : l ≠ R) : 1 < r l := by
  have h := positive p
  exact Nat.lt_of_not_ge (fun z => q (rank_one h (by omega)))

theorem expose (dom : Domain A d k Q) (p : Q (.fork l a)) (h : 1 < r l)
    (f : SoleProof.Path (word A (.fork l a)) (.ap x y)) :
    ∃ w ∈ choices A l a, Q w.1 ∧ Q w.2 ∧
      SoleProof.Path (word A w.1) x ∧ word A w.2 = y := by
  cases SoleCancel.view (u := word A a) h f with
  | stay j e =>
    refine ⟨(l,a),?_,(dom.parts p).1,(dom.parts p).2,j,e.symm⟩
    cases l with
    | x => exact .head _
    | fork i b => cases i <;> exact .head _
  | fire b e j yEq =>
    subst l
    have z : b ≠ .x := by intro r; subst b; exact (Nat.lt_irrefl 1 h)
    obtain ⟨g,r⟩ := dom.fire z p
    exact ⟨(sq b,substShape b a A),by simp [choices],g,r,j,(word_substShape _ _ _ _).trans yEq.symm⟩

def Works (A : Body) (Q : Shape → Prop) (n : Nat) (test : Test) :=
  ∀ {s t i}, Q s → Q t → i < n → Cert A i s t → test s t = true

theorem direct (dom : Domain A d k Q) (h : FromY A (d+1)) (ok : Works A Q n test)
    (p : Q s) (q : Q t) (e : D n (word A s) (word A t)) :
    clause A d test s t = true := by
  have eq := ranks e
  unfold clause
  split
  · rfl
  rename_i ne
  cases s <;> cases t
  · exact (ne rfl).elim
  · exact (Nat.ne_of_gt (pos _ _) eq.symm).elim
  · exact (Nat.ne_of_gt (pos _ _) eq).elim
  rename_i l a m c
  dsimp only
  split
  · rename_i f
    obtain ⟨rfl,rfl⟩ := f
    simp only [r,if_true] at eq
    have u : 0 < r a := by
      apply Nat.lt_of_not_ge
      intro z
      have w := SoleCancel.tiny (s := a) (t := c) (by omega) (by omega)
      exact ne (by rw [w])
    rcases partials h (use_word _ a) (use_word _ c)
        (by rw [rank_word]; omega) (by rw [rank_word]; omega)
        (closed_word _ _) (closed_word _ _) e with ⟨i,lt,w⟩|⟨i,lt,w⟩
    · exact Bool.or_eq_true_iff.mpr (.inl (ok (dom.parts p).2 (dom.parts q).2 lt (.inl w)))
    · exact Bool.or_eq_true_iff.mpr (.inl (ok (dom.parts p).2 (dom.parts q).2 lt (.inr w)))
  rename_i f
  have pl : l ≠ .x := by
    intro z
    subst l
    exact no_cross h (fun u => f ⟨rfl,u⟩) e
  have pm : m ≠ .x := by
    intro z
    subst m
    exact no_cross h pl (SoleProof.flip e)
  split
  · rename_i g
    obtain ⟨rfl,rfl⟩ := g
    obtain ⟨i,j,x,y,w⟩ := calls h (use_word _ a) (use_word _ c) e
    rw [← iterated,← iterated] at w
    obtain ⟨_,lt,r⟩ := w
    have z : j ≤ bound A d (word A c) (word A a) := by unfold bound at y ⊢; omega
    exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le x),
      List.any_eq_true.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le y),
        ok (dom.steps p q x) (dom.steps q p z) lt (.inl r)⟩⟩
  rename_i nr
  have a1 := positive pl
  have a2 := positive pm
  simp only [r,if_neg (Nat.ne_of_gt a1),if_neg (Nat.ne_of_gt a2)] at eq
  have g := above pl (fun z => nr ⟨z,rank_one a2 (by subst l; exact (Nat.succ.inj eq).symm)⟩)
  have w := above pm (fun z => nr ⟨rank_one a1 (by subst m; exact Nat.succ.inj eq),z⟩)
  obtain ⟨x,y,b,c',i,j,u,_,le,v⟩ := split_at e (deep_word pl _ _) (deep_word pm _ _)
    (use_word _ _) (use_word _ _)
  obtain ⟨i,mi,pi,qi,hi,rfl⟩ := expose dom p g i
  obtain ⟨j,mj,pj,qj,hj,rfl⟩ := expose dom q w j
  obtain ⟨_,lt,r⟩ := lower hi hj u
  exact List.any_eq_true.mpr ⟨_,mi,List.any_eq_true.mpr ⟨_,mj,
    Bool.and_eq_true_iff.mpr ⟨ok pi pj lt (.inl r),ok qi qj le (.inl v)⟩⟩⟩

/-- In the changed-root case the left premise certifies the stripped pair. -/
theorem certified (dom : Domain A d k Q) (h : FromY A (d+1)) (ok : Works A Q n test)
    (p : Q s) (q : Q t) (e : Cert A n s t) : clause A d test s t = true := by
  by_cases z : s = t
  · unfold clause
    rw [if_pos z]
  have eq := cert_rank e
  rcases e with e|e
  · exact direct dom h ok p q e
  have g : 1 < r s := Nat.lt_of_not_ge fun w => z (SoleCancel.tiny w eq)
  rcases SoleCancel.paired h g (by omega : 1 < r t) (use_word _ s) (use_word _ t)
      (by rw [rank_word,rank_word,eq]) e with ⟨⟨_,lt,r⟩,_⟩|⟨a,c,rfl,rfl,⟨_,lt,r⟩,_⟩
  · exact direct dom h (fun a b j => ok a b (Nat.lt_trans j lt)) p q r
  · have w := ok (dom.parts p).2 (dom.parts q).2 lt (.inr r)
    simp [clause,w]

def ClearAt (A : Body) (n : Nat) (ps : Seen) :=
  ∀ {s t i}, (s,t) ∈ ps → i ≤ n → Cert A i s t → False

theorem complete (dom : Domain A d k Q) (h : FromY A (d+1))
    (p : Q s) (q : Q t) (g : ClearAt A n ps) (e : Cert A n s t) :
    visit A d k ps s t = true := by
  induction n using Nat.strongRecOn generalizing s t ps with
  | ind n ih =>
    by_cases short : ∃ i, i < n ∧ Cert A i s t
    · obtain ⟨i,lt,w⟩ := short
      exact ih i lt p q (fun u m => g u (Nat.le_trans m (Nat.le_of_lt lt))) w
    have l := dom.height p
    have r := dom.height q
    have z := lower_height s
    have key : k ≤ limit k := by rw [limit,Nat.mul_succ]; omega
    have f : Fresh k ps s t :=
      ⟨by omega,by omega,fun m => g m (Nat.le_refl _) e⟩
    rw [visit.eq_def,if_neg (fun w => w (cert_rank e)),if_neg (by omega),dif_pos f]
    apply certified dom h _ p q e
    intro u v i a b lt w
    apply ih i lt a b _ w
    intro x₁ y₁ j m le f
    rcases List.mem_cons.mp m with m|m
    · cases m; exact short ⟨_,by omega,f⟩
    · exact g m (by omega) f

end FrontierResearch.SoleSiteGraph
