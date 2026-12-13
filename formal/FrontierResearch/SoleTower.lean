import FrontierResearch.SoleGraph

/-! The update (y (y^m x)) y. At a bare final argument it adds m
prefixes to the stored input. Two such steps need never be taken
together, even in a proof that must decrease cost. -/
namespace FrontierResearch.SoleTower
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleBound SoleMixedBound SoleGraph Shape

def nest : Nat → Body
  | 0 => .x
  | m+1 => .fork .y (nest m)

def updateAt (m : Nat) : Body := .fork (.fork .y (nest m)) .y

abbrev pref (a : Shape) := Shape.fork .x a
abbrev tip (a : Shape) := Shape.fork (pref a) .x
abbrev chainAt (m : Nat) (a u : Shape) := substShape a u (nest m)
abbrev growAt (m : Nat) (a u : Shape) := substShape a u (updateAt m)

variable {m n i : Nat} {s t a c u : Shape}

theorem path (m : Nat) : FromY (updateAt m) (1+1) := .more (.more .here)

theorem step (m a u) : chainAt (m+1) a u = .fork u (chainAt m a u) := rfl

theorem chain_rank (m a) : r (chainAt m a .x) = r a + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [step,r,r,if_pos rfl,ih]; omega

theorem tip_rank (a) : r (tip a) = r a + 2 := by simp [r]

theorem bare (m a) : growAt m a .x = tip (chainAt m a .x) := rfl

theorem applied (m a u) : growAt m a u = .fork (.fork u (chainAt m a u)) u := rfl

theorem applied_rank (m a) (g : 0 < r u) : r (growAt m a u) = r u + 2 := by
  rw [applied,r,if_neg (Nat.ne_of_gt (pos _ _)),r,if_neg (Nat.ne_of_gt g)]

/-- When both squares step, the new final argument still ends in the
original input, below a saturated operator. -/
theorem strip_square (ha : 1 < r a) (hc : 1 < r c)
    (e : D n (word (updateAt m) (sq a)) (word (updateAt m) (sq c))) :
    Below (updateAt m) n a c := by
  have eq := ranks e
  simp only [sq,r,ite_self] at eq
  rcases SoleCancel.paired (path m) ha hc (use_word _ a) (use_word _ c)
    (by rw [rank_word,rank_word]; omega) e with ⟨_,p⟩|⟨w,z,l,k,_,p⟩
  · exact p
  rw [← word_substShape,← word_substShape] at p
  obtain ⟨i,h,g⟩ := p
  have he : a ≠ .x := fun j => by rw [j,r] at ha; omega
  have ke : c ≠ .x := fun j => by rw [j,r] at hc; omega
  obtain ⟨j,q,f⟩ := (children g
    (deep_word he _ (chainAt m w a)) (deep_word ke _ (chainAt m z c))
    (use_word _ (growAt m w a)) (use_word _ (growAt m z c))).2
  exact ⟨j,by omega,f⟩

theorem strip_pref (ha : 1 < r a) (hc : 1 < r c)
    (p : Below (updateAt m) n (pref a) (pref c)) : Below (updateAt m) n a c := by
  obtain ⟨i,h,e⟩ := p
  rcases partials (path m) (use_word _ a) (use_word _ c)
      (by rw [rank_word]; omega) (by rw [rank_word]; omega)
      (closed_word _ _) (closed_word _ _) e with q|⟨j,o,f⟩
  · obtain ⟨j,o,f⟩ := q
    exact ⟨j,by omega,f⟩
  · obtain ⟨k,b,l⟩ := strip_square (m := m) ha hc f
    exact ⟨k,by omega,l⟩

theorem strip_many (ha : 0 < r a) (hc : 0 < r c)
    (p : Below (updateAt m) n (pref (chainAt i a .x)) (pref (chainAt i c .x))) :
    Below (updateAt m) n (pref a) (pref c) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    apply ih
    have hp : ∀ w : Shape, 0 < r w → 1 < r (pref (chainAt i w .x)) := by
      intro w h
      rw [pref,r,r,if_pos rfl,chain_rank]; omega
    exact strip_pref (hp a ha) (hp c hc) p

/-- The full binary loop on bare endings admits the unexpanded split
at strictly lower cost. This removes the infinite chain of A137. -/
theorem bare_split (ha : 0 < r a) (hc : 0 < r c)
    (e : D n (word (updateAt m) (tip a)) (word (updateAt m) (tip c))) :
    Below (updateAt m) n (pref a) (pref c) ∧ Below (updateAt m) n .x .x := by
  induction n using Nat.strongRecOn generalizing a c with
  | ind n ih =>
    have f : ∀ w : Shape, 0 < r w → 1 < r (pref w) := by
      intro w h
      rw [pref,r,r,if_pos rfl]; omega
    rcases SoleCancel.paired (path m) (f a ha) (f c hc)
      (use_word _ .x) (use_word _ .x) rfl e with q|⟨w,z,l,k,_,g⟩
    · exact q
    cases l
    cases k
    rw [← word_substShape,← word_substShape] at g
    obtain ⟨i,p,u⟩ := g
    obtain ⟨v,⟨j,o,q⟩⟩ := ih i p
      (show 0 < r (chainAt m a .x) by rw [chain_rank]; omega)
      (show 0 < r (chainAt m c .x) by rw [chain_rank]; omega) u
    obtain ⟨b,d,t⟩ := strip_many ha hc v
    exact ⟨⟨b,by omega,t⟩,⟨j,by omega,q⟩⟩

/-- A newly generated bare ending cannot match the update of a non-bare
argument. After one more step its trailing rank is too large. -/
theorem collision (ha : 0 < r a) (hu : 0 < r u)
    (p : Below (updateAt m) n (growAt m a .x) (growAt m c u)) : False := by
  obtain ⟨_,_,e⟩ := p
  have eq := ranks e
  rw [bare,tip_rank,chain_rank,applied_rank _ _ hu] at eq
  let z := chainAt m a .x
  have zh : 0 < r z := by unfold z; rw [chain_rank]; omega
  have uh : u ≠ .x := fun h => by rw [h,r] at hu; omega
  have lift : Eqv (updateAt m) (tip z) (.fork (sq z) (growAt m z .x)) := by
    unfold Eqv
    change J _ (.ap _ (word (updateAt m) (substShape z .x (updateAt m))))
    rw [word_substShape]
    exact SoleCancel.expansion _ _ _
  obtain ⟨_,f⟩ := count (chain (Traces.flip lift) (forget e))
  obtain ⟨_,_,l⟩ := (children f
    (diag (show 0 < rank (word (updateAt m) z) by rw [rank_word]; exact zh))
    (deep_word uh _ (chainAt m c u)) (use_word _ (.fork (sq z) (growAt m z .x)))
    (use_word _ (growAt m c u))).2
  have g := ranks (s := growAt m z .x) (t := u) l
  rw [bare,tip_rank,chain_rank] at g
  unfold z at g
  rw [chain_rank] at g
  omega

end FrontierResearch.SoleTower
