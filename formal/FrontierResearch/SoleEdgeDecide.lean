import FrontierResearch.SoleEdge
import FrontierResearch.SoleDecide

/-! A decision procedure for all m, including m = 1 from A137.
Use the same executable search. Only completeness needs a new argument. -/
namespace FrontierResearch.SoleEdgeDecide
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleBound SoleMixedBound
  SoleGraph SoleTower SoleEdge Shape

variable {M m n : Nat} {l k a c u v s t : Shape} {x y : W}

inductive Ending (m : Nat) : Shape → Shape → Shape → Prop
  | stay {l u : Shape} : Ending m l u u
  | fire {a u : Shape} : 0 < r a → Ending m (pref a) u (growAt m a u)

/-- A bare step increases the rank relative to the *original parent*.
Only the step on the other side needs inspection. -/
theorem Ending.fits (h : m+2 ≤ M)
    (p : Fits M (.fork l a)) (q : Fits M (.fork k c))
    (ne : ¬(a = .x ∧ c = .x)) (eq : r (.fork l a) = r (.fork k c))
    (i : Ending m l a u) (j : Ending m k c v)
    (e : Below (updateAt m) n u v) : Fits M u := by
  cases i with
  | stay => exact p.parts.2
  | @fire b _ g =>
    by_cases z : a = .x
    · subst a
      have w := positive (show c ≠ .x from fun f => ne ⟨rfl,f⟩)
      cases j with
      | fire => exact (collision g w e).elim
      | stay =>
        by_cases zero : m = 0
        · subst m; exact p
        obtain ⟨_,_,f⟩ := e
        have eq' := ranks f
        refine p.parts.1.tip_of_rank (by omega) ?_
        rw [eq']
        apply q.edge
        rw [← eq,← eq',bare,tip_rank,tip_rank,chain_rank]
        omega
    · exact p.parts.1.nonbare p.parts.2 (positive z) h

theorem original (m l a) : (l,a) ∈ choices (updateAt m) l a := by
  cases l with
  | x => exact .head _
  | fork b c => cases b <;> exact .head _

theorem expose (m : Nat) (h : 1 ≤ M) (g : 1 < r l) (p : Fits M l)
    (i : SoleProof.Path (word (updateAt m) (.fork l a)) (.ap x y)) :
    ∃ w ∈ choices (updateAt m) l a, Fits M w.1 ∧ Ending m l a w.2 ∧
      SoleProof.Path (word (updateAt m) w.1) x ∧ word (updateAt m) w.2 = y := by
  cases SoleCancel.view (u := word (updateAt m) a) g i with
  | stay w f => exact ⟨_,original m l a,p,.stay,w,f.symm⟩
  | fire b f w z =>
    subst l
    simp only [r,if_true] at g
    exact ⟨(sq b,growAt m b a),by simp [choices,growAt],p.parts.2.dup h,
      .fire (by omega),w,(word_substShape _ _ _ _).trans z.symm⟩

theorem above (h : l ≠ .x) (g : l ≠ R) : 1 < r l := by
  have p := positive h
  exact Nat.lt_of_not_ge fun q => g (rank_one p (by omega))

theorem same_ends (h : 1 < r l) (g : 1 < r k)
    (e : D n (word (updateAt m) (.fork l .x)) (word (updateAt m) (.fork k .x))) :
    Below (updateAt m) n l k ∧ Below (updateAt m) n .x .x := by
  rcases SoleCancel.paired (path m) h g (use_word _ .x) (use_word _ .x) rfl e with
    z|⟨a,c,f,w,_⟩
  · exact z
  subst l k
  simp only [r,if_true] at h g
  exact bare_split (by omega) (by omega) e

theorem domain (h : m+2 ≤ M) : Domain (updateAt m) (M+M) (Fits M) := by
  refine ⟨Fits.good,Fits.parts,fun p => p.dup (by omega),fun p => p.iterates h,?_⟩
  intro l a k c n pl ql pk qk p q e
  have hl := above pl ql
  have hk := above pk qk
  by_cases z : a = .x ∧ c = .x
  · obtain ⟨rfl,rfl⟩ := z
    exact ⟨_,original m l .x,_,original m k .x,p.parts.1,p.parts.2,q.parts.1,q.parts.2,
      same_ends hl hk e⟩
  have eq := ranks e
  obtain ⟨x,y,b,w,i,j,u,v⟩ := split_at e (deep_word pl _ _) (deep_word pk _ _)
      (use_word _ _) (use_word _ _)
  obtain ⟨i,mi,pi,qi,hi,rfl⟩ := expose m (by omega) hl p.parts.1 i
  obtain ⟨j,mj,pj,qj,hj,rfl⟩ := expose m (by omega) hk q.parts.1 j
  have fi := qi.fits h p q z eq qj v
  have fj := qj.fits h q p (fun d => z d.symm) eq.symm qi (by
    obtain ⟨o,g,f⟩ := v; exact ⟨o,g,SoleProof.flip f⟩)
  exact ⟨_,mi,_,mj,pi,fi,pj,fj,lower hi hj u,v⟩

def compare (m : Nat) (s t : Shape) : Bool :=
  let M := max (m+2) (max (ht s) (ht t))
  SoleDecide.visit (updateAt m) 1 (M+M) [] s t

/-- Full untyped βη equality on arbitrary closed words over
P x y = (x x) ((y (y^m x)) y). The same m is used at every leaf. -/
theorem correct (m : Nat) (s t : Shape) :
    compare m s t = true ↔
      Equal (SoleCancel.input (updateAt m) s) (SoleCancel.input (updateAt m) t) := by
  rw [SoleCancel.equality]
  refine ⟨fun e => SoleDecide.sound (path m) e,fun e => ?_⟩
  obtain ⟨_,f⟩ := count e
  exact SoleDecide.completeOn (domain (Nat.le_max_left _ (max (ht s) (ht t))))
    (path m) (.small (by omega)) (.small (by omega)) (by intro _ _ _ g; cases g) f

/-- An actual growing step. Erasing its m new prefixes gives the
negative control below. -/
theorem grow_yes (m : Nat) :
    Equal (SoleCancel.input (updateAt m) (tip R))
      (SoleCancel.input (updateAt m) (.fork (sq R) (tip (chainAt m R .x)))) := by
  rw [SoleCancel.equality,← bare]
  change J _ (.ap _ (word (updateAt m) (substShape R .x (updateAt m))))
  rw [word_substShape]
  exact SoleCancel.expansion _ _ _

theorem grow_no (m : Nat) (h : 0 < m) :
    ¬ Equal (SoleCancel.input (updateAt m) (tip R))
      (SoleCancel.input (updateAt m) (.fork (sq R) (tip R))) := by
  intro bad
  have e := chain (Traces.flip ((SoleCancel.equality _ _ _).mp (grow_yes m)))
    ((SoleCancel.equality _ _ _).mp bad)
  obtain ⟨_,f⟩ := count e
  have d := deep_word (by decide : R ≠ .x) (updateAt m) R
  obtain ⟨_,_,g⟩ := (children f d d
      (use_word _ (.fork (sq R) (tip (chainAt m R .x))))
      (use_word _ (.fork (sq R) (tip R)))).2
  have k := ranks (s := tip (chainAt m R .x)) (t := tip R) g
  rw [tip_rank,tip_rank,chain_rank] at k
  omega

#guard compare 0 (tip R) (.fork (sq R) (tip R))
#guard compare 1 (tip R) (.fork (sq R) (tip (pref R)))
#guard !(compare 1 (tip R) (.fork (sq R) (tip R)))
#guard compare 2 (tip R) (.fork (sq R) (tip (pref (pref R))))
#guard !(compare 2 (tip R) (.fork (sq R) (tip (pref R))))

end FrontierResearch.SoleEdgeDecide
