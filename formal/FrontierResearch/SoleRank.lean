import FrontierResearch.Orbit

/-! A rank for P x y = (x x) B(x,y). It measures a particular path
through a word and ignores the state of a recursive call. -/
namespace FrontierResearch.SoleRank
open Lambda Head Traces Orbit

def loop (b : Body) : Program := ⟨b, []⟩

def Uses (b : Body) : W → Prop
  | .var _ => True
  | .one _ => False
  | .two c => c = (loop b).code
  | .ap s t => Uses b s ∧ Uses b t

def rank : W → Nat
  | .ap s t => (if rank s = 0 then rank t else rank s) + 1
  | _ => 0

variable {b : Body} {s t u v : W}

theorem in_body (a : Body) (hs : Uses b s) (ht : Uses b t) :
    Uses b (body s t a) := by
  induction a with
  | x => exact hs
  | y => exact ht
  | fork _ _ l r => exact ⟨l,r⟩

theorem shift (w : W) : Uses b w → Uses b (w.up 0) ∧ rank (w.up 0) = rank w := by
  induction w with
  | var | one | two => exact fun h => ⟨h,rfl⟩
  | ap s t l r =>
    rintro ⟨hs,ht⟩
    exact ⟨⟨(l hs).1,(r ht).1⟩,by rw [up_ap,rank,rank,(l hs).2,(r ht).2]⟩

theorem probe_rank (h : Uses b s) : Uses b (probe s) ∧ rank (probe s) = rank s + 1 := by
  obtain ⟨p,q⟩ := shift s h
  exact ⟨⟨p,trivial⟩,by simp [probe,rank,q]; exact Eq.symm⟩

theorem ap_pos (s t) : 0 < rank (.ap s t) := Nat.zero_lt_succ _

theorem rigid_rank (s t u) : rank (.ap (.ap s t) u) = rank (.ap s t) + 1 :=
  by rw [rank,if_neg (Nat.ne_of_gt (ap_pos s t))]

theorem move (m : Move s t) (p : Uses b s) : Uses b t ∧ rank s = rank t := by
  induction m with
  | one => exact p.1.elim
  | two c x y =>
    obtain ⟨⟨e,hx⟩,hy⟩ := p
    change c = (loop b).code at e
    subst c
    refine ⟨in_body _ hx hy, ?_⟩
    change rank (.ap (.ap (.two (loop b).code) x) y) = rank (.ap (.ap x x) (body x y b))
    rw [rigid_rank,rigid_rank]
    simp [rank]
  | left _ ih =>
    obtain ⟨g,e⟩ := ih p.1
    exact ⟨⟨g,p.2⟩,by rw [rank,rank,e]⟩

theorem invariant (p : J s t) (hs : Uses b s) (ht : Uses b t) : rank s = rank t := by
  induction p with
  | var => rfl
  | split _ _ l r => rw [rank,rank,l hs.1 ht.1,r hs.2 ht.2]
  | first m _ ih =>
    obtain ⟨h,e⟩ := move m hs
    exact e.trans (ih h ht)
  | second m _ ih =>
    obtain ⟨h,e⟩ := move m ht
    exact (ih hs h).trans e.symm
  | test _ _ ih =>
    obtain ⟨l,a⟩ := probe_rank hs
    obtain ⟨r,c⟩ := probe_rank ht
    exact Nat.succ.inj (a.symm.trans ((ih l r).trans c))

theorem equal_rank {a c : Mix} (p : Equal a c)
    (ha : Uses b (closed a)) (hc : Uses b (closed c)) :
    rank (closed a) = rank (closed c) := invariant ((mixed_iff _ _).mp p) ha hc

theorem call_two (b : Body) (s : W) : rank ((loop b).call s) = 2 := rfl

/-- At saturation the left child is itself an application. -/
inductive Deep : W → Prop
  | mk (x y z) : Deep (.ap (.ap x y) z)

theorem extend (d : Deep s) (t) : Deep (.ap s t) := by
  cases d
  exact .mk _ _ _

theorem stuck (d : Deep s) (u : W) : ¬ Ready (.ap s u) := by
  cases d
  intro r
  cases r

theorem after (m : Move s t) (p : Uses b s) : Deep t := by
  induction m with
  | one => exact p.1.elim
  | two c x y =>
    have h : c = (loop b).code := p.1.1
    subst c
    exact .mk _ _ _
  | left _ ih => exact extend (ih p.1) _

theorem strip (p : J s t) (l : s = .ap u a) (r : t = .ap v c)
    (du : Deep u) (dv : Deep v) (hu : Uses b u) (hv : Uses b v) :
    J u v ∧ J a c := by
  induction p generalizing u v with
  | var => cases l
  | split s t => cases l; cases r; exact ⟨s,t⟩
  | first m _ ih =>
    subst_vars
    cases m with
    | one | two => cases du
    | left m =>
      obtain ⟨p,q⟩ := ih rfl rfl (after m hu) dv (move m hu).1 hv
      exact ⟨.first m p,q⟩
  | second m _ ih =>
    subst_vars
    cases m with
    | one | two => cases dv
    | left m =>
      obtain ⟨p,q⟩ := ih rfl rfl du (after m hv) hu (move m hv).1
      exact ⟨.second m p,q⟩
  | test h =>
    subst_vars
    exact (h.elim (stuck du _) (stuck dv _)).elim

end FrontierResearch.SoleRank
