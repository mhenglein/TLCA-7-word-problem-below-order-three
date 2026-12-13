import FrontierResearch.SoleClock

/-! Count splits and probes. Head steps cost zero, so we may put back
any prefix of a head reduction without consuming a comparison level. -/
namespace FrontierResearch.SoleProof
open Lambda Head Traces Orbit SoleRank SoleClock

inductive D : Nat → W → W → Prop
  | var (i) : D 0 (.var i) (.var i)
  | split : i < n → j < n → D i s t → D j u v → D n (.ap s u) (.ap t v)
  | first : Move s u → D n u t → D n s t
  | second : Move t v → D n s v → D n s t
  | test : Ready s ∨ Ready t → D n (probe s) (probe t) → D (n+1) s t

variable {s t u v a c : W} {n i j d : Nat} {b : Body}

theorem forget (e : D n s t) : J s t := by
  induction e with
  | var => exact .var _
  | split _ _ _ _ p q => exact .split p q
  | first m _ p => exact .first m p
  | second m _ p => exact .second m p
  | test r _ p => exact .test r p

theorem count (e : J s t) : ∃ n, D n s t := by
  induction e with
  | var => exact ⟨0,.var _⟩
  | split _ _ l r =>
    obtain ⟨i,p⟩ := l
    obtain ⟨j,q⟩ := r
    exact ⟨i+j+1,.split (by omega) (by omega) p q⟩
  | first m _ ih => obtain ⟨n,p⟩ := ih; exact ⟨n,.first m p⟩
  | second m _ ih => obtain ⟨n,p⟩ := ih; exact ⟨n,.second m p⟩
  | test r _ ih => obtain ⟨n,p⟩ := ih; exact ⟨n+1,.test r p⟩

theorem flip (e : D n s t) : D n t s := by
  induction e with
  | var => exact .var _
  | split h k _ _ p q => exact .split h k p q
  | first m _ p => exact .second m p
  | second m _ p => exact .first m p
  | test r _ p => exact .test r.symm p

inductive Path : W → W → Prop
  | stop {s : W} : Path s s
  | go {s t u : W} : Move s u → Path u t → Path s t

theorem restore (p : Path s u) (q : Path t v) (e : D n u v) : D n s t := by
  induction p with
  | go m _ ih => exact .first m (ih e)
  | stop =>
    induction q with
    | go m _ ih => exact .second m (ih e)
    | stop => exact e

def Less (n : Nat) (s t : W) := ∃ i, i < n ∧ D i s t

theorem lower (p : Path s u) (q : Path t v) (e : Less n u v) : Less n s t := by
  obtain ⟨i,h,r⟩ := e
  exact ⟨i,h,restore p q r⟩

theorem split_at (e : D n s t) (l : Deep s) (r : Deep t) (p : Uses b s) (q : Uses b t) :
    ∃ x y a c, Path s (.ap x a) ∧ Path t (.ap y c) ∧ Less n x y ∧ Less n a c := by
  induction e with
  | var => cases l
  | split h k u v => exact ⟨_,_,_,_,.stop,.stop,⟨_,h,u⟩,⟨_,k,v⟩⟩
  | first m _ ih =>
    obtain ⟨x,y,z,w,i,j,g⟩ := ih (after m p) r (move m p).1 q
    exact ⟨x,y,z,w,.go m i,j,g⟩
  | second m _ ih =>
    obtain ⟨x,y,z,w,i,j,g⟩ := ih l (after m q) p (move m q).1
    exact ⟨x,y,z,w,i,.go m j,g⟩
  | test h =>
    have nr : ∀ {w}, Deep w → ¬ Ready w := by rintro _ ⟨_,_,_⟩ f; cases f
    exact (h.elim (nr l) (nr r)).elim

theorem peel (p : Path s t) (l : s = .ap u a) (r : t = .ap v c)
    (h : Deep u) (g : Uses b u) : Path u v ∧ a = c := by
  induction p generalizing u with
  | stop => cases l; cases r; exact ⟨.stop,rfl⟩
  | go m _ ih =>
    subst_vars
    cases m with
    | one | two => cases h
    | left m =>
      obtain ⟨w,f⟩ := ih rfl rfl (after m g) (move m g).1
      exact ⟨.go m w,f⟩

theorem children (e : D n (.ap u a) (.ap v c)) (l : Deep u) (r : Deep v)
    (p : Uses b (.ap u a)) (q : Uses b (.ap v c)) : Less n u v ∧ Less n a c := by
  obtain ⟨x,y,z,w,i,j,f,g⟩ := split_at e (extend l _) (extend r _) p q
  obtain ⟨k,rfl⟩ := peel i rfl rfl l p.1
  obtain ⟨m,rfl⟩ := peel j rfl rfl r q.1
  exact ⟨lower k m f,g⟩

theorem route (p : Path s t) (l : s = (loop b).call u) (r : t = .ap v c) :
    ∃ i, c = (loop b).state i u := by
  induction p generalizing u with
  | stop => subst_vars; cases r; exact ⟨0,rfl⟩
  | go m _ ih =>
    subst_vars
    cases m.deterministic ((loop b).empty_step rfl u)
    obtain ⟨i,k⟩ := ih rfl rfl
    exact ⟨i+1,k⟩

theorem cancel_cost (h : FromY a' d) (l : Deep s) (r : Deep t)
    (p : Uses b s) (q : Uses b t)
    (e : Less n (body (loop b).atom s a') (body (loop b).atom t a')) :
    Less n s t := by
  induction h with
  | here => exact e
  | @more a d c h ih =>
    obtain ⟨i,k,f⟩ := e
    have g : Uses b (loop b).atom := rfl
    obtain ⟨j,m,z⟩ := (children f (deep_of h l _) (deep_of h r _)
      (in_body (.fork a c) g p) (in_body (.fork a c) g q)).1
    exact ih ⟨j,by omega,z⟩

theorem cut_times (h : FromY b (d+1)) (p : Uses b s) (q : Uses b t)
    (e : Less n ((loop b).state i s) ((loop b).state j t)) :
    ∃ m k, (m ≤ 2 ∨ k ≤ 2) ∧ Less n ((loop b).state m s) ((loop b).state k t) := by
  induction i generalizing j with
  | zero => exact ⟨0,j,.inl (by decide),e⟩
  | succ i ih =>
    by_cases short : i+1 ≤ 2 ∨ j ≤ 2
    · exact ⟨_,_,short,e⟩
    cases j with
    | zero => omega
    | succ j =>
      rw [last,last] at e
      exact ih (j := j) (cancel_cost h (deep h (by omega : 2 ≤ i) s)
        (deep h (by omega : 2 ≤ j) t) (state_ok p _) (state_ok q _) e)

theorem calls (h : FromY b (d+1)) (p : Uses b s) (q : Uses b t)
    (e : D n ((loop b).call s) ((loop b).call t)) :
    ∃ i j, i ≤ bound b d s t ∧ j ≤ bound b d s t ∧
        Less n ((loop b).state i s) ((loop b).state j t) := by
  have g : Uses b (loop b).root := ⟨rfl,rfl⟩
  obtain ⟨x,y,z,w,l,r,_,f⟩ := split_at e (.mk _ _ _) (.mk _ _ _) ⟨g,p⟩ ⟨g,q⟩
  obtain ⟨i,rfl⟩ := route l rfl rfl
  obtain ⟨j,rfl⟩ := route r rfl rfl
  obtain ⟨m,k,a,c⟩ := cut_times h p q f
  obtain ⟨_,_,e'⟩ := show Less n _ _ from c
  have eq := SoleRank.invariant (forget e') (state_ok p _) (state_ok q _)
  have x := clock_le h m s
  have y := clock_le h k t
  have top : rank ((loop b).state m s) ≤ bound b d s t := by
    unfold bound
    rcases a with a | a
    · have := small h a s
      omega
    · have := small h a t
      omega
  exact ⟨m,k,by omega,by omega,c⟩

def S (b : Body) (s : W) := W.ap (loop b).atom s
def dup (s : W) := W.ap s s

theorem diag (p : 0 < rank s) : Deep (dup s) := by
  cases s with
  | ap => exact .mk _ _ _
  | _ => exact (Nat.lt_irrefl _ p).elim

theorem branch (p : Path s (.ap v c)) (l : s = .ap (S b u) a)
    (pos : 0 < rank u) (g : Uses b u) :
    (v = S b u ∧ c = a) ∨ (Path (dup u) v ∧ c = body u a b) := by
  cases p with
  | stop =>
    change W.ap v c = W.ap (S b u) a at l
    exact .inl (W.ap.inj l)
  | go m path =>
    subst_vars
    have z : Move (.ap (S b u) a) (.ap (dup u) (body u a b)) := .two _ _ _
    cases m.deterministic z
    obtain ⟨x,y⟩ := peel path rfl rfl (diag pos) (b := b) ⟨g,g⟩
    exact .inr ⟨x,y.symm⟩

theorem probe_step (e : D n s t) (l : s = S b u) (h : Deep t) (q : Uses b t) :
    ∃ k w, n = k+1 ∧ Deep w ∧ Uses b w ∧ D k (probe (S b u)) (probe w) := by
  induction e with
  | var => cases l
  | split _ _ p _ =>
    cases l
    cases h
    have r := SoleRank.invariant (forget p) (show Uses b (loop b).atom from rfl) q.1
    exact (Nat.ne_of_gt (ap_pos _ _) r.symm).elim
  | first m => subst_vars; exact (Ready.stuck (.partialTwo _ _) m).elim
  | second m _ ih => exact ih l (after m q) (move m q).1
  | test _ p => subst_vars; exact ⟨_,_,rfl,h,q,p⟩

theorem separate (f : FromY b (d+1)) (p : Uses b u) (pos : 0 < rank u)
    (h : Deep t) (q : Uses b t) (e : D n (S b u) t) : False := by
  induction n using Nat.strongRecOn generalizing u t with
  | ind n ih =>
    obtain ⟨k,w,rfl,hw,gw,g⟩ := probe_step e rfl h q
    obtain ⟨pu,eu⟩ := shift _ p
    have a : Uses b (S b u) := ⟨rfl,p⟩
    have hw' : Deep (w.up 0) := by cases hw; exact .mk _ _ _
    obtain ⟨x,y,z,o,i,j,m,r⟩ := split_at g (.mk _ _ _) (extend hw' _)
      (probe_rank a).1 (probe_rank gw).1
    obtain ⟨_,rfl⟩ := peel j rfl rfl hw' (shift w gw).1
    rcases branch i (u := u.up 0) (a := .var 0) rfl (by omega) pu with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · obtain ⟨l,o,g'⟩ := m
      obtain ⟨p',_⟩ := peel j rfl rfl hw' (shift w gw).1
      exact ih l (by omega) pu (by omega) hw' (shift w gw).1 (restore .stop p' g')
    · obtain ⟨_,_,r'⟩ := r
      have v := SoleRank.invariant (forget r') (in_body b pu (show Uses b (.var 0) from trivial))
        (show Uses b (.var 0) from trivial)
      cases f
      exact (Nat.ne_of_gt (ap_pos _ _) v)

theorem partials (f : FromY b (d+1)) (p : Uses b u) (q : Uses b v)
    (pos : 0 < rank u) (pos' : 0 < rank v)
    (cu : u.up 0 = u) (cv : v.up 0 = v) (e : D n (S b u) (S b v)) :
    Less n u v ∨ Less n (dup u) (dup v) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases e with
    | split _ k _ r => exact .inl ⟨_,k,r⟩
    | first m | second m => exact (Ready.stuck (.partialTwo _ _) m).elim
    | @test n _ _ _ g =>
      have a : Uses b (S b u) := ⟨rfl,p⟩
      have c : Uses b (S b v) := ⟨rfl,q⟩
      obtain ⟨x,y,z,w,i,j,m,r⟩ := split_at g (.mk _ _ _) (.mk _ _ _)
        (probe_rank a).1 (probe_rank c).1
      have eq := fun (u : W) (cu : u.up 0 = u) =>
        show probe (S b u) = .ap (S b u) (.var 0) by simp only [probe,S,up_ap,cu]; rfl
      rw [eq u cu] at i
      rw [eq v cv] at j
      obtain ⟨l,k,g'⟩ := m
      obtain ⟨_,_,r'⟩ := r
      have bad : ∀ {s}, Uses b s → J (body s (.var 0) b) (.var 0) → False := by
        intro s hs h
        have z : Uses b (.var 0) := trivial
        have w := SoleRank.invariant h (in_body b hs z) z
        cases f
        exact Nat.ne_of_gt (ap_pos _ _) w
      rcases branch i rfl pos p with ⟨rfl,rfl⟩|⟨a,rfl⟩ <;>
        rcases branch j rfl pos' q with ⟨rfl,rfl⟩|⟨c,rfl⟩
      · rcases ih l (by omega) g' with ⟨j,k,t⟩|⟨j,k,t⟩
        · exact .inl ⟨j,by omega,t⟩
        · exact .inr ⟨j,by omega,t⟩
      · exact (bad q (forget (flip r'))).elim
      · exact (bad p (forget r')).elim
      · exact .inr ⟨l,by omega,restore a c g'⟩

end FrontierResearch.SoleProof
