import FrontierResearch.SoleSubterm

/-! For P x y = (x x) (y G), a saturated state with no predecessor
forces a comparison with the *original* state of the other call. -/
namespace FrontierResearch.SoleOrigin
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleBound SoleCancel Shape

abbrev update (g : Body) := Body.fork .y g

/-- No update from a closed word is convertible to s. This is a hypothesis. -/
def Initial (b : Body) (s : W) :=
  ∀ t, Tree b t → ¬ Convert s.term ((loop b).next t).term

variable {g : Body} {s t u : W} {n i j : Nat}
local notation "B" => update g

theorem spine (g) : FromY (update g) 1 := .more .here

/-- If a saturated word equals an update, its source cannot be bare. -/
theorem not_bare (p : Uses B s) (a : Deep s) (q : Tree B t)
    (e : D n s ((loop B).next t)) : 0 < rank t := by
  obtain ⟨t,rfl⟩ := q
  rw [rank_word]
  apply positive
  rintro rfl
  have h : Uses B (body (loop B).atom (loop B).atom g) := in_body _ rfl rfl
  have f := SoleRank.invariant (forget e) p (next_ok (use_word _ _))
  change rank s = rank (body (loop B).atom (loop B).atom g) + 1 at f
  have := SoleSubterm.two a
  exact separate (spine g) h (by omega) a p (flip e)

/-- A single saturated predecessor is enough. Equality of source ranks
also gives equality of the ranks of the two copies of G. -/
theorem cancel (p : Tree B s) (q : Tree B t) (a : Deep s)
    (e : Less n ((loop B).next s) ((loop B).next t)) : Less n s t := by
  obtain ⟨m,lt,f⟩ := e
  have z := not_bare (next_ok (allowed p)) (extend a _) q f
  have eq := SoleRank.invariant (forget f) (next_ok (allowed p)) (next_ok (allowed q))
  rw [SoleSubterm.advance (spine g) a,
    show rank ((loop B).next t) = _ from plus (spine g) z (loop B).atom] at eq
  have op : rank s = rank t := Nat.succ.inj eq
  -- A lone root step would increase just one of these equal final ranks.
  have arg := rank_body (rfl : rank (loop B).atom = rank (loop B).atom) op g
  have ht : 1 < rank t := op ▸ SoleSubterm.two a
  obtain ⟨w,rfl⟩ := q
  rw [rank_word] at ht
  have pt := use_word B w
  obtain ⟨_,_,_,_,i,j,l,r⟩ := split_at f (extend a _) (second (spine _) z)
    (next_ok (allowed p)) (next_ok pt)
  obtain ⟨left,rfl⟩ := peel i rfl rfl a (allowed p)
  let v := body (loop B).atom (word B w) g
  rcases view ht (u := v) j with ⟨right,_⟩|⟨c,_,_,rfl⟩
  · obtain ⟨k,h,d⟩ := lower left right l
    exact ⟨k,Nat.lt_trans h lt,d⟩
  · have pv : Uses B v := in_body g rfl pt
    have eq' := SoleRank.invariant (of_less r) (in_body g rfl (allowed p))
      (in_body B (use_word B c) pv)
    exact (Nat.ne_of_lt (grow (spine g) (word B c) v) (arg.symm.trans eq')).elim

theorem align (p : Tree B s) (q : Tree B t) (a : Deep s) (z : Initial B s)
    (e : Less n ((loop B).state i s) ((loop B).state j t)) : ∃ k, Less n ((loop B).state k s) t := by
  induction j generalizing i with
  | zero => exact ⟨i,e⟩
  | succ j ih =>
    rw [last] at e
    cases i with
    | zero => exact (z _ (state_tree q j) (of_less e).sound).elim
    | succ i =>
      rw [last] at e
      exact ih (cancel (state_tree p i) (state_tree q j)
        (SoleSubterm.sat_iter (spine g) a i) e)

/-- The residual proof has lower cost than the original proof of the calls. -/
theorem forced (p : Tree B s) (q : Tree B t) (a : Deep s) (z : Initial B s)
    (e : D n ((loop B).call s) ((loop B).call t)) :
    rank s ≤ rank t ∧ Less n ((loop B).state (rank t - rank s) s) t := by
  have h : Uses B (loop B).root := ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,l,r,_,f⟩ := split_at e (.mk _ _ _) (.mk _ _ _)
    ⟨h,allowed p⟩ ⟨h,allowed q⟩
  obtain ⟨i,rfl⟩ := route l rfl rfl
  obtain ⟨j,rfl⟩ := route r rfl rfl
  obtain ⟨k,w⟩ := align p q a z f
  have eq := SoleRank.invariant (of_less w) (state_ok (allowed p) k) (allowed q)
  have step (m : Nat) : rank ((loop B).state m s) = rank s + m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [last,SoleSubterm.advance (spine g) (SoleSubterm.sat_iter (spine g) a m),ih,Nat.add_assoc]
  rw [step] at eq
  exact ⟨by omega,by rwa [show rank t - rank s = k by omega]⟩

/-- Full untyped βη conversion, with no bound or normalization hypothesis. -/
theorem criterion (p : Tree B s) (q : Tree B t) (a : Deep s) (z : Initial B s) :
    Convert ((loop B).call s).term ((loop B).call t).term ↔
    rank s ≤ rank t ∧ Convert ((loop B).state (rank t - rank s) s).term t.term := by
  constructor
  · intro e
    obtain ⟨_,d⟩ := count (Traces.complete e)
    obtain ⟨l,w⟩ := forced p q a z d
    exact ⟨l,(of_less w).sound⟩
  · rintro ⟨_,w⟩
    exact (((loop B).empty_iff rfl s t).mpr
      ⟨rank t - rank s,0,Traces.complete w⟩).sound

/-- Specialize to G = (x x) U. Here every positive advance has
final rank two, or three after firing a partial operator. -/
abbrev callArg (u : Body) := Body.fork (.fork .x .x) u

variable {a : Body}
local notation "C" => update (callArg a)

theorem last_rank (p : Tree C t) (hs : Deep s) (ps : Uses C s) (pu : Uses C u)
    (e : Convert (W.ap s u).term ((loop C).next t).term) :
    rank u = 2 ∨ rank u = 3 := by
  obtain ⟨m,d⟩ := count (Traces.complete e)
  have l := extend hs u
  have psu : Uses C (.ap s u) := ⟨ps,pu⟩
  have z := not_bare psu l p d
  have eq := SoleRank.invariant (forget d) psu (next_ok (allowed p))
  have k := SoleSubterm.two hs
  rw [rank,if_neg (by omega),show rank ((loop C).next t) = _ from
    plus (spine (callArg a)) z (loop C).atom] at eq
  have pos : 1 < rank t := by omega
  obtain ⟨shape,rfl⟩ := p
  rw [rank_word] at pos
  obtain ⟨_,_,_,_,i,j,_,f⟩ := split_at d l (second (spine _) z) psu (next_ok (use_word _ _))
  obtain ⟨_,rfl⟩ := peel i rfl rfl hs ps
  let v := body (loop C).atom (word C shape) (callArg a)
  have pv : Uses C v := in_body _ rfl (use_word _ _)
  have rv : rank v = 2 := rfl
  rcases view pos (u := v) j with ⟨_,rfl⟩|⟨c,_,_,rfl⟩
  · exact .inl (SoleRank.invariant (of_less f) pu pv)
  · right
    exact (SoleRank.invariant (of_less f) pu (in_body C (use_word C c) pv)).trans
      (plus (spine _) (by omega : 0 < rank v) _)

theorem fresh (hs : Deep s) (ps : Uses C s) (pu : Uses C u)
    (r2 : rank u ≠ 2) (r3 : rank u ≠ 3) : Initial C (.ap s u) := by
  intro _ p e
  exact (last_rank p hs ps pu e).elim r2 r3

/-- Every sufficiently high double is an explicit instance. -/
theorem double (p : Tree C s) (h : Deep s) (k : 4 ≤ rank s) (q : Tree C t) :
    Convert ((loop C).call (dup s)).term ((loop C).call t).term ↔
    rank (dup s) ≤ rank t ∧
      Convert ((loop C).state (rank t - rank (dup s)) (dup s)).term t.term := by
  have ps := allowed p
  have tree : Tree C (dup s) := by
    obtain ⟨w,rfl⟩ := p
    exact ⟨.fork w w,rfl⟩
  exact criterion tree q (extend h _) (fresh h ps ps (by omega) (by omega))

/-! A rank-four closed comb and its square work for every U. -/
def comb : Shape := .fork (.fork (.fork SoleBound.R .x) .x) .x
def sample (b : Body) := word b comb

theorem yes (a : Body) :
    let b := update (callArg a)
    let s := dup (sample b)
    rank s = 5 ∧ rank ((loop b).next s) = 6 ∧
    Convert ((loop b).call s).term ((loop b).call ((loop b).next s)).term := by
  exact ⟨rfl,rfl,(later _ 1 _).sound⟩

theorem no (a : Body) :
    let b := update (callArg a)
    let h := sample b
    ¬ Convert ((loop b).call (dup h)).term ((loop b).call h).term := by
  let b := update (callArg a)
  have p : Tree b (sample b) := ⟨comb,rfl⟩
  intro _ _ f
  have k := ((double p (.mk _ _ _) (Nat.le_refl 4) p).mp f).1
  exact (by decide : ¬ 5 ≤ 4) k

/-- Without Initial the lower bound itself can fail on saturated words. -/
theorem failure (a : Body) :
    let b := update (callArg a)
    let h := dup (sample b)
    let s := (loop b).next h
    Tree b h ∧ Tree b s ∧ Deep s ∧ rank h < rank s ∧
    Convert ((loop b).call s).term ((loop b).call h).term := by
  let b := update (callArg a)
  have h : Tree b (dup (sample b)) := ⟨.fork comb comb,rfl⟩
  exact ⟨h,next_tree h,.mk _ _ _,Nat.lt_succ_self 5,(Traces.flip (later _ 1 _)).sound⟩

end FrontierResearch.SoleOrigin
