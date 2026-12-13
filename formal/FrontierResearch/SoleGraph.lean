import FrontierResearch.SoleBound

/-! One finite Boolean clause for each closed pair. The required children
of a true clause admit strictly cheaper proofs. -/
namespace FrontierResearch.SoleGraph
open Lambda Head Traces Orbit SoleRank SoleClock SoleProof SoleBound Shape

def Eqv (A s t : Shape) := J (word (update A) s) (word (update A) t)
def Below (A : Shape) (n : Nat) (s t : Shape) :=
  Less n (word (update A) s) (word (update A) t)
def R : Shape := .fork .x .x
def sq (s : Shape) := Shape.fork s s

def choices (A l t : Shape) : List (Shape × Shape) :=
  match l with
  | .fork .x a => [(l,t),(sq a,applyTo A t)]
  | _ => [(l,t)]

def times (A : Shape) (d : Nat) (s t : Shape) :=
  List.range (bound (update A) d (word (update A) s) (word (update A) t) + 1)

abbrev Test := Shape → Shape → Bool

def clause (A : Shape) (d : Nat) (test : Test) (s t : Shape) : Bool :=
  if s = t then true else
  match s,t with
  | .fork l a, .fork m c =>
    if l = .x ∧ m = .x then test a c || test (sq a) (sq c)
    else if l = R ∧ m = R then
      let ns := times A d a c
      ns.any fun i => ns.any fun j => test (power A i a) (power A j c)
    else
      (choices A l a).any fun u => (choices A m c).any fun v =>
        test u.1 v.1 && test u.2 v.2
  | _,_ => false

variable {s t a c l m A : Shape} {k n d : Nat} {test : Test}

theorem choice_step (u : Shape × Shape) (p : u ∈ choices A l a) :
    SoleProof.Path (word (update A) (.fork l a)) (word (update A) (.fork u.1 u.2)) := by
  cases l with
  | x => simp [choices] at p; subst u; exact .stop
  | fork i j =>
    cases i with
    | fork => simp [choices] at p; subst u; exact .stop
    | x =>
      simp [choices] at p
      rcases p with rfl|rfl
      · exact .stop
      · change SoleProof.Path _ (.ap _ (word _ (applyTo A a)))
        rw [plug _ _ _ (word (update A) j)]
        exact .go (.two _ _ _) .stop

theorem via_square (p : Eqv A (sq a) (sq c)) :
    Eqv A (.fork .x a) (.fork .x c) := by
  let b := update A
  let x := word b a
  let y := word b c
  change J (S b x) (S b y)
  apply J.test (.inl (.partialTwo _ _))
  have eq : ∀ s, probe (S b (word b s)) = .ap (S b (word b s)) (.var 0) := by
    intro s
    simp only [probe,S,up_ap,closed_word]
    rfl
  change J (probe (S b (word b a))) (probe (S b (word b c)))
  rw [eq a,eq c]
  apply J.first (.two _ _ _)
  apply J.second (.two _ _ _)
  have sameLast : ∀ B, body x (.var 0) (update B) = body y (.var 0) (update B) := by
    intro B
    induction B with
    | x => rfl
    | fork l t g h =>
      change W.ap (body x _ (update l)) (body x _ (update t)) = W.ap (body y _ (update l)) (body y _ (update t))
      rw [g,h]
  refine .split p ?_
  change J (body x (.var 0) (update A)) (body y (.var 0) (update A))
  rw [sameLast A]
  exact same _

theorem sound (ok : ∀ u v, test u v = true → Eqv A u v)
    (f : clause A d test s t = true) : Eqv A s t := by
  unfold clause at f
  split at f
  · subst_vars; exact same _
  cases s <;> cases t <;> try cases f
  rename_i l a m c
  dsimp only at f
  split at f
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rcases Bool.or_eq_true_iff.mp f with e|e
    · exact .split (same _) (ok _ _ e)
    · exact via_square (ok _ _ e)
  split at f
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨i,_,g⟩ := List.any_eq_true.mp f
    obtain ⟨j,_,p⟩ := List.any_eq_true.mp g
    have q := ok _ _ p
    unfold Eqv at q
    rw [iter,iter] at q
    exact ((loop (update A)).empty_iff rfl _ _).mpr ⟨i,j,q⟩
  · obtain ⟨u,a',g⟩ := List.any_eq_true.mp f
    obtain ⟨v,c',p⟩ := List.any_eq_true.mp g
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨_,e⟩ := count (show J (word (update A) (.fork u.1 u.2))
        (word (update A) (.fork v.1 v.2)) from .split (ok _ _ p) (ok _ _ q))
    exact forget (restore (choice_step _ a') (choice_step _ c') e)

theorem ranks (e : D n (word (update A) s) (word (update A) t)) : r s = r t :=
  (rank_word _ _).symm.trans ((SoleRank.invariant (forget e)
    (use_word _ _) (use_word _ _)).trans (rank_word _ _))

theorem positive (h : s ≠ .x) : 0 < r s := by
  cases s with
  | x => exact (h rfl).elim
  | fork => exact pos _ _

theorem deep_word (h : l ≠ .x) (b a) : Deep (word b (.fork l a)) := by
  cases l with
  | x => exact (h rfl).elim
  | fork => exact .mk _ _ _

theorem no_cross (h : FromY (update A) (d+1)) (p : m ≠ .x)
    (e : D n (word (update A) (.fork .x a)) (word (update A) (.fork m c))) : False := by
  have g := ranks e
  have j := positive p
  simp only [r,if_neg (Nat.ne_of_gt j),if_true] at g
  exact separate h (use_word _ a) (by rw [rank_word]; omega)
    (deep_word p _ _) (use_word _ _) e

theorem rank_one (p : 0 < r s) (q : r s = 1) : s = R := by
  cases s with
  | x => cases p
  | fork l t =>
    rw [r] at q
    cases l with
    | fork a c =>
      have := pos a c
      split at q <;> omega
    | x =>
      rw [r,if_pos rfl] at q
      cases t with
      | x => rfl
      | fork a c => have := pos a c; omega

theorem expose (p : l ≠ .x) (q : l ≠ R) (hl : Good k l) (ha : Good k a)
    (g : 1 ≤ k) (h : ht A ≤ k) {x y : W}
    (e : SoleProof.Path (word (update A) (.fork l a)) (.ap x y)) :
    ∃ u ∈ choices A l a, Good k u.1 ∧ Good k u.2 ∧
      SoleProof.Path (word (update A) u.1) x ∧ word (update A) u.2 = y := by
  cases l with
  | x => exact (p rfl).elim
  | fork i j =>
    by_cases z : i = .x
    · subst i
      have p : j ≠ .x := by intro f; subst j; exact q rfl
      have g' : 0 < rank (word (update A) j) := by rw [rank_word]; exact positive p
      rcases branch e (a := word (update A) a) rfl g' (use_word _ _) with ⟨rfl,rfl⟩|⟨w,rfl⟩
      · exact ⟨_,by rw [choices]; exact .head _,hl,ha,.stop,rfl⟩
      · refine ⟨(sq j,applyTo A a),by simp [choices],double (right hl) g,
          factor ha h,w,plug _ _ _ _⟩
    · obtain ⟨w,e⟩ := peel e rfl rfl (deep_word z _ _) (use_word _ _)
      refine ⟨(.fork i j,a),?_,hl,ha,w,e⟩
      cases i <;> simp_all [choices]

theorem complete (h : FromY (update A) (d+1)) (g : 1 ≤ k) (z : ht A ≤ k)
    (ok : ∀ u v, Good k u → Good k v → Below A n u v → test u v = true)
    (p : Good k s) (q : Good k t) (e : D n (word (update A) s) (word (update A) t)) :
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
  obtain ⟨hl,ha⟩ := parts p rfl
  obtain ⟨hm,hc⟩ := parts q rfl
  dsimp only
  split
  · rename_i f
    obtain ⟨rfl,rfl⟩ := f
    simp only [r,if_true] at eq
    have u : 0 < r a := by
      apply Nat.pos_of_ne_zero
      intro h'
      have hc : c = .x := by cases c with
                              | x => rfl
                              | fork i j => have := pos i j; omega
      have ha : a = .x := by cases a with
                              | x => rfl
                              | fork i j => have := pos i j; omega
      subst_vars
      exact ne rfl
    rcases partials h (use_word _ a) (use_word _ c)
        (by rw [rank_word]; omega) (by rw [rank_word]; omega)
        (closed_word _ _) (closed_word _ _) e with w|w
    · exact Bool.or_eq_true_iff.mpr (.inl (ok _ _ ha hc w))
    · exact Bool.or_eq_true_iff.mpr (.inr (ok _ _ (double ha g) (double hc g) w))
  rename_i f
  have a1 : l ≠ .x := by
    intro b
    subst l
    exact no_cross h (fun u => f ⟨rfl,u⟩) e
  have c1 : m ≠ .x := by
    intro b
    subst m
    exact no_cross h a1 (SoleProof.flip e)
  split
  · rename_i r
    obtain ⟨rfl,rfl⟩ := r
    obtain ⟨i,j,i',j',w⟩ := calls h (use_word _ a) (use_word _ c) e
    rw [← iter,← iter] at w
    exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le i'),
      List.any_eq_true.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le j'),
        ok _ _ (repeated ha z _) (repeated hc z _) w⟩⟩
  rename_i nR
  have l0 := positive a1
  have m0 := positive c1
  simp only [r,if_neg (Nat.ne_of_gt l0),if_neg (Nat.ne_of_gt m0)] at eq
  have a2 : l ≠ R := fun y => nR ⟨y,rank_one m0 ((Nat.succ.inj eq).symm.trans (by rw [y]; rfl))⟩
  have c2 : m ≠ R := fun y => nR ⟨rank_one l0 ((Nat.succ.inj eq).trans (by rw [y]; rfl)),y⟩
  obtain ⟨x,y,b,w,i,j,u,v⟩ := split_at e (deep_word a1 _ _) (deep_word c1 _ _)
      (use_word _ _) (use_word _ _)
  obtain ⟨i,mi,pi,qi,hi,rfl⟩ := expose a1 a2 hl ha g z i
  obtain ⟨j,mj,pj,qj,hj,rfl⟩ := expose c1 c2 hm hc g z j
  exact List.any_eq_true.mpr ⟨_,mi,List.any_eq_true.mpr ⟨_,mj,
    Bool.and_eq_true_iff.mpr ⟨ok _ _ pi pj (lower hi hj u),ok _ _ qi qj v⟩⟩⟩

end FrontierResearch.SoleGraph
