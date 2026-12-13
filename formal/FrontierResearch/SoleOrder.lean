import FrontierResearch.Multiplicity

/-! A small order invariant for a fixed nonlinear, non-erasing binary letter.

The invariant is deliberately about the finite head criterion `J`, rather than
about a chosen reduction strategy.  A projection keeps free variables at or
above a cutoff and forgets all atoms.  If the target is a pure application tree
with no repeated projected variable, a nonlinear head can have at most one
projected child.  The surviving child is inserted once, so its order is not
changed.  The fresh-variable rule raises the cutoff and therefore removes the
new variable from the invariant.
-/
namespace FrontierResearch.SoleOrder

open Lambda Head Traces Multiplicity TowerProducts

/-- A source tree over one fixed binary atom. -/
def over (b : Body) : W → Prop
  | .var _ => True
  | .one _ => False
  | .two c => c = b
  | .ap l r => over b l ∧ over b r

def overMix (b : Body) : Mix → Prop
  | .unary _ => False
  | .binary c => c = b
  | .app l r => overMix b l ∧ overMix b r

theorem over_closed (b : Body) (w : Mix) (h : overMix b w) : over b (closed w) := by
  induction w with
  | unary => exact h.elim
  | binary c => exact h
  | app _ _ l r => exact ⟨l h.1, r h.2⟩

theorem over_body {b q : Body} {s t : W} (hs : over b s) (ht : over b t) :
    over b (body s t q) := by
  induction q with
  | x => exact hs
  | y => exact ht
  | fork l r il ir => exact ⟨il, ir⟩

theorem over_up {b : Body} {s : W} (h : over b s) : over b (s.up 0) := by
  induction s with
  | var => simp [W.up, W.map, over]
  | one | two => exact h
  | ap _ _ l r => exact ⟨l h.1, r h.2⟩

theorem over_probe {b : Body} {s : W} (h : over b s) : over b (probe s) := by
  exact ⟨over_up h, trivial⟩

theorem over_move {b : Body} {s t : W} (h : over b s) (m : Move s t) : over b t := by
  induction m with
  | one a x => exact h.1.elim
  | two c x y =>
    have hc : c = b := h.1.1
    subst c
    exact over_body h.1.2 h.2
  | left m ih => exact ⟨ih h.1, h.2⟩

/-- Projection of a word to the variables not below `k`, in application order. -/
def proj (k : Nat) : W → List Nat
  | .var i => if k ≤ i then [i] else []
  | .one _ | .two _ => []
  | .ap l r => proj k l ++ proj k r

def bodyProj (k : Nat) (s t : W) : Body → List Nat
  | .x => proj k s
  | .y => proj k t
  | .fork l r => bodyProj k s t l ++ bodyProj k s t r

theorem proj_body (k : Nat) (s t : W) (b : Body) :
    proj k (body s t b) = bodyProj k s t b := by
  induction b with
  | x | y => rfl
  | fork _ _ l r => simp only [body, proj, bodyProj, l, r, *]

def hits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: xs => (if i = j then 1 else 0) + hits i xs

theorem hits_append (i : Nat) (xs ys : List Nat) :
    hits i (xs ++ ys) = hits i xs + hits i ys := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih => simp [hits, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem hits_bodyProj (k i : Nat) (s t : W) (b : Body) :
    hits i (bodyProj k s t b) =
      Multiplicity.weight (hits i (proj k s)) (hits i (proj k t)) b := by
  induction b with
  | x => rfl
  | y => rfl
  | fork _ _ l r =>
    simp only [bodyProj, hits_append, Multiplicity.weight, *]

theorem hits_pos_of_mem {i : Nat} {xs : List Nat} (h : i ∈ xs) : 0 < hits i xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [hits]
      omega
    · have p := ih h
      simp [hits]
      omega

theorem hits_eq_zero_of_not_mem {i : Nat} : ∀ xs : List Nat, i ∉ xs → hits i xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hx : i ≠ x := by
      intro e
      exact h (by simp [e])
    have hxs : i ∉ xs := by
      intro e
      exact h (by simp [e])
    simp [hits, hx, hits_eq_zero_of_not_mem xs hxs]

theorem nodup_hits_le_one {i : Nat} {xs : List Nat} (h : xs.Nodup) : hits i xs ≤ 1 := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    have h' := List.nodup_cons.mp h
    by_cases e : i = x
    · have z : i ∉ xs := by
        intro hi
        exact h'.1 (by simpa [e] using hi)
      rw [hits, if_pos e, hits_eq_zero_of_not_mem xs z]
      omega
    · have q := ih h'.2
      simp [hits, e] at q ⊢
      omega

theorem proj_up (k : Nat) (s : W) :
    proj (k+1) (s.up 0) = (proj k s).map Nat.succ := by
  induction s with
  | var i =>
    by_cases h : k ≤ i
    · simp [proj, W.up, W.map, h]
    · have h' : ¬ k+1 ≤ i+1 := by omega
      simp [proj, W.up, W.map, h, h']
  | one | two => rfl
  | ap _ _ l r => simp only [up_ap, proj, l, r, List.map_append]

theorem proj_probe (k : Nat) (s : W) :
    proj (k+1) (probe s) = (proj k s).map Nat.succ := by
  change proj (k+1) (s.up 0) ++ proj (k+1) (.var 0) = _
  rw [proj_up]
  simp [proj]

theorem proj_closed (w : Mix) (k : Nat) : proj k (closed w) = [] := by
  induction w with
  | unary | binary => rfl
  | app _ _ l r => simp only [closed, proj, l, r, List.nil_append]

theorem proj_map_succ_inj {xs ys : List Nat}
    (h : xs.map Nat.succ = ys.map Nat.succ) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      have eh := List.cons.inj h
      have ex : x = y := Nat.succ.inj eh.1
      have er : xs = ys := ih eh.2
      simp [ex, er]

theorem plain_up {s : W} (h : plain s) : plain (s.up 0) := by
  induction s with
  | var => simp [W.up, W.map, plain]
  | one | two => exact h
  | ap _ _ l r => exact ⟨l h.1, r h.2⟩

theorem plain_probe {s : W} (h : plain s) : plain (probe s) :=
  ⟨plain_up h, trivial⟩

theorem nodup_probe {k : Nat} {s : W} (h : (proj k s).Nodup) :
    (proj (k+1) (probe s)).Nodup := by
  change (proj (k+1) (s.up 0) ++ proj (k+1) (.var 0)).Nodup
  rw [proj_up]
  simp only [proj]
  apply List.nodup_append.mpr
  refine ⟨?_, by simp, ?_⟩
  · change List.Pairwise (fun a b => a ≠ b) ((proj k s).map Nat.succ)
    rw [List.pairwise_map]
    exact h.imp (fun hab e => hab (Nat.succ.inj e))
  · intro a ha b hb
    have hb' : b = 0 := by simpa using hb
    rw [hb']
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha
    omega

theorem bodyProj_zero_x {k : Nat} {s t : W} {b : Body}
    (ht : proj k t = [])
    (h : Multiplicity.weight 1 0 b = 0) :
    bodyProj k s t b = [] := by
  induction b with
  | x => simp only [Multiplicity.weight] at h; omega
  | y => simp [bodyProj, ht]
  | fork l r il ir =>
    simp only [bodyProj]
    have hl : Multiplicity.weight 1 0 l = 0 := by
      simp only [Multiplicity.weight] at h
      omega
    have hr : Multiplicity.weight 1 0 r = 0 := by
      simp only [Multiplicity.weight] at h
      omega
    rw [il hl, ir hr]
    rfl

theorem bodyProj_zero_y {k : Nat} {s t : W} {b : Body}
    (hs : proj k s = [])
    (h : Multiplicity.weight 0 1 b = 0) :
    bodyProj k s t b = [] := by
  induction b with
  | x => simp [bodyProj, hs]
  | y => simp only [Multiplicity.weight] at h; omega
  | fork l r il ir =>
    simp only [bodyProj]
    have hl : Multiplicity.weight 0 1 l = 0 := by
      simp only [Multiplicity.weight] at h
      omega
    have hr : Multiplicity.weight 0 1 r = 0 := by
      simp only [Multiplicity.weight] at h
      omega
    rw [il hl, ir hr]
    rfl

theorem bodyProj_one_x {k : Nat} {s t : W} {b : Body}
    (ht : proj k t = []) (h : Multiplicity.weight 1 0 b = 1) :
    bodyProj k s t b = proj k s := by
  induction b with
  | x => rfl
  | y => simp only [Multiplicity.weight] at h; omega
  | fork l r il ir =>
    simp only [bodyProj]
    simp only [Multiplicity.weight] at h
    rcases Nat.eq_zero_or_pos (Multiplicity.weight 1 0 l) with zl | pl
    · have zl' : bodyProj k s t l = [] :=
        bodyProj_zero_x (s := s) (t := t) ht zl
      have hr' : Multiplicity.weight 1 0 r = 1 := by
        omega
      rw [zl', ir hr']
      simp only [List.nil_append]
    · have hl' : Multiplicity.weight 1 0 l = 1 := by omega
      have zr : Multiplicity.weight 1 0 r = 0 := by
        omega
      rw [il hl', bodyProj_zero_x (s := s) (t := t) ht zr]
      simp only [List.append_nil]

theorem bodyProj_one_y {k : Nat} {s t : W} {b : Body}
    (hs : proj k s = []) (h : Multiplicity.weight 0 1 b = 1) :
    bodyProj k s t b = proj k t := by
  induction b with
  | x => simp only [Multiplicity.weight] at h; omega
  | y => rfl
  | fork l r il ir =>
    simp only [bodyProj]
    simp only [Multiplicity.weight] at h
    rcases Nat.eq_zero_or_pos (Multiplicity.weight 0 1 l) with zl | pl
    · have zl' : bodyProj k s t l = [] :=
        bodyProj_zero_y (s := s) (t := t) hs zl
      have hr' : Multiplicity.weight 0 1 r = 1 := by
        omega
      rw [zl', ir hr']
      simp only [List.nil_append]
    · have hl' : Multiplicity.weight 0 1 l = 1 := by
        omega
      have zr : Multiplicity.weight 0 1 r = 0 := by
        omega
      rw [il hl', bodyProj_zero_y (s := s) (t := t) hs zr]
      simp only [List.append_nil]

theorem bodyProj_empty {k : Nat} {s t : W} {b : Body}
    (hs : proj k s = []) (ht : proj k t = []) : bodyProj k s t b = [] := by
  induction b with
  | x => exact hs
  | y => exact ht
  | fork l r il ir =>
    simp only [bodyProj, il, ir]
    rfl

theorem nonerasing_counts {b : Body}
    (hx : 0 < Multiplicity.weight 1 0 b)
    (hy : 0 < Multiplicity.weight 0 1 b) :
    (Multiplicity.weight 1 0 b = 1 ∨ 1 < Multiplicity.weight 1 0 b) ∧
    (Multiplicity.weight 0 1 b = 1 ∨ 1 < Multiplicity.weight 0 1 b) := by
  constructor <;> omega

theorem weight_mono {a a' c c' : Nat} (ha : a ≤ a') (hc : c ≤ c')
    (b : Body) : Multiplicity.weight a c b ≤ Multiplicity.weight a' c' b := by
  induction b with
  | x => exact ha
  | y => exact hc
  | fork l r il ir =>
    simp only [Multiplicity.weight] at *
    omega

theorem move_proj {b : Body}
    (hx : 0 < Multiplicity.weight 1 0 b)
    (hy : 0 < Multiplicity.weight 0 1 b)
    (hn : 1 < Multiplicity.weight 1 0 b ∨ 1 < Multiplicity.weight 0 1 b)
    {s t : W} (m : Move s t) (hs : over b s)
    (nd : (proj k t).Nodup) :
    proj k s = proj k t := by
  induction m generalizing k with
  | one a x => exact hs.1.elim
  | two c x y =>
    have hb : c = b := hs.1.1
    subst c
    change proj k (.ap (.ap (.two b) x) y) = proj k (body x y b)
    simp only [proj]
    rw [proj_body] at nd ⊢
    have ndf (i : Nat) := nodup_hits_le_one (i := i) nd
    have formula (i : Nat) :
        hits i (bodyProj k x y b) =
          Multiplicity.weight (hits i (proj k x)) (hits i (proj k y)) b :=
      hits_bodyProj k i x y b
    have empty_x : 1 < Multiplicity.weight 1 0 b → proj k x = [] := by
      intro large
      by_cases empty : proj k x = []
      · exact empty
      · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ empty
        have pos : 0 < hits i (proj k x) := hits_pos_of_mem hi
        have bad := ndf i
        rw [formula] at bad
        have low : Multiplicity.weight 1 0 b ≤
            Multiplicity.weight (hits i (proj k x)) (hits i (proj k y)) b :=
          weight_mono (b := b) (a := 1) (a' := hits i (proj k x))
            (c := 0) (c' := hits i (proj k y)) (by omega) (by omega)
        omega
    have empty_y : 1 < Multiplicity.weight 0 1 b → proj k y = [] := by
      intro large
      by_cases empty : proj k y = []
      · exact empty
      · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ empty
        have pos : 0 < hits i (proj k y) := hits_pos_of_mem hi
        have bad := ndf i
        rw [formula] at bad
        have low : Multiplicity.weight 0 1 b ≤
            Multiplicity.weight (hits i (proj k x)) (hits i (proj k y)) b :=
          weight_mono (b := b) (a := 0) (a' := hits i (proj k x))
            (c := 1) (c' := hits i (proj k y)) (by omega) (by omega)
        omega
    rcases hn with large_x | large_y
    · have ex : proj k x = [] := empty_x large_x
      rcases (nonerasing_counts hx hy).2 with linear_y | large_y'
      · rw [ex, bodyProj_one_y ex linear_y]
        simp only [List.nil_append]
      · have ey : proj k y = [] := empty_y large_y'
        rw [ex, bodyProj_empty ex ey]
        simp only [List.nil_append, List.append_nil, ey]
    · have ey : proj k y = [] := empty_y large_y
      rcases (nonerasing_counts hx hy).1 with linear_x | large_x'
      · rw [ey, bodyProj_one_x ey linear_x]
        simp only [List.nil_append, List.append_nil]
      · have ex : proj k x = [] := empty_x large_x'
        rw [ey, bodyProj_empty ex ey]
        simp only [List.nil_append, List.append_nil, ex]
  | left m ih =>
    have e := ih hs.1 (List.nodup_append.mp nd).1
    simp only [proj, e]

theorem order {b : Body}
    (hx : 0 < Multiplicity.weight 1 0 b)
    (hy : 0 < Multiplicity.weight 0 1 b)
    (hn : 1 < Multiplicity.weight 1 0 b ∨ 1 < Multiplicity.weight 0 1 b)
    {s t : W} (h : J s t) (hs : over b s) (ht : plain t)
    (nd : (proj k t).Nodup) : proj k s = proj k t := by
  induction h generalizing k with
  | var => rfl
  | split _ _ l r =>
    obtain ⟨sl, sr⟩ := hs
    obtain ⟨tl, tr⟩ := ht
    rw [proj, proj, l sl tl (List.nodup_append.mp nd).1,
      r sr tr (List.nodup_append.mp nd).2.1]
  | first m _ ih =>
    have eih := ih (over_move hs m) ht nd
    have nd' := eih ▸ nd
    have em := move_proj hx hy hn m hs nd'
    exact em.trans eih
  | second m _ _ => exact (Multiplicity.still m ht).elim
  | @test s t guard _ ih =>
    rcases guard with ready | ready
    · have e := ih (k := k+1) (over_probe hs) (plain_probe ht) (nodup_probe nd)
      rw [proj_probe, proj_probe] at e
      exact proj_map_succ_inj e
    · exact False.elim (by cases ready <;> simp [plain] at ht)

theorem no_nonlinear_reversal {b : Body} {w : Mix}
    (hx : 0 < Multiplicity.weight 1 0 b)
    (hy : 0 < Multiplicity.weight 0 1 b)
    (hn : 1 < Multiplicity.weight 1 0 b ∨ 1 < Multiplicity.weight 0 1 b)
    (hw : overMix b w) : ¬ Equal w (.binary reverseBody) := by
  intro eq
  have h := (mixed_iff _ _).mp eq
  have hxy := J.split (J.split h (.var 1)) (.var 0)
  have q : J
      (.ap (.ap (.two reverseBody) (.var 1)) (.var 0))
      (.ap (.var 0) (.var 1)) :=
    .first (.two reverseBody _ _) (Traces.same _)
  have rev : J
      (.ap (.ap (closed w) (.var 1)) (.var 0))
      (.ap (.var 0) (.var 1)) := Traces.chain hxy q
  have e := order (k := 0) hx hy hn rev
    ⟨⟨over_closed b w hw, trivial⟩, trivial⟩
    ⟨trivial, trivial⟩
    (by simp [proj])
  simp only [proj] at e
  rw [proj_closed] at e
  simp [proj] at e

theorem count_body (i : Nat) (s t : W) (b : Body) :
    count i (body s t b) =
      Multiplicity.weight (count i s) (count i t) b := by
  induction b with
  | x => rfl
  | y => rfl
  | fork l r il ir =>
    simp only [body, count, Multiplicity.weight, il, ir, Nat.add_mul]

theorem weight_expand (a c : Nat) (b : Body) :
    Multiplicity.weight a c b =
      Multiplicity.weight 1 0 b * a + Multiplicity.weight 0 1 b * c := by
  induction b with
  | x => simp [Multiplicity.weight]
  | y => simp [Multiplicity.weight]
  | fork l r il ir =>
    simp only [Multiplicity.weight, il, ir, Nat.add_mul]
    omega

theorem plain_body (b : Body) : plain (body (.var 1) (.var 0) b) := by
  induction b with
  | x | y => trivial
  | fork l r il ir => exact ⟨il, ir⟩

theorem count_closed (w : Mix) (i : Nat) : count i (closed w) = 0 := by
  induction w with
  | unary | binary => rfl
  | app _ _ l r => simp only [closed, count, l, r, Nat.zero_add]

theorem linear_move_count {b : Body}
    (hx : Multiplicity.weight 1 0 b = 1)
    (hy : Multiplicity.weight 0 1 b = 1)
    {s t : W} (m : Move s t) (hs : over b s) (i : Nat) :
    count i s = count i t := by
  induction m with
  | one a x => exact hs.1.elim
  | two c x y =>
    have hc : c = b := hs.1.1
    subst c
    change count i (.ap (.ap (.two b) x) y) = count i (body x y b)
    simp only [count, Nat.zero_add]
    rw [count_body]
    rw [weight_expand, hx, hy]
    simp
  | left m ih =>
    simp only [count]
    rw [ih hs.1]

theorem linear_count {b : Body}
    (hx : Multiplicity.weight 1 0 b = 1)
    (hy : Multiplicity.weight 0 1 b = 1)
    {s t : W} (h : J s t) (hs : over b s) (ht : plain t) (i : Nat) :
    count i s = count i t := by
  induction h generalizing i with
  | var => rfl
  | split _ _ l r =>
    rw [count, count, l hs.1 ht.1 i, r hs.2 ht.2 i]
  | first m _ ih =>
    exact (linear_move_count hx hy m hs i).trans (ih (over_move hs m) ht i)
  | second m _ _ => exact (Multiplicity.still m ht).elim
  | @test s t guard _ ih =>
    rcases guard with ready | ready
    · have e := ih (i := i+1) (over_probe hs) (plain_probe ht)
      have sl := (Multiplicity.shift s i 0).1
      have tl := (Multiplicity.shift t i 0).1
      simpa [probe, count, sl, tl] using e
    · exact False.elim (by cases ready <;> simp [plain] at ht)

/- A linear non-erasing source cannot produce a nonlinear binary letter. -/
theorem no_linear_nonlinear {b c : Body} {w : Mix}
    (hx : Multiplicity.weight 1 0 b = 1)
    (hy : Multiplicity.weight 0 1 b = 1)
    (hc : 1 < Multiplicity.weight 1 0 c ∨ 1 < Multiplicity.weight 0 1 c)
    (hw : overMix b w) : ¬ Equal w (.binary c) := by
  intro eq
  have h := (mixed_iff _ _).mp eq
  have hxy := J.split (J.split h (.var 1)) (.var 0)
  have q : J
      (.ap (.ap (.two c) (.var 1)) (.var 0))
      (body (.var 1) (.var 0) c) :=
    .first (.two c _ _) (Traces.same _)
  have hbody := Traces.chain hxy q
  have source : over b
      (.ap (.ap (closed w) (.var 1)) (.var 0)) :=
    ⟨⟨over_closed b w hw, trivial⟩, trivial⟩
  have target : plain (body (.var 1) (.var 0) c) := plain_body _
  rcases hc with large_x | large_y
  · have e := linear_count hx hy hbody source target 1
    have es : count 1
        (.ap (.ap (closed w) (.var 1)) (.var 0)) = 1 := by
      simp [count, count_closed]
    have et : count 1 (body (.var 1) (.var 0) c) =
        Multiplicity.weight 1 0 c := by
      simp [count_body, count]
    rw [es, et] at e
    omega
  · have e := linear_count hx hy hbody source target 0
    have es : count 0
        (.ap (.ap (closed w) (.var 1)) (.var 0)) = 1 := by
      simp [count, count_closed]
    have et : count 0 (body (.var 1) (.var 0) c) =
        Multiplicity.weight 0 1 c := by
      simp [count_body, count]
    rw [es, et] at e
    omega

end FrontierResearch.SoleOrder
