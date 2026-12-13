import FrontierResearch.Shift
import FrontierResearch.Orbit

/-! Equality of two recursive calls with at least one output per update.
The common count and all earlier outputs matter. -/
namespace FrontierResearch.History
open Lambda Head Traces Shift Orbit Orbit.Program

variable (p : Program)

/-- Each side must already have an extra argument. Neither side is
ready, so a proof can only advance the heads or split the applications. -/
theorem last (e : J s t)
    (l : s = attach (p.call u) (x :: a)) (r : t = attach (p.call v) (y :: b)) : J x y := by
  induction e generalizing u a v b with
  | var => cases l
  | split _ right =>
    cases l
    cases r
    exact right
  | first m _ ih =>
    subst_vars
    exact ih (a := a ++ p.emit u)
      (m.deterministic (p.step_list u (x :: a))) rfl
  | second m _ ih =>
    subst_vars
    exact ih (b := b ++ p.emit v)
      rfl (m.deterministic (p.step_list v (y :: b)))
  | test ready =>
    subst_vars
    exact (ready.elim (fun k => k.stuck (p.step_list u (x :: a)))
      (fun k => k.stuck (p.step_list v (y :: b)))).elim

def Absorbs := ∃ w a, J p.root (attach (p.call w) a)

/-- If the partial root equals even one call, its last output must
return its input. No syntactic test of the output tree is assumed. -/
theorem returns (h : Absorbs p) (o : p.outputs = c :: cs) (w : W) :
    J (body p.atom w c) w := by
  obtain ⟨s,a,e⟩ := h
  have expanded : J (attach (p.call (p.next w)) (p.emit w)) (.ap (attach (p.call s) a) w) :=
    chain (flip (.first (p.step w) (same _))) (.split e (same w))
  rw [emit, o, List.map_cons] at expanded
  exact last p (a := cs.map (body p.atom w)) (b := a) expanded rfl rfl

theorem injective (h : Absorbs p) (ne : p.outputs ≠ []) (e : J (p.call u) (p.call v)) :
    J u v := by
  cases o : p.outputs with
  | nil => exact (ne o).elim
  | cons c cs =>
    have a := chain (flip (.first (p.step u) (same _))) (chain e (.first (p.step v) (same _)))
    simp only [emit, o, List.map_cons] at a
    exact chain (flip (returns p h o u)) (chain (last p a rfl rfl) (returns p h o v))

/-- Advance independently to equal states and agreeing lists.
The indices here count actual steps on the two respective sides. -/
def Matches (u : W) (a : List W) (v : W) (b : List W) :=
  ∃ m n, J (p.state m u) (p.state n v) ∧ Agree (a ++ p.log m u) (b ++ p.log n v)

theorem match_lists (distinct : ¬Absorbs p) (e : J s t)
    (l : s = attach (p.call u) a) (r : t = attach (p.call v) b) : Matches p u a v b := by
  induction e generalizing u a v b with
  | var => cases a <;> cases l
  | first h _ ih =>
    subst_vars
    obtain ⟨m,n,g,k⟩ := ih (h.deterministic (p.step_list u a)) rfl
    exact ⟨m+1,n,g,by simpa only [log,List.append_assoc] using k⟩
  | second h _ ih =>
    subst_vars
    obtain ⟨m,n,g,k⟩ := ih rfl (h.deterministic (p.step_list v b))
    exact ⟨m,n+1,g,by simpa only [log,List.append_assoc] using k⟩
  | test ready =>
    subst_vars
    exact (ready.elim (fun k => k.stuck (p.step_list u a))
      (fun k => k.stuck (p.step_list v b))).elim
  | split left right ih _ =>
    cases a <;> cases b <;> cases l <;> cases r
    · exact ⟨0,0,right,.nil⟩
    · exact (distinct ⟨_,_,left⟩).elim
    · exact (distinct ⟨_,_,flip left⟩).elim
    · obtain ⟨m,n,g,k⟩ := ih rfl rfl
      exact ⟨m,n,g,.cons right k⟩

/-- A nonempty block forces equal counts and matching earlier output blocks.
When the root absorbs a call, the initial states already agree. -/
theorem history_iff (ne : p.outputs ≠ []) (u v) :
    J (p.call u) (p.call v) ↔
    ∃ n, J (p.state n u) (p.state n v) ∧
      ∀ j, j < n → Agree (p.emit (p.state j u)) (p.emit (p.state j v)) := by
  constructor
  · intro e
    by_cases h : Absorbs p
    · exact ⟨0,injective p h ne e,by intros; omega⟩
    obtain ⟨m,n,g,k⟩ := match_lists p (a := []) (b := []) h e rfl rfl
    have len : m * p.outputs.length = n * p.outputs.length := by
      simpa only [List.nil_append, log_length] using k.length_eq
    have pos : 0 < p.outputs.length := by
      cases o : p.outputs with
      | nil => exact (ne o).elim
      | cons => exact Nat.succ_pos _
    have eq := Nat.eq_of_mul_eq_mul_right pos len
    subst n
    exact ⟨m,g,(p.log_iff m u v).mp k⟩
  · rintro ⟨n,g,h⟩
    have a := (p.log_iff n u v).mpr h
    exact chain (p.advance n u []) (chain (a.apply (.split (same _) g)) (flip (p.advance n v [])))

theorem emit_iff (s t) :
    Agree (p.emit s) (p.emit t) ↔
    ∀ c ∈ p.outputs, Convert (body p.atom s c).term (body p.atom t c).term := by
  unfold emit
  generalize p.outputs = cs
  induction cs with
  | nil => exact ⟨by simp,fun _ => .nil⟩
  | cons c cs ih =>
    rw [List.map_cons,List.map_cons]
    constructor
    · intro h
      cases h with
      | cons e a =>
        intro d m
        rcases List.mem_cons.mp m with rfl | i
        · exact e.sound
        · exact ih.mp a _ i
    · intro h
      exact .cons (complete (h c (by simp))) (ih.mpr fun d i => h d (List.mem_cons_of_mem c i))

/-- Full conversion of the original mixed inputs. At time j every
output is computed from the state before the next update. -/
theorem history_mixed (ne : p.outputs ≠ []) (u v : Mix) :
    Equal (p.input u) (p.input v) ↔
    ∃ n, Convert (p.state n (closed u)).term (p.state n (closed v)).term ∧
      ∀ j, j < n → ∀ c ∈ p.outputs,
        Convert (body p.atom (p.state j (closed u)) c).term
          (body p.atom (p.state j (closed v)) c).term := by
  rw [mixed_iff]
  change J (p.call (closed u)) (p.call (closed v)) ↔ _
  rw [history_iff p ne]
  simp only [emit_iff, open_iff]

/-- One update collapses all states. Its only output is constant too. -/
theorem constant_output (s t : Mix) :
    let q : Program := ⟨.x,[.x]⟩
    Equal (q.input s) (q.input t) := by
  intro q
  apply (mixed_iff _ _).mpr
  apply (history_iff q (by decide) (closed s) (closed t)).mpr
  refine ⟨1,same q.atom,?_⟩
  intro j _
  exact .cons (same q.atom) .nil

/-- The updated arguments coincide but a previous output remembers
the inputs. The final, constant argument alone would miss this. -/
theorem earlier_output :
    let q : Program := ⟨.x,[.x,.y]⟩
    q.next (closed K) = q.next (closed I) ∧ ¬ Equal (q.input K) (q.input I) := by
  intro q
  refine ⟨rfl,fun e => ?_⟩
  have bad : ¬ J (closed K) (closed I) := fun g => binary_negative (chain g (flip eta_control))
  obtain ⟨n,g,k⟩ := (history_iff q (by decide) (closed K) (closed I)).mp ((mixed_iff _ _).mp e)
  cases n with
  | zero => exact bad g
  | succ n =>
    exact bad (complete ((emit_iff q _ _).mp (k 0 (by omega)) .y (by simp [q])))

/-- The exception in the alignment proof actually occurs. For
P x y = (x x) x y the unsaturated R equals R P by a probe. -/
theorem absorbs_example :
    let q : Program := ⟨.x,[.y]⟩
    Absorbs q ∧ ∀ s t, J (q.call s) (q.call t) ↔ J s t := by
  intro q
  have h : Absorbs q :=
    ⟨q.atom,[],.test (.inl (.partialTwo _ _)) (.first (q.step (.var 0)) (same _))⟩
  exact ⟨h,fun _ _ => ⟨injective q h (by decide),.split (same _)⟩⟩

/-- A diagonal update meets its own successor with independent counts. -/
theorem delayed (s : Mix) :
    let q : Program := ⟨.fork .y .y,[]⟩
    Equal (q.input s) (q.input (.app s s)) := by
  intro q
  apply (q.independent_mixed rfl _ _).mpr
  exact ⟨1,0,.path (.refl _)⟩

private theorem k_distinct : ¬ J (closed K) (closed (.app K K)) := by
  intro e
  have h := J.split (J.split (J.split e (J.var 0)) (J.var 1)) (J.var 0)
  have l : J (.ap (.ap (.ap (closed K) (.var 0)) (.var 1)) (.var 0))
      (.ap (.var 0) (.var 0)) :=
    .first (.left (.two .x _ _)) (same _)
  have r : J (.ap (.ap (.ap (closed (.app K K)) (.var 0)) (.var 1)) (.var 0))
      (.var 1) :=
    .first (.left (.left (.two .x _ _))) (.first (.two .x _ _) (.var _))
  have bad := chain (flip l) (chain h r)
  cases bad with
  | first m => cases m with | left m => cases m
  | second m => cases m
  | test a => rcases a with a | a <;> cases a

/-- The same update, now with a final argument recording the count.
K and K K exchange places after each update. -/
theorem different_times :
    let q : Program := ⟨.fork .y .y,[.x]⟩
    ¬ Equal (q.input K) (q.input (.app K K)) := by
  intro q e
  let k := closed K
  let d := closed (.app K K)
  have cycle : J (q.next d) k := .first (.two .x k d) (same k)
  have swap (n) : J (q.state n k) (q.state n d) → False := by
    induction n with
    | zero => exact k_distinct
    | succ n ih =>
      have map (j : Nat) (s t) (a : J s t) : J (q.state j s) (q.state j t) := by
        induction j generalizing s t with
        | zero => exact a
        | succ j h => exact h _ _ (.split a a)
      exact fun a => ih (flip (chain a (map n _ _ cycle)))
  obtain ⟨n,g,_⟩ := (history_iff q (by decide) k d).mp ((mixed_iff _ _).mp e)
  exact swap n g

end FrontierResearch.History
