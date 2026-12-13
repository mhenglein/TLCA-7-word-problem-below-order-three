import FrontierResearch.Erasure

/-! Reuse just two names. A probe merges old names only after an
independent proof on each word that all but the same one can be erased. -/
namespace FrontierResearch.Two
open Lambda Head ReadyBound Separate Shift Erasure

def check (d : Fin 2) (s : W) := rename (mark d.val) s
def ask (s : W) := probe (rename (allAs 0) s)

inductive D : W → W → Prop where
  | var (i : Nat) : D (.var i) (.var i)
  | split : D s t → D u v → D (.ap s u) (.ap t v)
  | first : Move s u → D u t → D s t
  | second : Move t v → D s v → D s t
  | test (d : Fin 2) : Ready s ∨ Ready t →
      E (check d s) → E (check d t) → D (ask s) (ask t) → D s t

abbrev Bounded (s : W) := Uses (· < 2) s

theorem bounded_closed (s : Mix) : Bounded (closed s) := by
  induction s with
  | unary | binary => trivial
  | app _ _ l r => exact ⟨l,r⟩

theorem bounded_step (b : Bounded s) (m : Move s t) : Bounded t :=
  b.step (move_weak m)

theorem bounded_parts (b : Bounded (.ap s t)) : Bounded s ∧ Bounded t := b

theorem bounded_check (d : Fin 2) (s) : Bounded (check d s) := by
  induction s with
  | var i =>
    change mark d.val i < 2
    unfold mark
    split <;> decide
  | one | two => trivial
  | ap _ _ l r => exact ⟨l,r⟩

theorem bounded_extra (b : Bounded s) : Bounded (.ap s (.var 1)) :=
  ⟨b,by change 1 < 2; decide⟩

theorem bounded_ask (s) : Bounded (ask s) := by
  refine ⟨?_,by change 0 < 2; decide⟩
  induction s with
  | var => change 1 < 2; decide
  | one | two => trivial
  | ap _ _ l r => exact ⟨l,r⟩

theorem D.sound (p : D s t) : J s t := by
  induction p with
  | var => exact .var _
  | split _ _ l r => exact .split l r
  | first m _ ih => exact .first m ih
  | second m _ ih => exact .second m ih
  | test d _ l r _ ih =>
    have e := renamed ih.unprobe (allAs d.val)
    rw [compose,compose] at e
    exact chain (keep l) (chain e (flip (keep r)))

theorem marks (a : Reach s) (r : Ready s) (p : J s t) (k : Nat → Fin 2) :
    ∃ d, E (check d (rename (fun i => (k i).val) s)) ∧
      E (check d (rename (fun i => (k i).val) t)) := by
  obtain ⟨i,u,pathU,h⟩ := ready_small a r
  let f := fun j => (k j).val
  have b : Uses (fun j => mark (k i).val j = 1) (rename f u) := by
    clear pathU
    induction u with
    | var j =>
      change j = i at h
      subst j
      change mark (k i).val (k i).val = 1
      simp [mark]
    | one | two => trivial
    | ap _ _ l r => exact ⟨l h.1,r h.2⟩
  have q := flip (path pathU)
  exact ⟨k i, extract (renamed q f) b, extract (renamed (chain q p) f) b⟩

def old : Nat → Fin 2
  | 0 => 0
  | _+1 => 1

theorem collapse (k : Nat → Fin 2) (s) :
    rename (fun i => (old i).val) (probe s) = ask (rename (fun i => (k i).val) s) := by
  unfold ask
  rw [compose]
  have h : (fun i => (old i).val) = extend (allAs 0) := by
    funext i
    cases i <;> rfl
  rw [h, rename_probe]
  rfl

theorem mapped (p : J s t) (a : Reach s) (b : Reach t) (k : Nat → Fin 2) :
    D (rename (fun i => (k i).val) s) (rename (fun i => (k i).val) t) := by
  induction p generalizing k with
  | var => exact .var _
  | split _ _ il ir => exact .split (il a.left b.left k) (ir a.right b.right k)
  | first m _ ih => exact .first (m.map _) (ih (a.move m) b k)
  | second m _ ih => exact .second (m.map _) (ih a (b.move m) k)
  | @test s t r p ih =>
    have q := ih a.probe b.probe old
    rw [collapse k, collapse k] at q
    have orig := p.unprobe
    rcases r with l | r
    · obtain ⟨d,x,y⟩ := marks a l orig k
      exact .test d (.inl (l.map _)) x y q
    · obtain ⟨d,y,x⟩ := marks b r (flip orig) k
      exact .test d (.inr (r.map _)) x y q

theorem reached_iff (a : Reach s) (b : Reach t) (l : Bounded s) (r : Bounded t) :
    D s t ↔ Convert s.term t.term := by
  refine ⟨fun e => e.sound.sound,fun e => ?_⟩
  have fixed (w) (p : Bounded w) : rename (fun i => (old i).val) w = w := by
    induction w with
    | var i =>
      change i < 2 at p
      match i with
      | 0 | 1 => rfl
      | n+2 => omega
    | one | two => rfl
    | ap _ _ il ir =>
      change W.ap (rename _ _) (rename _ _) = _
      rw [il p.1,ir p.2]
  have h := mapped (Traces.complete e) a b old
  rw [fixed _ l, fixed _ r] at h
  exact h

theorem mixed_iff (s t : Mix) : Equal s t ↔ D (closed s) (closed t) := by
  rw [reached_iff (.initial _) (.initial _) (bounded_closed _) (bounded_closed _),
    closed_term, closed_term]
  rfl

/-- Failed erasure tests and failed comparisons, with no assumption
that either set has an effective description. -/
structure Blocks (N : W → Prop) (F : W → W → Prop) : Prop where
  yes : ¬ N (.var 1)
  parts : ∀ {s t}, N (.ap s t) → N s ∨ N t
  move : ∀ {s t}, N s → Move s t → N t
  extra : ∀ {s}, N s → Ready s → N (.ap s (.var 1))
  var : ∀ i, ¬ F (.var i) (.var i)
  split : ∀ {s t u v}, F (.ap s u) (.ap t v) → F s t ∨ F u v
  first : ∀ {s u t}, F s t → Move s u → F u t
  second : ∀ {s t v}, F s t → Move t v → F s v
  test : ∀ {s t}, F s t → Ready s ∨ Ready t →
    ∀ d, N (check d s) ∨ N (check d t) ∨ F (ask s) (ask t)

theorem Blocks.excludesE (b : Blocks N F) (h : E s) : ¬ N s := by
  induction h with
  | yes => exact b.yes
  | split _ _ l r => exact fun e => (b.parts e).elim l r
  | head m _ ih => exact fun e => ih (b.move e m)
  | test r _ ih => exact fun e => ih (b.extra e r)

theorem Blocks.excludes (b : Blocks N F) (h : D s t) : ¬ F s t := by
  induction h with
  | var => exact b.var _
  | split _ _ l r => exact fun e => (b.split e).elim l r
  | first m _ ih => exact fun e => ih (b.first e m)
  | second m _ ih => exact fun e => ih (b.second e m)
  | test d r l u _ ih =>
    intro e
    exact (b.test e r d).elim (b.excludesE l) (fun h => h.elim (b.excludesE u) ih)

theorem blocked_iff (s t : Mix) :
    ¬ Equal s t ↔ ∃ N F, Blocks N F ∧ F (closed s) (closed t) := by
  rw [mixed_iff]
  constructor
  · intro h
    refine ⟨fun x => ¬ E x, fun x y => ¬ D x y, ?_, h⟩
    constructor
    · exact fun e => e .yes
    · intro x y e
      by_cases a : E x
      · exact .inr fun p => e (.split a p)
      · exact .inl a
    · exact fun e m h => e (.head m h)
    · exact fun e r h => e (.test r h)
    · exact fun _ e => e (.var _)
    · intro x y u v e
      by_cases a : D x y
      · exact .inr fun p => e (.split a p)
      · exact .inl a
    · exact fun e m h => e (.first m h)
    · exact fun e m h => e (.second m h)
    · intro x y e r d
      by_cases a : E (check d x)
      · by_cases c : E (check d y)
        · exact .inr (.inr fun p => e (.test d r a c p))
        · exact .inr (.inl c)
      · exact .inl a
  · rintro ⟨_,_,b,e⟩ p
    exact b.excludes p e

theorem eta_control : D (closed A) (closed I) :=
  (mixed_iff _ _).mp eta_example

def hide (i : Nat) := W.ap (closed K) (.var i)

/-- Merging alone would incorrectly identify these two words. -/
theorem illegal_merge :
    D (ask (hide 0)) (ask (hide 1)) ∧ ¬ D (hide 0) (hide 1) := by
  constructor
  · exact .first (.two .x _ _) (.second (.two .x _ _) (.var _))
  · intro p
    have k (i : Nat) : J (.ap (hide i) (.var 0)) (.var i) :=
      .first (.two .x _ _) (.var _)
    have e := chain (flip (k 0)) (chain (.split p.sound (J.var 0)) (k 1))
    cases e with
    | first m | second m => cases m
    | test r => cases r with | inl a | inr a => cases a

def both := W.ap (.var 0) (.var 1)

theorem bad_marks (d : Fin 2) : ¬ E (check d both) := by
  have bad : ¬ E (.var 0) := by
    intro p
    cases p with
    | head m => cases m
    | test r => cases r
  intro p
  change E (.ap (.var (mark d.val 0)) (.var (mark d.val 1))) at p
  cases p with
  | split l r =>
    by_cases h : 0 = d.val
    · exact bad (by simpa only [← h, mark, if_neg (by decide : (1 : Nat) ≠ 0)] using r)
    · exact bad (by simpa only [mark, if_neg h] using l)
  | head m => cases m with | left k => cases k
  | test r => cases r

/-- The converse on all bounded open words fails, even at one eta step. -/
theorem open_counterexample :
    ∃ s t, Bounded s ∧ Bounded t ∧ Convert s.term t.term ∧ ¬ D s t := by
  have b : Bounded both := ⟨by change 0 < 2; decide, by change 1 < 2; decide⟩
  refine ⟨.ap (closed A) both,both,⟨bounded_closed _,b⟩,b,?_,?_⟩
  · exact (chain (J.split Traces.eta_control (same both))
      (J.first (.one .x both) (same both))).sound
  · intro p
    cases p with
    | split l _ =>
      have no : ¬ J (closed I) (.var 0) := by
        intro q
        have r := chain (flip (J.first (.one .x (.var 1)) (J.var 1))) (J.split q (.var 1))
        cases r with
        | first m => cases m
        | second m => cases m with | left k => cases k
        | test r => rcases r with a | a <;> cases a
      exact no (chain (flip Traces.eta_control) l.sound)
    | first m => exact (Ready.partialTwo _ _).stuck m
    | second m => cases m with | left k => cases k
    | test d _ _ r _ => exact bad_marks d r

end FrontierResearch.Two
