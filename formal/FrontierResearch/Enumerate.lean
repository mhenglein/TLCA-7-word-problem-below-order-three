import FrontierResearch.Traces

/-! A total predicate for all pairs, with no bound on the witness.
Failure at one depth is inconclusive. -/
namespace FrontierResearch.Enumerate
open Head Lambda

def root : W → W → List W
  | .one a, x => [a.fill W.ap x]
  | .ap (.two b) x, y => [body x y b]
  | .var _, _ | .two _, _ | .ap (.one _) _, _ | .ap (.var _) _, _
  | .ap (.ap _ _) _, _ => []

def moves : W → List W
  | .ap l r => root l r ++ (moves l).map (fun u => .ap u r)
  | .one _ | .two _ | .var _ => []

theorem moves_iff {s t : W} : t ∈ moves s ↔ Move s t := by
  constructor
  · induction s generalizing t with
    | one | two | var => simp [moves]
    | ap l r ih _ =>
      simp only [moves, List.mem_append, List.mem_map]
      rintro (m | ⟨_,h,rfl⟩)
      · unfold root at m
        split at m
        · cases List.mem_singleton.mp m; exact .one _ _
        · cases List.mem_singleton.mp m; exact .two _ _ _
        all_goals cases m
      · exact .left (ih h)
  · intro h
    induction h with
    | one | two => simp [moves, root]
    | left _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def ready : W → Bool
  | .one _ | .two _ | .ap (.two _) _ => true
  | .var _ | .ap (.var _) _ | .ap (.one _) _ | .ap (.ap _ _) _ => false

theorem ready_iff {s : W} : ready s = true ↔ Ready s := by
  constructor
  · intro h
    unfold ready at h
    split at h
    · exact .one _
    · exact .two _
    · exact .partialTwo _ _
    all_goals cases h
  · intro h; cases h <;> rfl

def parts (f : W → W → Bool) : W → W → Bool
  | .var i, .var j => i == j
  | .ap a b, .ap c d => f a c && f b d
  | .one _, _ | .two _, _ => false
  | .var _, .one _ | .var _, .two _ | .var _, .ap _ _ => false
  | .ap _ _, .var _ | .ap _ _, .one _ | .ap _ _, .two _ => false

def check : Nat → W → W → Bool
  | 0, _, _ => false
  | k+1, s, t =>
      parts (check k) s t ||
      (moves s).any (fun u => check k u t) ||
      (moves t).any (fun v => check k s v) ||
      ((ready s || ready t) && check k (probe s) (probe t))

theorem one_more (k : Nat) (s t : W) :
    check (k+1) s t = true ↔
      ((parts (check k) s t = true ∨ ∃ u, Move s u ∧ check k u t = true) ∨
        ∃ v, Move t v ∧ check k s v = true) ∨
      (Ready s ∨ Ready t) ∧ check k (probe s) (probe t) = true := by
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, moves_iff, ready_iff]

theorem sound {k : Nat} {s t} (e : check k s t = true) : J s t := by
  induction k generalizing s t with
  | zero => cases e
  | succ k ih =>
    rcases (one_more k s t).mp e with (((m|⟨_,h,v⟩)|⟨_,h,v⟩)|⟨h,v⟩)
    · unfold parts at m
      split at m
      · cases eq_of_beq m; exact .var _
      · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp m
        exact .split (ih a) (ih b)
      all_goals cases m
    · exact .first h (ih v)
    · exact .second h (ih v)
    · exact .test h (ih v)

theorem eventual {s t} (h : J s t) : ∃ k, ∀ n, k ≤ n → check n s t = true := by
  induction h with
  | var =>
    refine ⟨1, ?_⟩
    rintro (_|k) h
    · omega
    exact (one_more _ _ _).mpr (.inl (.inl (.inl (by simp [parts]))))
  | split _ _ l r =>
    obtain ⟨i,a⟩ := l
    obtain ⟨j,b⟩ := r
    refine ⟨max i j+1, ?_⟩
    rintro (_|k) h
    · omega
    apply (one_more k _ _).mpr
    exact .inl (.inl (.inl (Bool.and_eq_true_iff.mpr ⟨a k (by omega), b k (by omega)⟩)))
  | first p _ ih =>
    obtain ⟨i,a⟩ := ih
    refine ⟨i+1, ?_⟩
    rintro (_|k) h
    · omega
    exact (one_more _ _ _).mpr (.inl (.inl (.inr ⟨_,p,a k (by omega)⟩)))
  | second p _ ih =>
    obtain ⟨i,a⟩ := ih
    refine ⟨i+1, ?_⟩
    rintro (_|k) h
    · omega
    exact (one_more _ _ _).mpr (.inl (.inr ⟨_,p,a k (by omega)⟩))
  | test p _ ih =>
    obtain ⟨i,a⟩ := ih
    refine ⟨i+1, ?_⟩
    rintro (_|k) h
    · omega
    exact (one_more _ _ _).mpr (.inr ⟨p,a k (by omega)⟩)

def accepts (s t : Mix) (k : Nat) := check k (closed s) (closed t)

theorem equal_iff (s t : Mix) : Equal s t ↔ ∃ k, accepts s t k = true := by
  rw [Traces.mixed_iff]
  refine ⟨fun h => ?_, fun ⟨_,e⟩ => sound e⟩
  obtain ⟨k,hk⟩ := eventual h
  exact ⟨k,hk k (Nat.le_refl _)⟩

theorem eta : accepts A I 6 = true := by decide

theorem never (i k : Nat) : check k (Traces.growing i) (closed (.app M M)) = false :=
  Bool.eq_false_iff.mpr (fun e => Traces.growing_negative i (sound e))

end FrontierResearch.Enumerate
