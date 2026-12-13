import FrontierResearch.SoleRank

/-! The update may contain both variables. If it starts with y and has
a nonempty spine then only bounded relative times need be compared. -/
namespace FrontierResearch.SoleClock
open Lambda Head Traces Orbit SoleRank

/-- Follow d left edges and reach the second parameter. -/
inductive FromY : Body → Nat → Prop
  | here : FromY .y 0
  | more : FromY a d → FromY (.fork a c) (d+1)

variable {b a : Body} {d i j : Nat} {s t : W}

theorem next_ok (h : Uses b s) : Uses b ((loop b).next s) :=
  in_body b (show Uses b (loop b).atom from rfl) h

theorem state_ok (h : Uses b s) (i) : Uses b ((loop b).state i s) := by
  induction i generalizing s with
  | zero => exact h
  | succ _ ih => exact ih (next_ok h)

theorem last (p : Program) (i : Nat) (s : W) :
    p.state (i+1) s = p.next (p.state i s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih (p.next s)

theorem nonbare (h : FromY b (d+1)) (s) : 0 < rank ((loop b).next s) := by
  cases h
  exact ap_pos _ _

theorem plus (h : FromY a d) (p : 0 < rank s) (u : W) :
    rank (body u s a) = rank s + d := by
  induction h with
  | here => rfl
  | more _ ih =>
    simp only [body, rank, ih]
    rw [if_neg (by omega)]
    omega

theorem deep_of (h : FromY a d) (p : Deep s) (u : W) : Deep (body u s a) := by
  induction h with
  | here => exact p
  | more _ ih => exact extend ih _

theorem cancel (h : FromY a d) (l : Deep s) (r : Deep t) (p : Uses b s) (q : Uses b t)
    (e : J (body (loop b).atom s a) (body (loop b).atom t a)) : J s t := by
  induction h with
  | here => exact e
  | @more a d c h ih =>
    have k : Uses b (loop b).atom := rfl
    exact ih (strip e rfl rfl (deep_of h l _) (deep_of h r _)
      (in_body a k p) (in_body a k q)).1

theorem second (h : FromY b (d+1)) (p : 0 < rank s) : Deep ((loop b).next s) := by
  cases h with
  | @more a _ c k =>
    have hp := plus k p (loop (.fork a c)).atom
    have pos : 0 < rank (body (loop (.fork a c)).atom s a) := by omega
    change Deep (.ap (body (loop (.fork a c)).atom s a) _)
    generalize body (loop (.fork a c)).atom s a = w at pos ⊢
    cases w with
    | ap => exact .mk _ _ _
    | _ => exact (Nat.lt_irrefl _ pos).elim

theorem deep (h : FromY b (d+1)) (p : 2 ≤ i) (s) : Deep ((loop b).state i s) := by
  match i with
  | 0 | 1 => omega
  | j+2 =>
    rw [last,last]
    exact second h (nonbare h _)

theorem ranks (h : FromY b (d+1)) (i) (s) :
    rank ((loop b).state (i+1) s) = rank ((loop b).next s) + i * (d+1) := by
  induction i with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]; rfl
  | succ i ih =>
    rw [last]
    have p : 0 < rank ((loop b).state (i+1) s) := by rw [last]; exact nonbare h _
    rw [show rank ((loop b).next ((loop b).state (i+1) s)) = _ from plus h p (loop b).atom,
        ih,Nat.succ_mul,Nat.add_assoc]

theorem clock_le (h : FromY b (d+1)) (i s) : i ≤ rank ((loop b).state i s) := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [ranks h,Nat.mul_succ]
    have := nonbare h s
    omega

/-- Cancel the last simultaneous update once both sources are saturated. -/
theorem shorten (h : FromY b (d+1)) (p : Uses b s) (q : Uses b t)
    (e : J ((loop b).state i s) ((loop b).state j t)) :
    ∃ m n, (m ≤ 2 ∨ n ≤ 2) ∧ J ((loop b).state m s) ((loop b).state n t) := by
  induction i generalizing j with
  | zero => exact ⟨0,j,.inl (by decide),e⟩
  | succ i ih =>
    by_cases short : i+1 ≤ 2 ∨ j ≤ 2
    · exact ⟨_,_,short,e⟩
    cases j with
    | zero => omega
    | succ j =>
      rw [last,last] at e
      exact ih (j := j) (cancel h (deep h (by omega : 2 ≤ i) s)
        (deep h (by omega : 2 ≤ j) t) (state_ok p _) (state_ok q _) e)

def bound (b : Body) (d : Nat) (s t : W) :=
  rank s + rank t + rank ((loop b).next s) + rank ((loop b).next t) + (d+1)

theorem small (h : FromY b (d+1)) (l : i ≤ 2) (s : W) :
    rank ((loop b).state i s) ≤ rank s + rank ((loop b).next s) + (d+1) := by
  match i with
  | 0 => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | 1 => rw [ranks h 0,Nat.zero_mul]; omega
  | 2 => rw [ranks h 1,Nat.one_mul]; omega
  | _+3 => omega

/-- A finite disjunction of residual equalities. This need not decide
the residuals, whose terms can be larger than the initial calls. -/
theorem bounded (h : FromY b (d+1)) (p : Uses b s) (q : Uses b t) :
    J ((loop b).call s) ((loop b).call t) ↔
      ∃ i j, i ≤ bound b d s t ∧ j ≤ bound b d s t ∧ (i ≤ 2 ∨ j ≤ 2) ∧
        J ((loop b).state i s) ((loop b).state j t) := by
  rw [(loop b).empty_iff rfl]
  constructor
  · rintro ⟨i,j,f⟩
    obtain ⟨m,n,k,e⟩ := shorten h p q f
    have eq := SoleRank.invariant e (state_ok p _) (state_ok q _)
    have x := clock_le h m s
    have y := clock_le h n t
    have top : rank ((loop b).state m s) ≤ bound b d s t := by
      unfold bound
      rcases k with a | a
      · have := small h a s
        omega
      · have := small h a t
        omega
    exact ⟨m,n,by omega,by omega,k,e⟩
  · rintro ⟨i,j,_,_,_,e⟩
    exact ⟨i,j,e⟩

theorem comparison (h : FromY b (d+1)) {u v : Mix}
    (p : Uses b (closed u)) (q : Uses b (closed v)) :
    Equal ((loop b).input u) ((loop b).input v) ↔
      ∃ i j, i ≤ bound b d (closed u) (closed v) ∧ j ≤ bound b d (closed u) (closed v) ∧
        (i ≤ 2 ∨ j ≤ 2) ∧
        Convert ((loop b).state i (closed u)).term ((loop b).state j (closed v)).term := by
  rw [mixed_iff]
  change J ((loop b).call (closed u)) ((loop b).call (closed v)) ↔ _
  simp only [bounded h p q,open_iff]

/-- A mixed update. It adds two final arguments at each step. -/
def test := loop (.fork (.fork .y .x) .x)

theorem yes : Equal (test.input (.binary test.code))
    (test.input (.app (.app (.binary test.code) (.binary test.code)) (.binary test.code))) :=
  (mixed_iff _ _).mpr (.first (test.empty_step rfl test.atom) (same _))

theorem no : ¬ Equal (test.input (.binary test.code))
    (test.input (.app (.binary test.code) (.binary test.code))) := by
  intro e
  have h : FromY (.fork (.fork .y .x) .x) (1+1) := .more (.more .here)
  have a : Uses test.update test.atom := rfl
  have c : Uses test.update test.root := ⟨a,a⟩
  obtain ⟨i,j,g⟩ := (test.empty_iff rfl test.atom test.root).mp ((mixed_iff _ _).mp e)
  have eq := SoleRank.invariant g (state_ok a i) (state_ok c j)
  have ev : rank (test.state i test.atom) = 2*i := by
    cases i with
    | zero => rfl
    | succ i =>
      have w := ranks h i test.atom
      change rank (test.state (i+1) test.atom) = 2 + i * 2 at w
      omega
  have od : rank (test.state j test.root) = 2*j+1 := by
    cases j with
    | zero => rfl
    | succ j =>
      have w := ranks h j test.root
      change rank (test.state (j+1) test.root) = 3 + j * 2 at w
      omega
  omega

end FrontierResearch.SoleClock
