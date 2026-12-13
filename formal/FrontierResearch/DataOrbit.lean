import FrontierResearch.DataWords
import FrontierResearch.ReductionOrbit

/-! Every iterate has a numerical representative, even if it changes base.
The parity records which of the two bases occurs. -/
namespace FrontierResearch.DataOrbit
open Head Lambda WeakOpen Heights TowerProducts DataWords ReductionOrbit

def number : Stack → Nat
  | ⟨.data,n⟩ => 2*n
  | ⟨.rev,n⟩ => 2*n+1

def decode (x : Nat) : Stack :=
  ⟨if x % 2 = 0 then .data else .rev, x/2⟩

theorem even (n) : decode (2*n) = ⟨.data,n⟩ := by
  simp [decode, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem odd (n) : decode (2*n+1) = ⟨.rev,n⟩ := by
  unfold decode
  rw [if_neg (by omega), show (2*n+1)/2 = n by omega]

theorem decode_number (k) : decode (number k) = k := by
  obtain ⟨b,n⟩ := k
  cases b
  · exact odd n
  · exact even n

theorem number_decode (x) : number (decode x) = x := by
  unfold decode
  split <;> rw [number] <;> omega

def render (x : Nat) := DataWords.read (decode x)

theorem faithful {x y} : J (render x) (render y) ↔ x = y := by
  refine ⟨fun h => ?_, fun e => e ▸ Traces.same _⟩
  have eq := congrArg number (DataWords.unique _ _ h)
  rwa [number_decode, number_decode] at eq

def update (s : Shape) (x : Nat) := number (s.fill combine (decode x))

theorem fill_ok (s : Shape) (k : Stack) :
    Path (s.fill W.ap (DataWords.read k)) (DataWords.read (s.fill combine k)) := by
  induction s with
  | x => exact .refl _
  | fork l r a b => exact ((a.left _).trans (b.right _)).trans (combine_ok _ _)

theorem update_ok (s : Shape) (x) : Path (s.fill W.ap (render x)) (render (update s x)) := by
  unfold update render
  rw [decode_number]
  exact fill_ok _ _

def loop (s : Shape) : Orbit.Program := ⟨s.fill Body.fork .y, []⟩

theorem next (s : Shape) (x) : (loop s).next x = s.fill W.ap x := substitute _ _ _

theorem simulate (s : Shape) (x i : Nat) :
    Path ((loop s).state i (render x)) (render (Nat.repeat (update s) i x)) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [last, Nat.repeat]
    rw [next]
    exact (ih.fill _).trans (update_ok _ _)

theorem advance (s : Shape) (x i : Nat) :
    Path ((loop s).call (render x)) ((loop s).call (render (Nat.repeat (update s) i x))) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [Nat.repeat]
    refine ih.trans (.step (.two (loop s).code (loop s).atom _) ?_)
    change Path ((loop s).call ((loop s).next (render (Nat.repeat (update s) i x)))) _
    rw [next]
    exact (update_ok _ _).right _

theorem meeting (s : Shape) (x y : Nat) :
    J ((loop s).call (render x)) ((loop s).call (render y)) ↔
      ∃ i j, Nat.repeat (update s) i x = Nat.repeat (update s) j y := by
  rw [(loop s).empty_iff rfl]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  have l := WeakOpen.path (simulate s x i)
  have r := WeakOpen.path (simulate s y j)
  rw [← faithful]
  exact ⟨fun h => Traces.chain (Traces.flip l) (Traces.chain h r),
    fun h => Traces.chain l (Traces.chain h (Traces.flip r))⟩

def step (t : Table) := update (GateCompiler.compile t)

theorem seed_eq (n) : closed (seed n) = render (2*n) := by
  rw [closed_seed, render, even]
  rfl

theorem word_iff (t : Table) (a b : Nat) :
    Equal (word t a) (word t b) ↔
      ∃ i j, Nat.repeat (step t) i (2*a) = Nat.repeat (step t) j (2*b) := by
  rw [Traces.mixed_iff]
  change J ((program t).call (closed (seed a))) ((program t).call (closed (seed b))) ↔ _
  rw [seed_eq, seed_eq]
  exact meeting _ _ _

theorem high (t : Table) (n : Nat) (h : GateCompiler.limit t ≤ n) :
    step t (2*n) = 2*t.step n := by
  apply faithful.mp
  have l := update_ok (GateCompiler.compile t) (2*n)
  have r := GateCompiler.compile_ok t n h
  unfold render at *
  rw [even] at l
  rw [even]
  exact Traces.chain (Traces.flip (WeakOpen.path l)) (WeakOpen.path r)

theorem forward (t : Table) (a b : Nat) (hb : GateCompiler.limit t ≤ b) (fix : t.step b = b) :
    Path (closed (word t a)) (closed (word t b)) ↔ Equal (word t a) (word t b) := by
  refine ⟨fun q => (Traces.mixed_iff _ _).mpr (WeakOpen.path q), fun h => ?_⟩
  have stay (j : Nat) : Nat.repeat (step t) j (2*b) = 2*b := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.repeat, ih, high t b hb, fix]
  obtain ⟨i,j,e⟩ := (word_iff t a b).mp h
  change Path ((program t).call (closed (seed a))) ((program t).call (closed (seed b)))
  rw [seed_eq, seed_eq, ← e.trans (stay j)]
  exact advance _ _ _

/-- Starting at bare G, self-application changes base, then settles at T T. -/
theorem switches :
    let f := update (.fork .x .x)
    f 0 = 51 ∧ f 51 = 3 ∧ f 3 = 3 := by decide

theorem separate : ¬ J (render 0) (render 1) :=
  fun h => Nat.zero_ne_one (faithful.mp h)

end FrontierResearch.DataOrbit
