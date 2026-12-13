import FrontierResearch.DataOrbit

/-! The total update has a finite prefix followed by one affine rule per
residue. The table handles even codes. The odd codes need no table. -/
namespace FrontierResearch.TotalUpdate
open DataWords DataOrbit TowerProducts Heights GateCompiler

def rev (n : Nat) : Stack := ⟨.rev,n⟩

/-- A tree over a tall T stack either gives a constant positive height
or deletes a fixed number of T prefixes. -/
theorem tall (s : Shape) :
    ∃ N k, (0 < k ∧ ∀ n, N ≤ n → s.fill combine (rev n) = rev k) ∨
      (∀ n, N ≤ n → s.fill combine (rev n) = rev (n-k)) := by
  induction s with
  | x => exact ⟨0,0,.inr fun _ _ => rfl⟩
  | fork l r hl hr =>
    obtain ⟨L,a,ha⟩ := hl
    obtain ⟨R,b,hb⟩ := hr
    refine ⟨L+R+a+b+2,?_⟩
    rcases ha with ⟨pa,ha⟩|ha <;> rcases hb with ⟨pb,hb⟩|hb
    · refine ⟨mul a b,.inl ⟨by unfold mul; split <;> omega,?_⟩⟩
      intro n hn
      rw [Shape.fill, ha n (by omega), hb n (by omega)]
      rfl
    · refine ⟨a+b-1,.inr ?_⟩
      intro n hn
      rw [Shape.fill, ha n (by omega), hb n (by omega)]
      change rev (mul a (n-b)) = _
      congr 1
      unfold mul
      split <;> omega
    · refine ⟨a+b,.inr ?_⟩
      intro n hn
      rw [Shape.fill, ha n (by omega), hb n (by omega)]
      change rev (mul (n-a) b) = _
      congr 1
      unfold mul
      split <;> omega
    · refine ⟨mul b a,.inl ⟨by unfold mul; split <;> omega,?_⟩⟩
      intro n hn
      rw [Shape.fill, ha n (by omega), hb n (by omega)]
      change rev (mul (n-a) (n-b)) = _
      congr 1
      unfold mul
      split <;> split <;> omega

theorem odd_rule (s : Shape) :
    ∃ N m, ∀ n, N ≤ n → ∀ v,
      update s (2*(n+v)+1) = update s (2*n+1) + v*m := by
  obtain ⟨N,k,h⟩ := tall s
  rcases h with ⟨_,h⟩|h
  · refine ⟨N,0,?_⟩
    intro n hn v
    unfold update
    unfold rev at h
    rw [odd, odd, h (n+v) (by omega), h n hn, Nat.mul_zero, Nat.add_zero]
  · refine ⟨N+k,2,?_⟩
    intro n hn v
    unfold update
    unfold rev at h
    rw [odd, odd, h (n+v) (by omega), h n (by omega)]
    change 2*(n+v-k)+1 = 2*(n-k)+1+v*2
    omega

def width (t : Table) := 6 * 6^t.digits

def gain (t : Table) (n : Nat) := ((t.row (n % 6^t.digits)).extra+1) * 6^t.digits

/-- A whole period preserves the row and adds a fixed amount to the
quotient. Above the compiler limit the first subtraction is exact. -/
theorem row_rule (t : Table) (n : Nat) (hn : limit t ≤ n) (q : Nat) :
    t.step (n+width t*q) = t.step n + q * gain t n := by
  let K := 6^t.digits
  let r := t.row (n%K)
  have w : weight r ≤ mass t :=
    weight_le t _ _ (Nat.mod_lt n (Nat.pow_pos (by decide : 0 < 6)))
  have sub : r.sub ≤ (r.extra+1)*(n/6)+r.add := by
    have := Nat.le_mul_of_pos_left (n/6) (show 0 < r.extra + 1 by omega)
    unfold weight at w
    unfold limit at hn
    omega
  have residue : (n+width t*q)%K = n%K := by
    rw [show width t*q = K*(6*q) by
      change 6*K*q = _
      rw [Nat.mul_assoc, Nat.mul_left_comm], Nat.add_mul_mod_self_left]
  have shift : (n+width t*q)/6 = n/6+K*q := by
    unfold width
    rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 6)]
  unfold Table.step
  rw [residue]
  change r.eval _ = r.eval n + q * ((r.extra+1)*K)
  unfold Row.eval
  rw [shift, Nat.mul_add, ← Nat.mul_assoc (r.extra+1) K q, Nat.mul_comm q]
  omega

theorem even_rule (t : Table) (n : Nat) (hn : limit t ≤ n) (q : Nat) :
    step t (2*(n+width t*q)) = step t (2*n) + q * (2 * gain t n) := by
  rw [high t _ (by omega), high t n hn, row_rule t n hn, Nat.mul_add, Nat.mul_left_comm 2 q]

/-- Both parities share a single threshold and period. -/
theorem affine (t : Table) :
    ∃ (cut period : Nat) (slope : Nat → Nat), 0 < period ∧ ∀ r : Nat, r < period → ∀ q : Nat,
      step t (cut+r+period*q) = step t (cut+r) + q * slope r := by
  obtain ⟨N,m,h⟩ := odd_rule (compile t)
  let C := N + limit t
  let D := width t
  refine ⟨2*C,2*D,fun r => if r%2 = 0 then 2 * gain t (C+r/2) else D*m,?_,?_⟩
  · exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  intro r _ q
  dsimp only
  by_cases e : r%2 = 0
  · rw [if_pos e, Nat.mul_assoc 2 D q,
      show 2*C+r = 2*(C+r/2) by omega, ← Nat.mul_add]
    exact even_rule t _ (by unfold C; omega) _
  · rw [if_neg e, Nat.mul_assoc 2 D q,
      show 2*C+r+2*(D*q) = 2*(C+r/2+D*q)+1 by omega,
      show 2*C+r = 2*(C+r/2)+1 by omega, ← Nat.mul_assoc q, Nat.mul_comm q D]
    exact h _ (by unfold C; omega) _

end FrontierResearch.TotalUpdate
