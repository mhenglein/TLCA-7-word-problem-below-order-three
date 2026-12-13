import FrontierResearch.Shift

/-! A fixed expression on four mixed inputs whose equality is a disjunction.
All constructors of the output use only application and proper atoms. -/
namespace FrontierResearch.Disjoin
open Lambda Head Traces Shift

def leaf (a : W) := W.ap h a
def row (a b c : W) : W :=
  let x := W.ap (leaf c) (leaf b)
  .ap (.ap x (D (leaf a))) (.ap x (D (leaf c)))

def call (a b c : W) := W.ap g (row a b c)

def entry (a b c : W) (x : Bits) : W :=
  if x 1 then (if x 0 then c else a) else (if x 2 then b else c)

def Mark (t : W) := ∃ p q, t = tag p q

private theorem change_reading (p : Tree s f) (e : f = k) : Tree s k := e ▸ p

theorem row_tree (l : Mark a) (m : Mark b) (r : Mark c) :
    Tree (row a b c) (entry a b c) := by
  obtain ⟨p, q, rfl⟩ := l
  obtain ⟨u, v, rfl⟩ := m
  obtain ⟨s, t, rfl⟩ := r
  have x := Tree.fork (.leaf s t) (.leaf u v)
  have y := Tree.fork (.leaf p q) (.leaf p q)
  have z := Tree.fork (.leaf s t) (.leaf s t)
  have w := Tree.fork (Tree.fork x y) (Tree.fork x z)
  refine change_reading w ?_
  funext bits
  cases e : bits 1 <;> simp [branch, tailBits, entry, e]

/-- The two streams are 010 and 110 after dropping m bits.
After any larger shift they are identical. -/
def sample (m : Nat) (b : Bool) (i : Nat) :=
  if i = m then b else decide (i = m + 1)

theorem sample_false (m) :
    entry a b c (dropBits m (sample m false)) = a := by
  simp [entry, dropBits, sample, Nat.add_comm 1 m]

theorem sample_true (m) :
    entry a b c (dropBits m (sample m true)) = c := by
  simp [entry, dropBits, sample, Nat.add_comm 1 m]

theorem later (lt : m < n) :
    dropBits n (sample m false) = dropBits n (sample m true) := by
  funext i
  simp [dropBits, sample, show i+n ≠ m by omega]

theorem shifted {f : Reading} (lt : m < n)
    (p : ∀ x, J (entry a b c (dropBits m x)) (f (dropBits n x))) : J a c := by
  have x := p (sample m false)
  have y := p (sample m true)
  rw [sample_false, later lt] at x
  rw [sample_true] at y
  exact chain x (flip y)

theorem necessary (l : Mark a) (m : Mark b) (r : Mark c)
    (e : J (call a b c) (call b a c)) : J a b ∨ J a c ∨ J b c := by
  obtain ⟨i, j, p⟩ := aligned e (.start (row_tree l m r)) (.start (row_tree m l r))
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact .inr (.inl (shifted lt p))
  · subst j
    have x := p (sample i false)
    rw [sample_false, sample_false] at x
    exact .inl x
  · exact .inr (.inr (shifted gt (fun t => flip (p t))))

theorem duplicate (a) : J (leaf a) (D (leaf a)) :=
  .first (h_first a) (.first (h_second a) (same _))

theorem row_congr (x : J a a') (y : J b b') (z : J c c') :
    J (row a b c) (row a' b' c') := by
  have u := J.split (same h) x
  have v := J.split (same h) y
  have w := J.split (same h) z
  have p := J.split w v
  exact .split (.split p (.split u u)) (.split p (.split w w))

theorem call_congr (x : J a a') (y : J b b') (z : J c c') :
    J (call a b c) (call a' b' c') := .split (same _) (row_congr x y z)

/-- With the second and third labels equal, the first row contracts
modulo J to a row of depth two. The other row is two copies of it. -/
theorem one_shift (a c) : J (call a c c) (call c a c) := by
  let four := W.ap (.ap (leaf c) (leaf a)) (D (leaf c))
  have u := flip (duplicate a)
  have v := flip (duplicate c)
  have shrink : J (row a c c) four := .split (.split v u) (.split v v)
  have twice : J (.ap g four) (.ap g (D four)) :=
    .first (g_first four) (.first (g_second four) (same _))
  exact chain (.split (same _) shrink) twice

theorem sufficient (p : J a b ∨ J a c ∨ J b c) : J (call a b c) (call b a c) := by
  rcases p with e | e | e
  · exact call_congr e (flip e) (same _)
  · exact chain (call_congr e (same _) (same _))
      (chain (flip (one_shift b c)) (call_congr (same _) (flip e) (same _)))
  · exact chain (call_congr (same _) e (same _))
      (chain (one_shift a c) (call_congr (flip e) (same _) (same _)))

theorem collision (l : Mark a) (m : Mark b) (r : Mark c) :
    J (call a b c) (call b a c) ↔ J a b ∨ J a c ∨ J b c :=
  ⟨necessary l m r, sufficient⟩

def left (p q r s : W) := call (tag p r) (tag q r) (tag p s)
def right (p q r s : W) := call (tag q r) (tag p r) (tag p s)

theorem marked (p q) : Mark (tag p q) := ⟨_, _, rfl⟩

theorem gate (p q r s : W) :
    J (left p q r s) (right p q r s) ↔ J p q ∨ J r s := by
  unfold left right
  rw [collision (marked _ _) (marked _ _) (marked _ _), tag_iff, tag_iff, tag_iff]
  constructor
  · rintro (a | b | c)
    · exact .inl a.1
    · exact .inr b.2
    · exact .inr c.2
  · rintro (a | b)
    · exact .inl ⟨a, same _⟩
    · exact .inr (.inl ⟨same _, b⟩)

theorem open_gate (p q r s : W) :
    Convert (left p q r s).term (right p q r s).term ↔
    Convert p.term q.term ∨ Convert r.term s.term := by
  simpa only [open_iff] using gate p q r s

/- The output on original inputs contains no auxiliary variables. -/
def mixTag (p q : Mix) := Mix.app (.app (.app (.app M M) p) q) I
def mixHead (b) := Mix.app (.app (.binary fixBody) (.binary fixBody)) (.binary b)
def mixCall (a b c : Mix) : Mix :=
  let u := Mix.app (mixHead leafBody) a
  let v := Mix.app (mixHead leafBody) b
  let w := Mix.app (mixHead leafBody) c
  let x := Mix.app w v
  .app (mixHead outerBody) (.app (.app x (.app u u)) (.app x (.app w w)))

def lhs (p q r s : Mix) := mixCall (mixTag p r) (mixTag q r) (mixTag p s)
def rhs (p q r s : Mix) := mixCall (mixTag q r) (mixTag p r) (mixTag p s)

theorem mixed_gate (p q r s : Mix) :
    Equal (lhs p q r s) (rhs p q r s) ↔ Equal p q ∨ Equal r s := by
  rw [mixed_iff, mixed_iff p q, mixed_iff r s]
  exact gate (closed p) (closed q) (closed r) (closed s)

theorem eta_control : Equal (lhs K A A I) (rhs K A A I) :=
  (mixed_gate _ _ _ _).mpr (.inr eta_example)

theorem no_control : ¬ Equal (lhs K A A K) (rhs K A A K) := by
  have bad : ¬ Equal K A := fun h => binary_negative ((mixed_iff _ _).mp h)
  intro e
  exact ((mixed_gate _ _ _ _).mp e).elim bad (fun p => bad (.symm p))

end FrontierResearch.Disjoin
