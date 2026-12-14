# The second argument can also be y

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · ordinary proof

Take P x y = x (y x y V₃ … V_d), d≥3, with the same exclusions
on the tails as in the [two-copy decision](2026-12-14-sole-uniform-finite.md).
Again βη equality of any two closed P-trees is uniformly decidable
in the list. Here are the changes to
[the cut proof](2026-12-14-sole-uniform.md) and
[the length argument](../paper/length.tex). The standalone Lean
calculation for the two-copy blocks is **not** used for this variant.

## Products and observations

The same inductions work. On two nonstacks all bottom pairs
are mixed. For a left stack n_j at j>0 the inner spine starts
with the nonstack operand applied to n_{j−1}, rigid by the
preceding stage. For a right stack n_j at j>0 the first inner
product on a nonstack a is n_j · a = σw with w rigid.
The second product is Q_j(w), hence rigid. At j=0 the direct
clauses still apply. All mixed support and b bounds are unchanged.
The transfer still uses [C121](../research/claims/C121.md).

At positive K(i,j) the second spine product is Q_j(K(j,i−1)).
At F_i it is σ F_i. The third product with a stack n_t gives
Q_t(F_i) and with a nonstack gives J with left child F_i.
Compile a possible root Q_t at F₁ as in §1 of the finite note.
The left transitions therefore have the same offsets di−1
and di−2, but **F_i goes to F_i**. Its opening still contains
all literal records from the tails. The literal calculation and
both positive support conditions of the cut are unchanged.

In a complete block W_t replace the final t,t by *,t, since the
second argument in A(n_t,v) is now the rigid v. This changes
two parts of the left argument.

1. Alignment still holds at index q≥h+8. As on p. 5, the last
   zero of the first block followed by d(q−2) zero-free places
   identifies a true W₀. An earlier zero in that block would
   repeat. A short-part zero repeats within 3d places on entry
   to the next block group, possibly through an E. The remaining
   possibility ends at F₁, whose sequence and the preceding E₁
   cannot supply q−2. At an actual first index 2≤i<q the
   one-based position di would have to be i−1. At F_i this is
   the second entry of W₀ at the returned F_i. At positive
   K(i,j) with j>1 it is the first W₀ entry of the successor.
   Both are zero or star. At j=1 it is the first short entry
   of E_{i−1}. This can be i−1 only if V_d=y. Indeed x gives
   zero and a numerical nonleaf at (0,i−1) gives a larger
   number. But V_d=y gives 1 in the *first* place of the
   short part at K(i,1), where W_{i−1} requires a star.
2. In extraction the high first indices must agree by applying
   alignment both ways at the aligned start. For an opposing
   F_p there is another p run at dp−2, strictly inside the
   positive group, impossible. With p fixed, the next aligned
   first indices are the proposed and actual second indices.
   The actual one is r−u−1≥h+8. Alignment first forces the
   proposed one to be at least as large, then the reverse
   inequality. This includes a proposed index 1. Using just
   the end star of the shorter group here would be insufficient.

Sizes still never increase leftward. The two transitions
starting at K(r,H) are unchanged in the large alternating part.
After E_{H−r+1} the left path remains at F_{H−r+1}. Thus the
large-coordinate extraction, allowed region, opposing support
and endpoint contradiction of §§3–4 apply. The no-x-y case
uses the same absolute difference on positive pairs.

## Reaching the remaining stops

The new F_i spine adds only F_i itself. Keep the F bound and
the chosen occurrence giving F_{i+R} when R>0. To reach a
stopped constant go left until a stop or **some** F_i.
The sum drops at positive transitions. Now take the chosen
jumps from that i until the marked interval. There is no claim
of reaching F₁ from F_i. If R=0 use the finite note, which
needs no distance. Finite unary closure there also follows
from the bounds below.

For the Q_j rule at j>0 the second spine product on a rigid
hole z is Q_j(H_j(z)), and at j=0 it is Q₀(z). This preserves
the Q bound. For a Z_k rule with a=σᵏz the first two products
in the innermost layer A(a,n₀) are σa and Z_k(z) itself.
The latter has left child z and left length one. Appending
d−2 tails gives length d−1. The largest new Z index is at
most max(h,k+R). No other change is needed to the mixed
bounds of Lemma 7, since the additional second products at
a left stack and nonstack operand use rigid operators.

The earlier layers on two nonstacks still add d to left
length. The second argument there is the next layer itself,
of length within the bound used for a right child. Thus the
right length of the rule remains d(k+1)−1. In Appendix B turn
at the selected tail before entering the second product in
the innermost layer. In the subsequent layers on the route
through a copy the second right argument is the operand,
whose stripped length is again within the stated bound. The
new self-reference is therefore never an extra intermediate
step. All height and prefix estimates use the same mixed
bottom pairs. This gives the marked-name separation and
termination for R>0. The R=0 proof applies directly since
the unary openings have left parameter and no new K.

Two independent read-only calculations agreed on the changed
short part, the j=1 exception, the direct F jump and the
unary self-reference. See the [bounded controls](../experiments/sole_uniform/README.md).
The unrestricted [question](../research/questions/Q005.md)
remains open.
