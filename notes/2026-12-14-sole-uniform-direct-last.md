# The final argument is unrestricted

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-direct-route.md)

Use [the direct-jump proof](2026-12-14-sole-uniform-direct.md)
without its third condition. Thus we still ask for V_e=(x^C y) x
at e≥3 and V_f=(y^{R+1} x) y at f≥4, but V_d can also be
x^u y at u≥0. There are exactly two uses of the old condition.

## Ground case

The surviving alignment in §2 of that proof compares E_j
with a position on the F_i walk with first observation
i−2. For V_d=x^u y the observation at E_j is j+u.
Thus j≤i−2. In that alignment the first run of F_j
starts at the same place as the second run of F_i.
The compulsory zero at offset dj−2+d−1 of F_j
is between d and d(i−1)−1, since j≥12 and j≤i−2.
The other run has no zero there.

## Unary case

Retain P and the lower bound on i,j from §3 of that
proof. One more obstruction follows immediately from
the active rules after the finite ground cut.

**No high right return.** No rigid r satisfies

    r ≈ J(v,σ^q r)      at q>P.

Indeed its exposed right count must be q. Passing
to the stripped right gives a term again equal to r.
This excludes a ground constant by the definition of
P, including an inert one by the exposed shape. At
Q, Z or S the right value is rigid. At U_p the
right value V_d is σ^{p+u} applied to its parameter.
Thus at every possible step one takes either the
stripped right of a literal J or the parameter of
a literal U. Both are proper subterms. This process
cannot continue indefinitely in a finite term.

At length d in §4 the comparison in question is

    J(c_{i−1}(r), σ^{i−2} r) ≈ U_j(w).

The right count gives i−2=j+u, so j≤i−2.
Project d steps left to get w≈r. At d−1
steps the comparison is therefore

    (σ^i r) · b ≈ Z_{j−1}(r),     b=V₂(σ^{i−1}r,n₀).

The exposed right child on the left begins
with **at least i−1 layers** of the form

    h_k = A*(σ^k r,h_{k+1})      (0≤k<i−1)

with h_{i−1} rigid. This follows in each case.

* If b=n₀ the left side is Z_{i−1}(r).
* If b=n_t with t>0 the left side is
  (σ^{i−1} r) · A*(σ^{i−1} r,n_t), with
  the second operand rigid.
* For a nonstack b there are i layers and
  h_{i−1}=A*(σ^{i−1}r,b) is rigid.

Every h_k just displayed has first product
J(h_{k+1},σ^k r). The right child on the
Z_{j−1} side reaches r in dj−1 left steps.
In h₀ that position is exactly the first
product of h_{j−1}. Hence

    r ≈ J(h_j,σ^{j−1}r).

This contradicts the right-return obstruction,
since j−2>P. All comparisons used full unary
equality after the ground cut. This proves
the extension without an assumption on V₂
or V_d beyond the two stated positions.
