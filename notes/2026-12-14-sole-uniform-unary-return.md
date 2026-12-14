# Can the parameter itself reappear?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · ordinary argument, second part

Use [part one](2026-12-14-sole-uniform-unary-lift.md)
throughout. In particular D_B bounds
only pure subterms, and M is a larger
ordinary level bound. The letter has
d≥3 and we have a fixed finite ground
restriction. The arbitrary rigid parameter
r in Φ stays fixed during each argument.

## 1. Disjointness from bounded terms

For nonpure x in D_B there is **no**
equality

    Φx ≈ t,       t ∈ E_M.

Suppose otherwise and use a common
reduct of least size among all such
counterexamples. A high value h_c has
too many prefixes. A raw or W image
has the test at N−2, impossible from
E_M. At an ordinary positive prefix,
strip the prefixes and use a smaller
common reduct. We are left with an
ordinary nonpure rigid root on the x
side. A surviving unary root gives an
immediate contradiction on its parameter
by minimality. No other rigid root can
survive unopened on both sides except J.

Thus the common reduct is rooted at J.
The corresponding children of the actual
exposures reduce to its two subterms.
If t is J or an active K, or an ordinary
unary term of index ≤M−g, its exposed
children belong to E_M. On the x side
the exposure is literal under Φ and
at least one child is nonpure in D_B.
Use minimality there. An inert K cannot
supply a J.

It remains to handle t of index m>M−g
on a parameter v in E_M. It is U, S or
Z and m≥k+2. Apply the test of part one
at k. We check that it gives a smaller
counterexample within the given reduct.

* Along the test the t positions stay
  in E_{M+5g}. A raw or W opposite any
  of them is excluded by the test at N−2.
  So is h_c by its prefix count. Thus
  ordinary nonpure projections on the
  x side continue literally in D_B as
  long as needed. A pure child on that
  side would be in E_B and could supply
  at most B+5g<k in the remaining test,
  including the case of a pure endpoint.
* On the t side the test passes through
  literal J nodes after the first opening,
  with the possible additional Z(m,v)
  at the end of the initial d−1 steps
  from U. If that Z survives in the
  smaller common reduct there, the other
  side must be an ordinary nonpure Z and
  minimality applies to its parameter
  against v. Otherwise each comparison
  along the test with a further choice
  has a common J reduct. Thus we can
  pass to actual proper subreducts.
* At the end the x side must have k
  ordinary prefixes on a nonpure rigid
  argument. Stripping leaves a smaller
  common reduct against v, again impossible.

This argument uses reduction within
unary parameters. At an opening after
parameter reductions one may open first
and then reduce its copies, since templates
commute with rigid substitution. Hence
the subreducts used here are indeed
available from the literal exposures.

## 2. A projection with no infinite escape

We claim that for **every** rigid r and
every nonpure rigid x in D_B,

    r ≉ Φx.

For a contradiction assume an equality.
By §1 the class of r has no member of E_M.
Define the following deterministic choice
on ordinary rigid classes with an exposed
J. Stop at an inert K. Take the left child
unless **all** of the following hold.

1. The left class has a representative
   in E_B.
2. The right child is a nonstack.
3. The current class has no representative
   Z(m,v) or S_m(v) with m≥k+2 and v in E_B.

When all three hold take the stripped
right child. These are predicates on
classes. Their decidability is unnecessary.

**Termination outside E_M.** From any
ordinary term this walk reaches a class
represented in E_M in finitely many steps.
At K we are there, and at a literal J we
descend in syntax. At Z,S,Q on v a left
choice goes to v. For a right choice
replace v by its E_B representative.
The index is at most k+1 by condition 3
or zero for Q. By the opening bound the
result has a representative in E_M.

At U_m(v) the left walk takes d steps
to v. A deviation at the last step is
already covered by Z or Q, or has only
a stack to the right. For a deviation
earlier, the left child has a representative
in E_B. Following left from it reaches
v, giving a representative in E_{B+g}.
For m≥k+2 this left walk would first
reach Z(m,v), contradicting the test
at k from E_B. Thus m≤k+1. Substitute
the E_{B+g} representative at U and
repeat the same choices. The one opening
has level ≤k+1+g and covers the right
child at this earlier deviation. This
proves termination by descent to a proper
parameter when no bounded class was met.

**Following nonpure terms.** Wherever
the formal left child is nonpure it
cannot meet condition 1 by §1. Thus at
an ordinary unary name on a nonpure
parameter we reach that parameter.
Each left step at U has a nonpure left
child through the Z,Q or J on the
parameter. At W we reach the raw
first product, and at a raw root the
left class is r, also outside E_M.

The remaining question is a formal J
with pure left g₀ and nonpure right w.
The latter is a nonstack. Condition 1
holds since g₀ is in E_B. To check 3
suppose

    J(g₀,Φw) ≈ Z(m,v) or S_m(v),
    m≥k+2,    v ∈ E_B.

Use the test at k again. No pure child
on our formal path can supply the final
count k. Nor can h_c occur since only
rigid children precede the endpoint,
which has count k<N. Suppose a raw or W
image intervenes. At the corresponding
point use its test at N−2. On the Z or
S side we have then used at most **four**
right choices in all. Every initial
level above B was on v in E_B. By the
second observation bound of part one,
the count N−2>B+9g would have to be
directly on a member of E_B. But it
gives r after stripping on our side.
This contradicts the assumption on r.
Thus the original test goes through
ordinary nonpure terms and reaches count
k on a nonpure rigid argument matching v,
contrary to §1.

So the walk takes the right choice here,
giving a stripped nonpure argument, or r
when w=h_c. From our original nonpure
x it therefore returns to the class of
r in a positive finite number of choices,
by descent in the formal syntax with the
indicated finite passages at W, raw and
ordinary names. Every intervening class
is outside E_M by §1 or the assumption
on r. Repetition contradicts termination.
This proves the claim.

## 3. Recognition of a raw image

Let m≥N−1 and let v be **any** ordinary
value. Then C_m(r,v) cannot equal the
image of a rigid nonraw x in D_B.
The same holds for S_m(r), which has
the indicated product as its opening
with v=σ^m r.

Pure x are excluded by the test at k.
For nonpure x a nonpure formal left child
would have image equal to r, excluded
by §2. This covers W and all ordinary
unary names. We need only treat a
J(g₀,w) with pure g₀ in E_B and nonpure
w. In particular r now agrees with g₀.
As before use the test

    Rt L^{d(k+1)−1} Rt

with final count k. A pure position is
impossible by the bound B+5g and h_c
is impossible by the counts. A raw or W
image reached after the first right choice
and before the last right choice has a
left walk in at most d steps to r. But
the right child of C_m(r,v) supplies a
**further** test at k+2, observing σ^{k+2}r
at left offset d(k+3)−1. Here k+2≤m−2.
Having already reached r on this same
left walk would give a prohibited high
return. The test at k must therefore end
at k ordinary prefixes on a nonpure rigid
term whose image agrees with r, contrary
to §2.

This proves recognition even when r
itself is in E_B. In particular there
is no uniform bound on the size of r
assumed in this argument. [Part three](2026-12-14-sole-uniform-unary-equal.md)
compares two possible raw images.
