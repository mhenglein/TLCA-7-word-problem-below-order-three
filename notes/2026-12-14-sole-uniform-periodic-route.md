# Prefix cycles at a single argument

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · base `16e10dd960a75f6e63b81d039ab436d4b53c4993` · route for testing

Take P x y=x(y V) and V=l₁(…(l_m((α β) w))…) with all
l,α,β,w leaves and α≠β. This is the cycle excluded in
[the one-position decision](2026-12-14-sole-uniform-one.md).
T=(P P) P reduces to P^{m+2}T. Use streams ω_i=P^i T with
phases modulo m+2. C121 gives the weak test. We must justify

    ω_{i+1} · v  ≈  ω_i · A(ω_i,v)

for every v. The argument from [C118](../research/claims/C118.md)
removed an exposed final stream. Here the argument could
contain new stream applications.

1. First build a comparison quotient with free unary symbols
   L_i(r) and B_{i,k}(r), k>0, on a rigid parameter r.
   Add ground names E_{i,h} and G_{i,j} for application
   to a stream and a stack respectively. For L,B use the
   parameter as principal child, for J and ordinary unary
   names the exposed left. A traversal of a marked cycle
   with a J should require every phase. Check cycles with
   no J separately.
2. Let λ count initial exposed J steps on marked values,
   stopping at an unmarked term or L,B. Define W_i(r)
   on the quotient. If r exposes J(s,U_{i,k}(s)), apply
   the displayed identity backwards, returning W_{i+1}(s)
   at k=0 or B_{i+1,k}(s) at k>0. Otherwise return L_i(r).
   The test must determine k by λ and require only W on
   smaller λ.
3. Check when each use of L while computing U is already
   correct without a new trimming step. Include the inner
   suffixes of V and the exchanged tree when α=y. Check
   m=0 and k=0. Ground equations should be justified before
   the trimming rule is defined. Show they have computable
   finite closure on given inputs.
4. Check application on representatives, every equation
   on words and product invariance in both directions.
   Test actual equations by computation and obtain
   independent review. This is a separate subfamily of
   the unrestricted single-letter question.
