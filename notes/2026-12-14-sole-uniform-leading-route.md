# Just one earlier slot

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `692a3f002d30e9b29da9112b10519dc24e59d743` · route before proof

Consider P x y=x (y V e f … f)
with s≥1 copies of f, e and f
the two different leaves. The
[previous decision](2026-12-14-sole-uniform-prefixed.md)
leaves this case when only one
argument precedes the selected
slots. Split on V a right comb.

1. When V is a right comb test
   first for bounded indices in
   [the four evaluations](2026-12-14-sole-uniform-leaves-bounded.md).
   For any failures inspect the
   changed indices on the next
   level and the two standard cuts.
2. Otherwise V always gives a
   nonstack. The final f slots
   then work. With f=y recover
   the second argument and use
   additional right observations
   for x. At zero on the right
   the needed count might depend
   on x. Test whether distinct
   counts can agree. Include the
   inner rigid term of the computed
   V before the first selected leaf.
3. With f=x, a positive stack in
   the second argument uses a new
   B to store the same second argument
   again. Consider induction on
   common reducts. Separate a zero
   from a rigid second argument or
   give a genuine coincidence. Seek
   decreasing choices at all three
   kinds of input.
4. For each successful case check
   disjointness and nonreturn before
   recognition and the moving ceiling.
   A sequence of right choices can
   encounter a list image before the
   intended operand, and only that
   part of the path is then known
   symbolically. Check whether the
   missing earlier part can be
   reconstructed or use a stronger
   comparison. Verify all ceilings,
   including the independent one,
   finite translation, and control
   computations with separate readers.
   Preserve an exact residual problem
   if the whole argument does not go
   through.
