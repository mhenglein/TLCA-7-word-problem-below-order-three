# Extending the bounded test to short lists

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `8f4a11f1aa29ba1c362f76cfdd3594b895426760` · route before proof

The [four large assignments](2026-12-14-sole-uniform-leaves-bounded.md)
give a simple decision even without
visible leaves. But the proof assumed
three or more slots. Take P x y=x A
with A=y V or A=y V W. Seek the same
effective restriction on arbitrary
slots, allowing repeated bottoms.
Use the earlier [single mixed
argument](2026-12-14-sole-uniform-one.md)
and [two positions](2026-12-14-sole-uniform-two.md)
where they apply. Also test whether
**every right comb body** can be
handled.

1. Use names for whole products
   of a positive stack on a stack
   or a nonstack, of a positive
   prefix on a stack and of a
   designated square. Name the
   rigid part only. Compute the
   needed prefix counts including
   (1,0) and (1,j) with j positive.
   Check representatives on words
   before checking equations by
   cancellation.
2. At a single right comb ending
   in two identical leaves, (1,0)
   gives another stack. Identify
   every exceptional pair by the
   numerical transition on the
   two indices. Test for a cycle
   with no rigid part. In particular
   n₁ n₁ on A=y (x x) returns
   with one extra prefix.
3. First handle the nonperiodic
   cases. Give a computable bound
   on the indices of **all** names
   introduced by the rules. Include
   repeated squares, products needed
   inside a unary rule, ground aliases
   and the stack special case.
   Check the paths to unary parameters
   before applying the finite lemma.
   Compare the arithmetic to the
   actual products and obtain review.
4. Treat periodic exceptions separately.
   At A=y (x x), put Ω=n₁ n₁ and
   E=Ω Ω. We need Ω applied to v to
   give the same result when v is
   replaced by v E. Investigate
   recognition and deletion of such
   an argument, including v=Ω and
   stacks. At V consisting of leaf
   operators over (α α) z check the
   period of n₁ n₀ and the corresponding
   delayed products. Record limitations
   explicitly if no general solution
   follows.

## Formal target at x (y (x x))

[The cycle solution](2026-12-14-sole-uniform-brief-cycle.md)
now gives a free value comparison.
Try to check the **whole decision**
for this letter in Lean. Import
only the local C121 chain, compiling
its prerequisite modules in order
into ignored work output. Do not
edit the formal project.

1. Use the original open word syntax,
   adding rigid variables to the
   values. Define the products by
   finite square lists. Left-associate
   each application list explicitly.
   Compute the two exceptional constants
   on Ω separately and check the
   predecessor count against the whole
   right child.
2. Prove the product realizes actual
   application in the original calculus.
   Avoid assuming a circular sequence
   of stack results. Track the valid
   stack indices in each stage, including
   the initial n₁ multiplication.
3. Check the letter contraction
   on every pair of values literally,
   and hence weak joinability implies
   literal equality. Prove the converse
   using representatives. Apply C121
   and test both the equality and
   inequality among the three words
   involving E₀,E₁. Audit dependencies
   and seek independent semantic review.
   Label the exact formal scope.
