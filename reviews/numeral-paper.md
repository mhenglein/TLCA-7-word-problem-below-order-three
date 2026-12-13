# Reading the four-page numeral paper

13 December 2026 · [issue 47](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/47) · [first version](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/4ed3e0f9a2a84cc9dac0abd03d0faab2bcfba5c9/output/pdf/numerals.pdf) · [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/364791520653b0b2e80e1a2c4493f3a8d610c40c/output/pdf/numerals.pdf)

An independent AI reader started with the original TLCA question and the four-page paper, without Lean, supporting notes or earlier reviews. The reader accepted the words for zero and one. They judged the argument for all larger numerals incomplete in the first version. This reading was separate from the [two earlier reviews](numeral.md) and the [Lean audit](nonlinear.md).

## Objections and changes

1. **Why must the first phase end at a bare atom or a partial application?** Arbitrary lambda reductions need not stay in the grammar. Page 2 now groups the first r leftmost β steps at a saturated head of arity r. They return a word. Since the full leftmost normalization is finite, the phase reaches a word whose head has fewer than r arguments. When r ≤ 2 these are exactly the two stated forms. The worked example identifies the split of F F at this point.
2. **Why must every prefix use its first argument?** A prefix that omits it already supplies a unary base, as page 2 explains. Syntactic use alone does not ensure survival in later reductions. The first version used the last operator in a normalization and the reader questioned the absence of partial binders there. Page 3 replaces that argument with preservation under every forward contraction. The older argument remains in the [dated note](../notes/2026-12-13-numeral.md) for comparison.
3. **Can β substitute inside a nested abstraction?** The reader gave B = λx y.x x inside λz.B z. In B, the subterm λy.x x has free x. Thus B violates the condition on every abstraction of an expanded chain. Page 4 makes this example explicit. The condition applies only after the chain lemma has supplied a replacement for the original word.
4. **Is η needed to reach the target?** Yes. The reader gave λx y.x y as an example of an η expansion. Page 4 now explicitly invokes Church-Rosser for a βη reduction to the normal form. We need only β normalizability for termination of the head phases.
5. **Why does a closed call finish at a letter?** Closedness alone is insufficient. Page 4 specifies the grammar at every head step. With F included, each rule again gives an application tree over the same letters and the available variable. Since all rules are unary, a stopped closed tree consists of a single letter, possibly F. This does not assert termination on arbitrary trees.

## Second reading and final changes

At 3647915 the same reader withdrew the last-operator objection and found no counterexample to the direct invariant. They still wanted an induction for the decomposition, a clearer transition from the stack analysis to the chain, and a proof of the closed stopping condition. They did not endorse the full theorem.

The [final text](../paper/numerals.tex) now inducts on the tree decomposition for one weak step, handles both arities at the root, and spells out why a final split has an atomic left child. It states which unary chain replaces the mixed input before proving the closedness property. The example B above is allowed in a mixed word but cannot be a literal entry in that chain. Finally it writes a stopped closed tree as a letter with a list of arguments. Any nonempty list admits a step. The separate induction for ordinary trees rules out the single result F. For the nonordinary intermediate call c F the result F is possible and is handled explicitly.

The integrator checked these last clarifications, rendered and read all four pages, inspected the five PDF links and checked the linked Lean declarations. The last clarifications have no further independent sign-off. Keep C015 as a supported mathematical argument. The formal result covers only the nonlinear terminal case.
