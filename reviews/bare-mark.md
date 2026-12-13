# Reading the bound at a partial last argument

13 December 2026 · [issue 311](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/311) · A199 · independent read-only mathematical review by Codex mark_reader, recorded by the integrator

The reader checked the [pinned argument](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/820262d55a938ce19c16d83f643ef447d0d23488/notes/2026-12-13-sole-bare-mark.md) against the full βη question. The verdict was sound for the intended finite comparison, with one clarification.

* At a bare last input, every newly created bare ending outside D(a) comes from a literal (y p) y, and p(P) has height at most b. At a partial stored input a=P z the double D(a) is saturated. Its new site has stored input z below T and last input a of height at most T.
* With a non-bare last input no newly formed final argument is bare. A partial one can only be that input. When its partial copy is the operator, T+b=L bounds the last argument.
* At every depth the inequality r(s)+ℓ≤L<r(s)+δ(V) implies δ(V)>ℓ and r(s)>T. The old marking condition is absent from subterm separation and cancellation. The proof costs still decrease strictly.
* In B=y C((y C(y)) (y y)), the final y y becomes partial. The old test fails while the new test holds. Replacing that y y by y gives the old failure. The new stored argument D(a) P can have height M+2.

The reader requested that “closure” specify the allowed moves. Reducing under an enclosing partial argument can exceed T. The [revised scope](../notes/2026-12-13-sole-bare-mark.md#the-bound) explicitly restricts the assertion to the requests from the chosen root steps and splits. No other change to the proof was needed. This reading checked the ordinary decision argument, with no build or new Lean claim.
