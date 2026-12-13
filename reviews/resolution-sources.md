# Scope and provenance review

13 December 2026 · [issue 171](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/171) · independent internal source reader and integrator

The reader compared [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf), [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html), the [historical list, p. 62](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/complete.pdf#page=62), the [Statman 2000 chapter](https://doi.org/10.1007/10721975_14) metadata, Lark, hereditary order two, basis results, online indexes and accessible searches. The original order counts arguments, erasure is allowed and the quantifier is over a combined alphabet. Prior solutions located here concern other questions or restrictions. Neither that search nor the [bibliography](../sources/bibliography.md) proves priority. The old problem lists alone cannot establish current status.

The reader found no arithmetic counterexample to the [initial draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/87a37956cf06e3606832e2f352a4b34f51eab978/notes/2026-12-13-cm2.md). They explicitly withheld a resolution verdict pending the halting bridge, clipping, invariant, table specialization, equality proof and replay. Three details of the report merit correction.

* The reader placed Definition 2 and Theorem 6 one page later. I reopened the [publisher PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf#page=3). Definition 2 starts on printed 16:3 and continues on 16:4. Problem 5, Theorem 6 and Remark 7 are on 16:4. Example 3 uses address zero.
* The reader flagged the fixed initial configuration of a Coq predicate. The cited paper directly supplies arbitrary starting triples. At the checked Coq revision, MM2_HALTING takes arbitrary counters at address one, while MM2_ZERO_HALTING has both zero. A uniform arbitrary-triple solver covers either by specializing the input and shifting addresses as in the bibliography. No imported Lean assumption uses either predicate.
* The reader called G a letter when listing the allowed expressions. G is the application D T. The three binary letters are T, D and P. The distinction matters for the alphabet bound.

The scope check is separate from both the mathematical reconstruction and the Lean definition audit. No external reviewer was contacted.
