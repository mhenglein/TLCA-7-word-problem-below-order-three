# Independent formal reading of the recursive comparison

13 December 2026 · [issue 124](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/124) · [pinned source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/ffbb16efb7c5a7d13f284d4b4f51d75ac57777e6/formal/FrontierResearch)

The independent formal reader found no logical objection after comparing [the ordinary argument](../notes/2026-12-13-history.md) with the definitions and proofs. This was a static review. The [mathematical reader](history.md) worked separately.

* [Orbit](../formal/FrontierResearch/Orbit.lean) stores arguments outermost first. For example, a written call R s a b has stored list [b,a]. An update producing c and then d in written order gives R f(s) c d a b and stored list [b,a,d,c]. Thus the earliest output block comes first in the log. This convention is explicit in the module, the formal guide and A049. The reader asked to keep it explicit in any later paper.
* The empty list permits independent counts in `empty_iff`. For nonempty blocks [History](../formal/FrontierResearch/History.lean) handles `Absorbs` separately and otherwise forces equal counts by positivity of the block length. Agreement includes every earlier output.
* The mixed statements concern full conversion through [Traces](../formal/FrontierResearch/Traces.lean), including η and reduction under binders. They quantify over one recursive head and arbitrary mixed arguments.
* The reader checked the controls for a previous observable output, a possible η collapse, and the difference between a delayed meeting and a common time. They found no counterexample.

The result does not bound the time to a meeting or decide the unrestricted problem.
