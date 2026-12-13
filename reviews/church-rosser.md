# Review of unrestricted conversion

13 December 2026 · [issue 29](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/29) · [formal proof](../formal/FrontierResearch/ChurchRosser.lean)

The independent AI reader inspected the original TLCA question and 27bd5cb. They confirmed that Mix represents arbitrary unary and binary inputs and that the de Bruijn η rule enforces freshness by lifting. Step includes reduction under lambdas. Convert allows backwards steps, and the intermediate terms need not be translations. The reader found no semantic or typing gap.

The integrator checked both overlaps. For an η contraction competing with a body step, lifting inversion recovers a step of the retained function, or the competing contraction is itself a β step with a renamed variable. At a β contraction competing with contraction of an η-expanded operator, both outputs are parallel reducts of the smaller application. The proof uses induction on term size. The serialisation and conversion theorems refer to the existing Step and Convert.

This closes the earlier reliance on an external theorem in [C001](../research/claims/C001.md). The mixed specialization proves a join criterion. A finite algorithm deciding that criterion for the full mixed system remains missing. The reader did not run any builds. [Issue 28](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/28) records the separate integration and checks.
