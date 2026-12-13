# Reading the larger-step reduction

13 December 2026 · [issue 121](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/121) · [draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/afccddf52d6f2bf98371984654e634d0b3d3f160/notes/2026-12-13-stride.md)

The independent reader accepted the reduction for actual comparison, including the oracle argument. The reader also checked finite periodicity, the descent through the initial part of each trajectory and the extension of the alphabet. In the example with prime p the reader confirmed the expansion of U U, invariance of residue and the argument forcing the table cycle length to be divisible by p.

The reader regarded the finite certificate for the prime example as incomplete until the state partition, transitions and all [failure conditions](../formal/FrontierResearch/Two.lean#L135) were explicit. In particular the probe at V versus U and the split at U 0 versus B with an extra argument needed checking.

The integrator supplied the five fields and their transitions in [Section 3](../notes/2026-12-13-stride.md#3-an-unbounded-minimum-stride-at-displacement-one). The collapsed probe has head 1 on the V side, even on input 0. At the disputed split the right prefix is in B because one extra argument was required. The section checks each row and specifies that the minimum is for inequality. This repair is an ordinary proof by the integrator. There was no second independent audit of the revision or executable verification of the table.
