# Reading the exceptional constant argument

14 December 2026 · [issue 388](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/388) · [initial reading](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/16b31436abb690fe4ecb7b187ff906c7cb30b721/notes/2026-12-14-sole-substitute.md) · [revised account](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/9b4a018fd1a92170fee028be6d5ed2f8c2f485ed/paper/requests.tex)

The independent read-only Codex reviewer found no counterexample in sections 1–3, including d=3 with only U, short lists and the self-referential rules. The reader accepted the argument as a proof sketch, subject to the clarifications below. The integrator checked the corresponding additions in the revised proof.

## Verification of the calculations

The stack-left product is computed for **all** nonstacks at each index before reversing the order. The U calculation on the right uses two nonstacks after the preceding index is applied. In the reverse order the inner product involves a shorter prefix count at the same index. At index zero the immediate cases are the prefix, J and Z clauses. [Lemma 8](../output/pdf/requests.pdf#page=9) states the exact preservation of literal constants. For the zero column and a third leaf, a later application supplies J because U occurs. With the sole tail U that third application itself supplies J.

The reader confirmed the four rows of the table. The first positive row has the extra K(i−1,j), and the second has K(j,j+1). At zero the new references are F_{i−1} for i>1 and F₂ at i=1. A self-reference on the right at Fᵢ does not change the next left marker.

## Requested clarifications

1. Page 10 names the retained set M excluding E_b. The first row keeps both coordinates at most b. The second row has j<b. The remaining rows have i≤b and 2≤b.
2. Page 9 states projection under restriction. Each parameterized rule is kept or omitted as a whole. The application omits one ground rule only. Its constant is irreducible, and no other opening can produce it at the root.
3. Lemma 10 separates the finite path strictly before K(b,b+1) from all later choices. The last visit may be an intermediate J in that prefix. Each chosen address from that point to a fresh target has an exact match because the target rule is absent from the finite proof.
4. Lemma 9 states the alignment assertion for every list containing U. At d=3 the final block is one star. At a short part, the next marker either introduces another zero too soon or cannot supply the required large number.

The argument is ordinary mathematics. The [formal address work](exit-trace.md) has a different signature. The [direct controls](../research/approaches/A280.md) cover small calculations and note where the direct size limit was reached.

**Recheck passed.** The reader accepted the revised Lemmas 8–10, the definition of M and the separation argument, including at d=3. To make the two endpoint details explicit, a finite proof can use only finitely many rules, while the path visits infinitely many distinct external constants. From terms on the allowed set, closure under all retained openings forces an opening of E_b before the target. A first opening of E_b at address zero must be at the initial term, since every other opening would already have exposed J.
