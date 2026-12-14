# Enlarge just one of the two bounds

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6c8046bfe739894ac00738d723baca9b5823338c` · plan before tests

In the simultaneous tie use the two rows, but
separate against terms that may already have
**one** of the two new maxima. Use both target
symbols X (F or Z), Y (E or U). For each one
there is a set strictly between T_i and
T_{i+1} that omits it. Earlier roots
preserve that set. The current roots need
only preserve T_{i+1}.

1. For each missing target take a shortest
   path from its enlarged set with no earlier
   higher root. The source attaining it can
   have no different representative there.
   If the two choices of source differ we
   are done. If the same one works for both,
   its separation on **both** intermediate
   sets should suffice to follow a path from
   the other. At each possible obstruction
   require that the position belong to one
   of the intermediate sets. At uncontested
   positions use the earlier direct exclusion.
   Check parameters, same-source returns and
   unassigned versus later roots with a finite
   proof ceiling.

2. Prove that conditional implication in
   standalone Lean. Include the two distinct
   domains, path transfer at later separation,
   selection of a shortest origin, propagation
   through matching positions and the final
   split. Keep concrete syntax and applicability
   as ordinary obligations. Use independent
   source review and inspect printed axiom sets.

3. Apply first to the F and Z paths of
   [the arbitrary-turn test](2026-12-14-sole-uniform-turns.md).
   At a possible competing match it is enough
   that no positive maximum is present. A
   selected slot without such a record should
   work regardless of the surrounding syntax
   in that slot. Check the initial extra d
   choices when f=3, which can retain slot 2
   on the ground track. Check f=2, e=2, and
   C=0 independently. Use actual positive
   record routes to justify reachability of Y
   on both domains without assuming shortest
   paths on a specified branch.

4. Next try selected **positive** records too.
   If no F maximum is present at a possible
   competing match, use the other missing
   target. After reaching the positive record
   all additional steps should fit inside
   that intermediate set, including the
   ground swaps and decrements. Check the
   high mixed products on the unary side
   have a formal route to U on the original
   parameter with boundedly many rights.
   If this works, each row can make its
   own independent choice between the two
   targets. Thus it should suffice to isolate
   **either** maximum in a slot. Check
   examples outside all the previous gates.
   Seek independent mathematical review.

The next question afterwards is whether the
two markers can always be separated **inside**
a slot containing both, before a competing
match is possible. The earlier abstract
counterexample permits both maxima below
one competing symbol.
