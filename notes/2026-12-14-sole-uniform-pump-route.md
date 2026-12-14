# Can counting boundary questions become effective?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `dbd916e1bdbf80facbcd7d4d7ea10ad329eacee3` · route before proof

The [fixed-letter bound](2026-12-14-sole-uniform-retain.md)
uses two uncomputed integers on the ground.
Try to dispense with them, using a shift
of *both* a cut and a finite proof ceiling.
Do not assume a semantic decision of the
[stabilized word questions](2026-12-14-sole-uniform-unary-equal.md).
Start with d≥3 and arbitrary V₂,…,V_d.

1. Keep finitely many ground rules. At a
   finite ceiling H on the U and shifted Z
   indices consider the set T_i with
   those two bounds i, all other syntax
   allowed within the usual stack and
   K,Q bounds. Only a fixed number of
   boundary symbols can open outside T_i.
   Compare a boundary instance on r to
   a low J presentation over T_i. Distinct
   boundary roots should separate even
   on different parameters. Check the
   formal paths of U at a ceiling.
2. Seek a finite profile at i,H recording
   those presentations. We need one
   question **per symbol**, so we need
   uniformity on parameters. Try to lift
   a low presentation to a symbolic one
   using the proof for [two fixed
   operands](2026-12-14-sole-uniform-unary-lift.md).
   Only one side has the marker in advance.
   Follow the other through its low roots.
   An intervening boundary root needs
   parameter recovery. A useful hypothesis
   to test is that a comparison is
   necessary only on a path from the
   marked side to a label above the cut.
   The argument must allow high labels
   in arbitrary matching parameters.
3. If the profile at i+1,H+1 is contained
   in the profile at i,H above an effective
   baseline, a simple count would suffice.
   Ascending in i at ceiling H, the finite
   list can drop strictly only finitely
   often if inclusion holds also without
   changing H. At an equality of consecutive
   lists the [transport lemma](2026-12-14-sole-uniform-retain.md#2-retaining-the-comparison)
   should transfer all T_{i+1} proofs from
   H+1 to H. Even a bounded number of
   such plateaus would suffice to give
   one fixed bound independent of H.
4. Test a weaker argument if unconditional
   transfer fails. A minimal failure to
   retain an original comparison may give
   enough induction on a smaller common
   reduct to lower the ceiling for parts
   of the proof unrelated to the shifted
   marker. In particular low K and ordinary
   U,Z on their *own* arguments may have
   long proofs too. Make any proposed
   induction explicit, with its handling
   of parameter replacements and costs.
5. For the ground restriction also try the
   simpler case of constant symbols, using
   the [stack shift](2026-12-14-sole-uniform-lift.md).
   If pumping fails, determine whether the
   unary width claim suffices at least to
   combine both fixed-letter arguments.
   An oracle for infinitely many ground
   restrictions would not establish this.
6. Check any proposed reductions independently
   and formalize a stable critical implication.
   Do not infer a decision from an eventual
   bound without an algorithm or the correct
   quantifier order on nonuniform data.
