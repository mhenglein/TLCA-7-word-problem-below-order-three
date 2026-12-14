# Can arbitrary slots follow the two observations?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `b8d8861eb819f99031a20d92fc9242792be94e95` · route before proof

Take A=y V₁ … V_d with a rigid
initial part and look for a block
of leaves followed by arbitrary
slots. The [last run](2026-12-14-sole-uniform-leading.md)
no longer supplies a literal operand.
In particular, taking the last
argument at B computes the last
slot on the two inputs. This can
leave any proposed level bound.

1. Number positions from the right
   starting at zero. At a B with
   rigid earlier part the two observed
   positions give actual arguments on
   the opening. On a literal alternative
   presentation J, descend toward
   those positions. If a second B
   occurs first, choose positions that
   give literal arguments on **both**
   layers. Seek a finite test on
   shifts of the positions. Also
   test left segments of the opening,
   where an initial part on the right
   has already been removed.
2. Prove a rank version for actual
   B presentations at the old ceiling.
   A comparison can switch from J
   to B before the chosen position.
   Check all such interruptions, and
   charge a sufficient rank to B. Use
   the procedure only with a specified
   presentation. Seek subterm choices
   on all representatives, including
   those at the lower ceiling, without
   assuming they have literal B roots.
3. Inspect a list image under t left
   steps from a layer, including t=0.
   In G the list itself is B with
   different inputs. Try to force a
   contradiction at positive shifts
   by comparing repeated observations.
   In U the parameter would expose
   the rest of the segment. Recover
   the layer inputs by strictly smaller
   terms. Test the opposing right
   child against the high prefixed
   entries of the list. Prove explicitly
   where a large prefix in any computed
   slot can have come from.
4. With no hidden list, test recognition,
   disjointness, nonreturn and fixed
   reflection. Revisit the proof that
   an actual smaller common reduct is
   available. Then check rank transfer
   and the four marks including the
   possibility that the list image
   itself matches a mark. Keep the
   full [finite translation](2026-12-14-sole-uniform-layer-finite.md).
   Test the position conditions
   computationally, including failed
   alignments, and obtain independent
   review. Record any residual hypothesis
   or counterexample.

## Formal and computational checks selected after the argument

The new critical implication is in
[part 2](2026-12-14-sole-uniform-overlap-images.md).
Check in Lean the actual product
calculation in both orders of
specialization. A large ordinary
prefix inside a computed slot has
its rigid body already in an input.
Derive the exclusion of a list on
a return to r assuming the two
strict operand bounds and observation
of a high prefix. Keep class facts
as explicit hypotheses. This is
separate from the earlier Lean
nonreturn argument.

For the positions, test small partial
words by direct enumeration. Independently
attempt to falsify overlap using
assignments of two colors to the
four operands. Exercise the switched
depth choices, the family for arbitrary
tails and the prefix origin rule on
actual terms. Check cases in which
a computed slot would give a wrong
answer.
