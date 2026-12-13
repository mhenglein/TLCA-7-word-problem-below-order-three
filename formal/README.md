# Checking the Lean results

From the repository root run `python3.12 scripts/check_formal.py` with Lean and Lake 4.33.1 on PATH. This uses Lean core and the standard distribution. No external Lean package is needed.

- [Comparator](FrontierResearch.lean) defines shapes, words, conversion, raw evaluation and canonical folding.
- [Lambda terms](FrontierResearch/Lambda.lean) defines the full mixed problem as `Lambda.Equal` and proves `Lambda.unary_join` for the unary subset. This criterion concerns a common reduct.
- [Church-Rosser](FrontierResearch/ChurchRosser.lean) proves `ChurchRosser.convert_iff_join` for arbitrary untyped lambda terms, using [substitution laws](FrontierResearch/Substitution.lean). The theorem `ChurchRosser.unary_equal` proves both directions for the original unary conversion question. For the full mixed system, `mixed_iff_join` reduces conversion to a join but gives no decision procedure.
- [Head rules](FrontierResearch/Head.lean) define finite proofs on open words in `Head.J`. Only a visible unsaturated head permits the fresh-variable rule. `Head.J.unprobe` shows the unguarded rule is admissible.
- [Traces](FrontierResearch/Traces.lean) prove `Traces.mixed_iff` for **all** original mixed inputs. `Traces.blocked_iff` characterizes inequality by a relation closed under every proof option. It gives no algorithm to find such a relation. See [the argument and an infinite negative search](../notes/2026-12-13-extensional.md).
- [Variable states](FrontierResearch/Colors.lean) proves that C K and K K are unequal for C x y = x (x y). `Colors.no_finite_colors` excludes every `Traces.Blocks` certificate for that pair using a fixed finite left state on variable pairs. A comparison may still keep the identities of variables across the two words.
- [Origins](FrontierResearch/Origins.lean) proves the restriction on terminal atoms under weak reduction. Weak reduction alone does not cover η.
- [Repeated variables](FrontierResearch/Nonlinear.lean) proves `Nonlinear.stack_excludes_identity`. If the terminal binary body repeats a variable and every binary prefix keeps its first argument, no application tree over copies of the stack, or a convertible generator, is βη-equal to I. This is the nonlinear case of the identity lemma. It does not formalize the entire numeral argument.
- [Controls](FrontierResearch/Controls.lean) include a self-loop, two growing examples and two negative comparisons.

The checker compares the runtime with [the pin](lean-toolchain), builds every [listed module](audit.json), reads [the exact axiom outputs](AxiomAudit.lean) and replays each audited module with `leanchecker`. The inventory allows only the stated subset of Lean's standard `propext`, `Quot.sound` and `Classical.choice` for each theorem. The comparator computes by recursion on trees and uses derived decidable equality.
