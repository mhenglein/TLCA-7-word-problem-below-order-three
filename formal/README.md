# Checking the unary control

From the repository root run `python3.12 scripts/check_formal.py` with Lean and Lake 4.33.1 on PATH. This uses Lean core and the standard distribution. No external Lean package is needed.

- [Comparator](FrontierResearch.lean) defines shapes, words, conversion, raw evaluation and canonical folding.
- [Lambda terms](FrontierResearch/Lambda.lean) defines the full mixed problem as `Lambda.Equal` and proves `Lambda.unary_join` for the unary subset. The kernel result concerns a common reduct. [Page 3](../output/pdf/unary.pdf) explains the use of general Church-Rosser outside Lean.
- [Controls](FrontierResearch/Controls.lean) include a self-loop, two growing examples and two negative comparisons.

The checker compares the runtime with [the pin](lean-toolchain), builds every [listed module](audit.json), reads [the exact axiom outputs](AxiomAudit.lean) and replays each audited module with `leanchecker`. The inventory allows only the stated subset of Lean's standard `propext`, `Quot.sound` and `Classical.choice` for each theorem. The comparator computes by recursion on trees and uses derived decidable equality.
