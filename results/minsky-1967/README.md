# Checking the Turing simulation

[Result and scope](../../notes/minsky-1967.md) · [Paper](../../output/pdf/minsky-1967.pdf) · [Verification record](verification.json) · [Issue 235](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/235)

## Reproduce the proof

Use the repository's standalone Lean and Lake 4.33.1 and Python 3.12. The proof commit is [0d40497](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/0d40497bf68381356e1471e2415b9fcd78afeac2). [1322319](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/1322319f512cb4e94bf54e49f349dfec181c6220) adds the executable checks. [7eb80ca](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/7eb80ca6e71b78772f00626a2fa7ab2dcbe29307) adds the paper. Neither later commit changes the proof.

From the root of a checkout containing those commits, use an empty output directory. The following commands use the current committed sources and leave the checkout untouched.

```sh
set -eu
export LEAN_NUM_THREADS=1
proof_dir="$(mktemp -d)"
git archive HEAD formal results/minsky-1967 | tar -xf - -C "$proof_dir"
(
  cd "$proof_dir/formal"
  lake env lean --version
  lake build +FrontierResearch.Minsky
  for part in Trace Tape Encoding Binary Layout Book Simulation Behavior Words
  do
    lake env leanchecker "FrontierResearch.Minsky.$part"
  done
  lake env leanchecker FrontierResearch.Minsky
  lake env lean ../results/minsky-1967/Example.lean
)
python3.12 "$proof_dir/results/minsky-1967/audit.py" > "$proof_dir/audit.log"
tail -5 "$proof_dir/audit.log"
```

**PASS.** A fresh archive of the proof commit produced all ten modules. The kernel replayed the nine files under `Minsky/` and the umbrella module. All 64 local source files in the import closure matched the checkout byte for byte. The exact example and audit files were checked against that clean build. The proof and example use the existing pinned distribution without external Lean packages.

[The audit](audit.py) checks the signatures and prints the dependencies of each named definition, theorem, abbreviation, structure and inductive type in these files. It compares the axiom sets against [the exact inventory](axioms.json) and the example output against [the recorded executions](executions.txt). The counts exclude generated projections and recursors. The kernel replay covers the compiled modules. Example declarations are checked by Lean directly.

| Dependencies | Proof | Example |
| --- | ---: | ---: |
| None | 49 | 3 |
| `propext` | 10 | 2 |
| `propext`, `Quot.sound` | 46 | 5 |
| Those two plus `Classical.choice` | 24 | 5 |
| Total | 129 | 15 |

The last row of dependencies includes the main equivalences. `program` uses `propext` and `Quot.sound`. `encode` and `input` use no axioms. No new axiom, proof placeholder or native decision shortcut occurs. At the contribution revision, the shared inventory did not yet include these modules. The [combined replay](../sole-check.json) now includes all of them and also runs this scoped audit.

## Executable controls

[Example.lean](Example.lean) proves two exact terminal configurations, a divergent input, a positive target comparison and a negative consecutive comparison. It also proves numerical output 2 for the one-move machine on input 3 and no numerical output on input 0. The proofs are independent of the execution budget.

The first output line gives the 13,441 instructions in the two-state CM2 program. The remaining lines count individual lookups with a successor, up to 100,000 per run. A halt is a missing lookup. A return means that after a positive number of steps the **entire** starting configuration recurred. Return tests begin at a state block. The other tests start at program entry. A cutoff would give `none`.

| Machine and input | Steps | Observed address, A, B |
| --- | ---: | --- |
| CM2, mark immediately right | 419 | Halt at (13441, 2, 0) |
| CM2, marks on the left and under the head | 532 | Halt at (13441, 10, 0) |
| CM2, blank | 132 | Return to (2, 1, 0) |
| Book, mark immediately right | 807 | Halt at (40324, 2, 0) |
| Book, blank | 232 | Return to (7, 1, 0) |
| CM2 after cleanup, mark immediately right | 423 | Halt at (13443, 0, 0) |
| CM2, one move, delimited 1 | 2,790 | Halt at (8989, 5, 0) |

## Independent internal review

**PASS with scope qualifications.** A separate read-only reviewer read the exact proof revision, source definitions and theorem dependencies. The reviewer rechecked the example and companion at the revisions above. This was an internal mathematical reading. The build and kernel replay were performed separately.

* The reviewer checked the binary-tape convention against Minsky and both cases of subtraction against Dudenhefner. The mathematical scope is the directed successor allowed on p. 257, with missing code for halt. We clarified the difference from the earlier instruction table on page 2.
* The review covered distinct, valid state addresses, both moves, empty sides, scratch restoration, positive paths, stripping, initialization and preservation of the final encoded counters in `result`, `Book.result` and `minsky`. The common exit forgets the terminal state. Far blank padding is unobservable.
* The reviewer checked `fixed`, `shared` and `tests` against the existing cleanup and comparison theorems. The separate `graph` theorem requires an equivalence and a supplied paired-graph recognizer. The statement gives one reduction for each such relation.

## Paper

A second Tectonic 0.17.0 build from an archive of the paper commit matched the checked-in PDF in extracted text, 96 dpi page images and link annotations. All three rendered pages were inspected. All 23 repository link annotations resolve to the pinned source files. All line anchors point to the named declarations. A link can span two annotations. Source links use the exact proof and example commits.

```sh
set -eu
paper_dir="$(mktemp -d)"
tectonic --only-cached -o "$paper_dir" paper/minsky-1967.tex
for pdf in output/pdf/minsky-1967.pdf "$paper_dir/minsky-1967.pdf"
do
  pdftotext -layout "$pdf" - | shasum -a 256
  pdftoppm -r 96 "$pdf" | shasum -a 256
  pdfinfo -url "$pdf" | sort | shasum -a 256
done
```

## Repository checks

The shared checks use the proof revision on base `ec315f58d8c40ca24bfc0fbc292889b5f97d6807`. Run the following from a clean checkout of that commit. The output directory must be new and outside the checkout.

```sh
checks_dir="$(mktemp -d)"
LEAN_NUM_THREADS=2 python3.12 scripts/reproduce.py --formal --output "$checks_dir/run"
```

The first clean attempt passed 35 tooling tests and nine experiments. E006 reached its 120-second limit, so its status was UNKNOWN and that attempt stopped before the shared formal gate. A fresh retry on the same revision and unchanged limits passed all 35 tests and all ten experiments. E006 took 74.762 seconds. The individual experiments retain their own finite scope and inconclusive cases.

**PASS.** The [fresh-clone receipt](repository-check.json) has SHA-256 `5ff71b41c4a3d5521f9d105f6b8d07a05f9ab8d7c0fcd2153295c1a37f744260`. Its 562 source digests matched an independent Git archive of the proof revision. The shared formal gate passed 1,138 exact axiom checks and kernel replay of 80 existing modules. That historical gate did not include the new proof. The subsequent joint replay includes the ten modules.

## Integration boundary

The branch started on live main at the stated base. Main advanced to `8fa20d588c8947457a3df3a4ceebef5aebeecc52` during verification. No imported module changed and none of the new paths overlap that update. This branch preserves the original base. The shared records and imports, including references to the earlier external argument, remain for the integrator to update. No combined build of the two branches is claimed here.

The [combined check](../sole-check.json) and [composition review](../../reviews/sole-tape.md) now cover the released simulation and the public pair. The initial publication evidence above refers to the original layout. For the later edition see [the article check](../../reviews/sole-publication.md).
