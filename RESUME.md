# TLCA 7 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/7f582a29fd7ae4108b3252bc26146a69b7acd969) · [Research issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [Previous snapshot](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/847bf11950f96f08d342f48fbf209e629da68b64)

Main includes the verified work through `de13b083262b578376c81472d023b44464adf1fb` and supersedes the earlier draft for those results. This snapshot uses research revision `de13b083262b578376c81472d023b44464adf1fb`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Right combs and the mixed jump grammar are on main. Replay the proposed first-return controls and check both bounds on paths through computed arguments before extending the decision. The unrestricted one-letter problem remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `experiments/sole_uniform/README.md`
- `experiments/sole_uniform/exits.py`
- `experiments/sole_uniform/first_returns.py`
- `experiments/sole_uniform/return_tails.py`
- `notes/2026-12-14-sole-uniform-exits-cut.md`
- `notes/2026-12-14-sole-uniform-exits-ground.md`
- `notes/2026-12-14-sole-uniform-exits-route.md`
- `notes/2026-12-14-sole-uniform-exits-system.md`
- `notes/2026-12-14-sole-uniform-exits-unary.md`
- `notes/2026-12-14-sole-uniform-exits.md`
- `notes/2026-12-14-sole-uniform-guide.md`
- `results/sole-uniform-exits.json`
- `results/sole-uniform-return-tails.json`
- `reviews/sole-uniform-exits.md`
