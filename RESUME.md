# TLCA 7 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/39c7ecc4a3cde24b6dbac8c5f52adf8d7832e1c0) · [Research issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [Previous snapshot](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/302b9ac525346cbd42c80f33309b68baf7f78644)

Main includes the verified work through `dbd916e1bdbf80facbcd7d4d7ea10ad329eacee3` and supersedes the earlier draft for those results. This snapshot uses research revision `dbd916e1bdbf80facbcd7d4d7ea10ad329eacee3` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Main proves reflection at a sufficiently long rigid prefix in the stated family. Test whether counts of boundary questions yield computable thresholds without an equality oracle. The pumping route is exploratory and the unrestricted one-letter problem remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `notes/2026-12-14-sole-uniform-pump-route.md`
