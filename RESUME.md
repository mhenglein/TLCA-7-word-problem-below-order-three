# TLCA 7 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/48acb1e82635f1c32c0bf6f24c94544c862eb8a0) · [Research issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [Previous snapshot](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/84d4790ae06a846ba75193fa249e930ed94cbfcd)

Main includes the verified work through `0016f56ec4b9893d9c7bea87b2ab9e90c72b1bd9` and supersedes the earlier draft for those results. This snapshot uses research revision `0016f56ec4b9893d9c7bea87b2ab9e90c72b1bd9`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

The bounded advice count on main is per letter. Test the proposed ground cut on tied growth and determine whether witnesses can be moved to a computable ceiling in both parts. No uniform algorithm has been verified.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `RESUME.md`
- `notes/2026-12-14-sole-uniform-ground-pump-route.md`
- `notes/2026-12-14-sole-uniform-ground-pump.md`
- `notes/2026-12-14-sole-uniform-lower.md`
