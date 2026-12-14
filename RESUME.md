# TLCA 7 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/f24ceadecebd72eee8475cfae78e408a5b605769) · [Research issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [Previous snapshot](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/be43448146111d5fb53475ecf3a7cb952ee00f86)

Main includes the verified work through `21b6994f3605ed95767a1974b4c7993c79f4f867` and supersedes the earlier draft for those results. This snapshot uses research revision `21b6994f3605ed95767a1974b4c7993c79f4f867`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

The uniform algorithm now covers all lists beginning with x. Check whether repeating the final argument allows recovery of the preceding argument. The unrestricted one-letter problem remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `notes/2026-12-14-sole-uniform-leaves-bounded.md`
- `notes/2026-12-14-sole-uniform-leaves-period.md`
- `notes/2026-12-14-sole-uniform-leaves-route.md`
- `notes/2026-12-14-sole-uniform-leaves.md`
