# TLCA 7 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/ca12ed18b6477be37509e3976747ccbd6968af3b) · [Research issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [Previous snapshot](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/99e6c6136e6def772cf48f1a8f83c3bfddfa19ab)

Main includes the verified work through `8f4a11f1aa29ba1c362f76cfdd3594b895426760` and supersedes the earlier draft for those results. This snapshot uses research revision `8f4a11f1aa29ba1c362f76cfdd3594b895426760`. This draft now matches the published research. Earlier work is preserved in the branch history.

## Where to resume

The decision for all leaf lists and the new finite path test are on main. Test whether fewer visible occurrences can still control both arguments. The unrestricted one-letter problem remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

The previous draft is superseded by main. Only this resumption note differs.
