# TLCA 7 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/7ca62979cbc3148d136d7b61d4de1cafc788c9d0) · [Coordination issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [Previous snapshot](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/d66e0ed242576d4136b41a017fa05c7ffe1e40b8)

Main now includes work through `61c4dc580ce5ea2bb8b6a59eae730e3dbcfe0a5a` and supersedes the earlier snapshot for that work. This draft uses source revision `61c4dc580ce5ea2bb8b6a59eae730e3dbcfe0a5a` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

The four offsets and slot count cannot bound observation depth. Use the mirror and metric notes to test a bound depending on the whole letter. Compare with the symbolic inspection controls before claiming a decision.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

- `experiments/sole_uniform/mirror.py`
- `notes/2026-12-14-sole-uniform-metric.md`
- `notes/2026-12-14-sole-uniform-mirror-route.md`
- `notes/2026-12-14-sole-uniform-mirror.md`
- `notes/SoleUniformMetric.lean`
- `results/sole-uniform-mirror.json`
