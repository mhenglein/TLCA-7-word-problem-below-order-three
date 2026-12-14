# TLCA 7 · Research checkpoint

14 December 2026 · [Verified baseline](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/f53b5c1a8c40c4c991e4fee0807a8b02cf837a35) · [Coordination issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [Previous draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/c7d39a8d551279319d96510369b799f65e78a849)

Main is at `f53b5c1a8c40c4c991e4fee0807a8b02cf837a35`. The research checkout was at `6959c3de861656cba09a5025f2739fd5bacc92ee` when these files were selected. Use main for citations. Treat any additions below as provisional.

## Where to resume

The fixed-letter ground reduction is on main. Follow the cancellation plan in notes/2026-12-14-sole-uniform-cancel-route.md. Test whether a rigid argument can be replaced by a variable outside finitely many exceptional classes. The unary indices remain unbounded.

## Verification

Read the issue for current ownership and later checks before resuming. Run the following from a clean checkout with the pinned tools.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The published baseline has its own checks. This snapshot has been checked for file integrity only. New files may lack imports, registration, tests or review. Confirm the relevant results independently and carry only verified changes to a fresh branch from main. Keep this file off main.

## Differences from main

- `notes/2026-12-14-sole-uniform-cancel-route.md`
