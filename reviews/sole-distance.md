# Review of the distance to an exceptional constant

14 December 2026 · [issue 402](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/402) · [initial note](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/c05a9733f8dcf3633fd46de7b9c928d48d804c7c/notes/2026-12-14-sole-distance.md) · [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/72dbc95c876253892e5e57da9d4735f60f70d1b4/notes/2026-12-14-sole-distance.md) · [revised paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/72dbc95c876253892e5e57da9d4735f60f70d1b4/paper/distance.tex)

**First reading.** The reader accepted the use of [C121](../research/claims/C121.md) subject to exactness of the value equations. For M=1 and d=3 the first steps are F₁, F₂, K(2,1), K(1,1). In general go from K(1,s) to K(s,s+1), then lower the first index to one. This reaches E_b for b≥9. The reader withheld approval on three points.

1. Other tails may contribute F_s and K(s,s+m) for smaller m. Why is there only one constant, and why can no intermediate value on the proposed address equal an exception?
2. How does each rigid context retain its input when a rule can introduce a prefix, another unary name or duplicate the parameter?
3. What exactly must agree at both ends of the repeated segment?

**Resolution and recheck.** The same reader passed the revised proof after checking all three changes.

* Only the selected argument remains after the right choice. Following its left path reaches K(s,s+M), then K(s+M,s−1), providing the forbidden run through W_{b−1}. Before the right choice the shifted start lies inside the first short part. For M=1, d=3, p=1 even the shorter run through W_{b−2} begins at offset one in Q_b(K(b,b+1)). Alignment excludes it there in E_b.
* In a formal rigid subcontext with no literal K the operator at J and the parameters at Q and Z are proper rigid subterms. The only possible endpoint is the hole. Decoding the finite chain down to the hole or a J frame over the original suffix supplies the same argument at every copy. A prefix always takes a nonstack.
* At every visit, including the endpoints, the two side distances agree. This common distance never drops below its starting value. Both original tails have strictly smaller distance throughout. The final height may exceed the starting height. The repeated moves do not need the later distance tests.

**Final check.** The same reader checked the [expanded edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/966cb97c98af837b706e0f0b97aa79de6776bae7/paper/distance.tex) independently of the [fresh reader](sole-distance-paper.md). They passed the explicit calculation of complete and short blocks, collection of all constants in the finite proof, projection without the selected rule, induction at both children and the rule for two nonempty lists. No objection remains for the stated grammar. This reading is an internal mathematical review. The specific [decision](../research/claims/C135.md) is outside Lean.
