# Independent check of local extraction

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [argument](../notes/2026-12-14-sole-uniform-local.md) · base `e4d5e0f356ba183635ed209045da496ed072c52d`

Two read-only Codex readers examined the extension allowing
arbitrary V₂ at SHA-256
`d624191a9a22339089905890c30b761b8e5cb566ce7487d270c46c31b3cb20b6`.
One worked without the development conversation. **Both passed
the assigned arguments** under the cited results after clarification.
A separate contributor proposed the local parsing approach.

* The d−1 short entries are d−2 tails followed by one star.
  The offset di−1 was already correct. A large F run need
  not begin at a K, so the earlier global alignment is unsafe.
* At a left stack n_t the trace gains one complete group with
  a possible change of its last entry. Taking subcontexts preserves
  local safety even when the subcontext does not satisfy the
  original lower bound on its entire trace. Only one extra safe
  piece is charged after the last base, regardless of the
  number of unary openings.
* The M intervals are disjoint. In the small case there is a
  larger literal by group 2M+2. The stated margins give both
  coordinates >T+h+3 throughout the local test. For f=1 the
  run at de+d−2 starts inside the same group or d−1 positions
  into the next. For f>1 the entry at d min(f,j) works since
  the following first coordinate is e−1≥2.
* Reversing extraction uses a path in the full system. Neither
  operand needs a bound on later F trajectories.
* The zero-column tail test applies at F_i for i>1. F₁ and
  E_j have other bounds. At d=3 the inlined Q_t rule uses the
  actual w. The mixed product at A(n_t,b) takes b nonstack.
  A maximal rise in V₂ needs d(k+1) extra left choices and
  the first right length bound dh in the auxiliary layers.

The short part, margins, zero-column scope and nonstack
premise have been clarified. Revised SHA-256
`a2a91a5d039d92662552e76642c25c1e97e5828ed6feb19bb2a6704fc4922fe8`.
See [bounded controls](../experiments/sole_uniform/README.md).
This extension is ordinary mathematics. The x,x Lean offset
lemma would have incompatible hypotheses here.
