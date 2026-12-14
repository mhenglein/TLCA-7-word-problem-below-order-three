# The prefix must work for both targets

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-pair-route.md) · ordinary proof, part 1

Assume one tied pass of [the
first-return test](2026-12-14-sole-uniform-exits.md).
Use the [address notation](2026-12-14-sole-uniform-address-paths.md),
including P=X_m and Q=Y_f at the
ceilings m=H+c−a and f=H. Use
two free targets

    I=X_{m+a}=X_{f+c},       D=Y_{m+b}=Y_{f+e}.

Both starting names have direct
paths to both, on a fresh parameter
in the unary pass. For I take a
maximizing first return from the
table. Intervening positive rules
are active, as are low unary names
that must be passed to reach a
nested literal. As in the proof
for D, no high unary can hide a
relevant call in its argument.

Use costs (#R,#L) in lexicographic
order, with componentwise addition
and subtraction. For any target j
in {I,D} let p_j and q_j be the
minimum direct costs from P and Q
respectively. Write P_j,Q_j for
the corresponding minimum word
sets. In either pass the sets are
nonempty and finite since cost
determines length. Use r at least
twice the greatest number of R in
these four sets. Only the unary
pass needs an effective bound on r
independent of H.

## 1. Old terms

Take as old symbols the names
reachable from the inputs by the
active call graph with **both**
P,Q denied outgoing edges. Include
also P,Q themselves. A term using
only these names is old. Keep
ordinary syntax such as J and
stack and prefix labels available.

Neither target is old. Indeed
look at the first boundary from
the inputs or the last return
to the target, using [the low
bounds](2026-12-14-sole-uniform-exits-cut.md#2-low-names).
An active boundary other than P,Q
falls short in either column.
This works even though high
unmarked rules outside the old
alphabet can introduce I.

An exposure on old terms at other
roots preserves old syntax, since
root edits use active calls with
no opening of P,Q. In the unary
pass take the [same lower bound
on both ceilings](2026-12-14-sole-uniform-address-transport.md#1-a-bound-on-changes-of-parameter)
with the enlarged r. The proof
there that every P,Q hit in budget
has old parameter still applies.
Indeed it only uses preservation
of the original argument on high
new labels and an upper bound on
all new counts in ground rules.
It places no restriction on which
labels may be old.

Thus on a path in budget from
an old term to **either** target
there is a last hit at P or Q.
Its suffix is direct on the formal
start. For ground rules omit
any restriction on budget. This
gives [the transport argument](2026-12-14-sole-uniform-address-transport.md#2-last-visits)
for both sets.

## 2. Simultaneous necessity

Suppose that an old term rooted
at P equals an old term with
different root at these ceilings.
For both targets p_j≥q_j. Equality
for even one target forces the
other term to have root Q. In
that case apply both directions
to obtain

    P_I=Q_I,       P_D=Q_D.

Otherwise p_j>q_j for both targets.
In that case there must be a
nonempty set T of nonempty words
with

    P_I=T Q_I,     P_D=T Q_D.                              (1)

In particular

    p_I−q_I = p_D−q_D.                                     (2)

To prove these assertions apply
the one-target transport first.
For every word of P_j it gives
a split v u at a Q hit in the
other term with u in Q_j and v
nonempty of cost p_j−q_j. On the
original term along v there is
no P,Q after the start. Take any
word z in Q_k for the other target
k. Transport v z back to the
original side. This costs at most
r right choices. There cannot be
a P,Q hit strictly after v since
it would leave less than q_k,
the global minimum from an old
start to k. This uses the last-hit
argument on the full path from
the original term. Thus v z is
itself direct from formal P. So

    p_k ≤ p_j−q_j + q_k.

Interchange the targets to obtain
(2). Hence v z belongs to P_k.
Together with the one-target proof
this gives (1), taking the union
of all split prefixes for both
targets. The argument includes
prefixes along which paths for
the two targets diverge immediately
at the hit.

The same conclusions with roles
reversed hold for an old Q term.
Consequently failure of (2) alone
suffices for [joint deletion](2026-12-14-sole-uniform-address-transport.md#4-joint-deletion).
At equal costs the sets must be
identical for both targets. For
unequal costs orient the more
expensive sets on the left. If
(1) is impossible, joint deletion
again follows. When the sets are
given by finite lists with affine
left runs, try all split prefixes
as before, requiring **both** sets
to be covered using prefixes that
work in both products. This test
stabilizes effectively. When the
lists are large one can also use
(2) alone if an effective threshold
for its failure is available.
