# A tower calculation for different arguments

13 December 2026 · [A020](../research/approaches/A020.md) · ordinary proof candidate

Write T·uᵐ for T followed by m separate arguments u. Write S₀(t) = t and Sₙ₊₁(t) = Sₙ(t) Sₙ(t). Define

    B(n,m) x y = (x Sₙ(y))·yᵐ,      n ≥ 0, m ≥ 1.

**Theorem.** Full βη equality is decidable on finite application trees over K, all the B(n,m) together and all closed lambda terms in which each abstraction is closed. The proof uses [C012](../research/claims/C012.md), the [raw head test of C013](2026-12-13-bare-k.md#1-a-test-for-reaching-an-abstraction) and the [ground equation extension](2026-12-13-ground.md). There is no normalization promise. We work up to bound names and avoid capture. In particular the ordinary leaves can include all the G expressions of C012. At n = 0 the heads are exactly the repetitions of [C016](../research/claims/C016.md).

**First example.** Take B = B(1,1), so B x y = x (y y) y. Write D = λa.B. The word B B reduces to P = λz.(z z) (z z) z. Now P D reduces to (D D) (D D) D, then to B B D, and back to P D. Reducing under a binder matters. Section 3 proves that one inert name suffices for this whole call. In contrast, B B B agrees with (P P) B, which can be handled with an ordinary inert operator P P.

The main reduction in Section 1 is more general. For a head that sends several unary expressions of its second argument to its first, ending with the second argument itself, it suffices to handle trees over **one** tower at a time. The different unary expressions need not be identical. Sections 2 to 5 supply the missing calculation for the displayed family.

## 1. From one tower to arbitrary mixtures

For this section allow K and any heads

    H x y = x a₁[y] ... aₛ[y] y,      s ≥ 1,

where each aᵢ is a nonempty application tree on a single placeholder. A word is a finite application tree over these heads and the closed terms of the theorem. Write C(t) = λz.t with z fresh. A tower is D = Cᵏ(H) or Cᵏ(K) for k ≥ 0. These are βη normal.

As in [the repetition proof](2026-12-13-repeat.md), use inert symbols d(D) for towers and further inert symbols for calls. An **ordinary term** is a closed auxiliary term in which every abstraction is closed. Each d(D) must be the immediate right child of an application T d(D) where T is closed and cannot reach an abstraction. Use the raw head test treating all symbols as inert, without equations. Call this condition protection and call a negative operator inert. Call symbols themselves need no protection. In concrete readings they denote particular closed terms. The two forms of value are towers and ordinary terms. Every use of the raw test in the computation concerns the auxiliary syntax alone. It makes no assertion about a substituted concrete term. Section 4 separately proves the needed transfer for the calls of Section 2.

The rank of a tower is zero. In an ordinary term take the maximum number of counted binders along a path. Omit the following binders, still counting those inside their subterms.

1. An unused binder.
2. The binder of λz.a[z], with a any nonempty unary tree.
3. The outer binder of λz.T a₁[z] ... aᵤ[z], where u ≥ 1, T is closed and inert, and all aᵢ are unary trees.

These cases are decidable by syntax and the raw test. Rank zero allows arbitrary applications subject to protection. A binder of kind 3 can have an inert operator of positive rank. Its own omission does not omit that operator's binders.

**Sufficient conditions.** Suppose we have these two effective procedures, with common choices of symbols and their concrete readings.

- Given a tower D and any unary tree a, compute a tower or an ordinary term of rank zero whose concrete reading is convertible to a[D].
- Decide equality of the concrete readings of any two resulting values, including values built by the operations below.

Then the mixed word problem for these heads and ordinary leaves is decidable. We prove the claim by constructing product values. The raw test, if positive, returns an original abstraction subterm reachable by ordinary β steps. Those steps still hold on concrete reading by closed substitution. A negative answer also excludes reaching an abstraction by forward βη in the auxiliary syntax.

### A head on a value

Multiplying a positive-height tower by any value removes a C. A bare K adds a C to its argument. A bare H on T gives λz.T a₁[z] ... aₛ[z] z. We can compute a value of rank at most that of T for this expression. Treat the arguments as a list ending in z.

For a tower T, each C consumes one argument. If none are left, adding the outer binder restores one C. If only z remains, use η. With at least two arguments remaining after the constant binders, apply the base to the first two. Its proper body contains only the two supplied trees. Therefore the result under the binder, with any remaining arguments, is a pure unary tree of kind 2.

For ordinary T return T by η if just z remains. Otherwise:

- If T is inert, keep the expression, of kind 3.
- For a supplied λx.A with x absent from A, remove the first argument and continue on A with the shorter list.
- If x is free in A, substitute the first argument tree for x and append the remaining arguments under λz. This inserts no binder. A counted binder costs at most its original contribution. Kind 2 remains kind 2. Kind 3 keeps the same inert operator and takes new unary arguments, so remains kind 3.

Each step preserves closedness of nested abstractions and protection, since all protected pairs and all nested abstractions were closed. No strict rank drop is claimed here. In particular applying W₂ to λx.x I gives λz.z I z of the same rank one.

### An ordinary term on a value

Two ordinary terms give their literal application. On a tower D, an inert T gives T d(D). For a positive T inspect the supplied abstraction λz.A.

- For kind 1 return A.
- For kind 2 use the single-tower procedure.
- For kind 3 apply the single-tower procedure to each aᵢ[D] independently. Append the results to the inert operator in order, using d for a tower. Every new operator stays inert, since an application with an inert left child cannot reach a lambda. In particular each inserted d is protected.
- For a counted binder, cut A at maximal pieces not containing free z. These are ordinary terms. They are closed, no cut splits a closed protected pair, and no occurrence of free z lies under a nested abstraction. Each piece has rank strictly below the rank of T. Replace z by D in this finite tree and recursively multiply up the tree.

Induct on a common rank bound to prove termination and preservation of that bound. At zero no counted case is possible. In that case at positive rank the entire tree of recursive calls is over leaves of strictly smaller rank. Apply the lower-bound induction and structural induction on this finite tree. All other cases use a finite list or the assumed procedure, with rank nonincrease as proved above. The computations respect conversion by their βη steps, interpretation of the symbols and congruence. Bottom-up evaluation and the assumed comparison now prove the sufficient conditions.

## 2. Single-tower notation and calls for B(n,m)

For K towers the answer on any unary tree is a tower. A positive height on the left pops once and K on the left adds one binder to the right tower. From now on fix a base B = B(n,m). Put Dⱼ = Cʲ(B). All the powers in a single-tower calculation have this same base.

With j ≥ m we have B Dⱼ ≡ Dⱼ₋ₘ by removing the binders and using η at equality. For 0 ≤ i < m, B Dᵢ reduces to a pure unary letter Qᵢ:

    Q₀ = λz.(Sₙ(z) Sₙ(z))·z^(2m−1)
    Qᵢ = λz.(z Sₙ(z))·z^(2m−i−1)     for 1 ≤ i < m.

Indeed, Dᵢ first drops Sₙ(z) and i−1 further copies of z when i > 0. For i = 0 its two operands are Sₙ(z) and z instead. The superscripts count separate final arguments. Each Q body is an application.

Use these symbols for the potentially recurrent calls, even when two calls have the same final tower.

| Symbol | Concrete reading | Final tower D | Extra argument count h |
| --- | --- | --- | --- |
| Y | B B Dₙ | Dₙ | m−1 |
| Xⱼ for 1 ≤ j < m | B Dⱼ Dⱼ | Dⱼ | m−j−1 |

Each key includes n, m, the row and the index. A tower symbol is determined by its base and height. Use the same key on both sides of a comparison. For each occurring call symbol L impose the ground equation

    L = L·d(D)ʰ.

At h = 0 this equation is trivial. There are only finitely many symbols in any pair of outputs. The equations do not add any further calls. We prove the comparison first, then give the single-tower computation.

## 3. All forward steps of the calls

A core is one of the terms in the following two lists. A call can reduce only to a core for its own key followed by a multiple of h further copies of its own D. Each core is convertible to the call. The core itself is always an application ending in D. Its operator immediately to the left of that last D can reach an abstraction, but the entire core cannot. We verify these facts from the lists.

### Y

Set D = Dₙ and h = m−1. Define the finite sets Z₀ = {D}, and for 0 ≤ i < n define

    Zᵢ₊₁ = {D_(n−i−1)} ∪ {t u : t,u in Zᵢ}.

They are exactly the reducts of Sᵢ(D) at each level i. Induct from the singleton. The two children reduce independently. At a root contraction the left child must be the only abstraction D_(n−i) of the preceding level, which discards the right child. Conversely each possible term is attained. At level n every term reaches B and the only abstraction is B itself.

The cores for Y are

    A(t,u) = (t u) D                         t,u in Zₙ
    L(t)   = (λz.(t Sₙ(z))·zᵐ) D             t in Zₙ
    J      = (λz.(λv.(Sₙ(z) Sₙ(v))·vᵐ)·zᵐ) D
    R      = Q₀ D.

The initial core is A(B,B). Allow steps in t and u within their sets. All other choices are listed below. In each line, V means Sₙ(D).

| Core | One-step alternatives |
| --- | --- |
| A(B,u) | L(u) |
| L(t) | A(t,V)·Dʰ, or J inside the lambda if t = B |
| J | L(V)·Dʰ or R |
| R | A(V,V)·D^(2h) |

The first row uses the step at B u. In the J row the root β step leaves m−1 separate arguments after L(V). Contracting inside J instead gives R. All the displayed binders with a final bound variable repeat that variable. No η redex is omitted.

In A(t,u), the operator t u reaches B u and then a lambda. Every other final operator is already a lambda. All cores are convertible to A(B,B) by reducing the Z terms to B or by the displayed steps inside the operator. In particular the path through L(B) and A(B,V) adds exactly h copies of D and returns to the initial core after V reduces to B.

### Xⱼ

Fix 1 ≤ j < m, set D = Dⱼ, h = m−j−1 and s = h+2. Use the following list, with 0 ≤ l < j. Here U may be **any closed term**. It will be discarded. The table generates E only with U = Sₙ(D) or a reduct of that closed term. No forward step can add a free variable. Closedness also prevents an outside substitution from changing U. Thus we need no normalization argument for U.

    Aₗ   = Dₗ·D^(l+2)
    E(U) = (D U)·D^(j+1)
    L    = (λz.(D Sₙ(z))·zᵐ) D
    Fₗ   = (λz.Dₗ·z^(l+s)) D
    J    = (λz.(λv.(z Sₙ(v))·vᵐ)·z^(s−1)) D
    R    = Qⱼ D.

The initial core is A₀. In addition to steps in U the complete table, again with V = Sₙ(D), is

| Core | One-step alternatives |
| --- | --- |
| Aₗ for l > 0 | A_(l−1) |
| A₀ | L |
| E(U) | A_(j−1) |
| L | E(V)·Dʰ or F_(j−1) |
| Fₗ for l > 0 | Aₗ·Dʰ or F_(l−1) |
| F₀ | A₀·Dʰ or J |
| J | L·Dʰ or R |
| R | E(V)·D^(2h) |

At L the first argument V is additional to the m copies of D. The core E(V) uses j+1 of these m copies, leaving m−j−1. At R the same subtraction gives 2h. At J contraction inside the lambda leaves m+s−2 separate final copies of z, as in Qⱼ. Since s ≥ 2, all displayed opportunities for η are blocked by another occurrence. All towers are normal. In E(U) the first step outside U discards U, even when it contains other calls.

Both Aₗ and E(U) reach A₀ by removing unused binders. Their operators before the last D therefore reach B D and then a lambda. Every other operator is already a lambda and is reached by contractions from A₀ before applying that last argument. This proves convertibility of the cores. In particular the path through L and E(V) adds exactly h copies and returns to A₀ at the head.

In either table no transition exposes an abstraction for the entire core. D is normal. Therefore extra arguments do not interact with any core and the lists are closed under all forward βη contractions with the indicated additional arguments. This proves the claims at the start of Section 3.

## 4. Why the two readings agree

The concrete reading replaces d(D) by D and each call by its initial core. Compare ordinary terms in the auxiliary syntax using only [the ground equations of Section 2](2026-12-13-ground.md) and βη. An equality in this syntax is valid concretely. Indeed each added equation is valid by Section 3 and substitution of closed terms for the symbols transports βη steps, even in contexts that do not satisfy protection.

For the converse, mark occurrences of the replacements in the concrete syntax. In a forward path group any extra arguments produced inside a call with that mark. Steps outside the marks project to ordinary βη steps on the original symbols. The proof is as in [C016, Section 3](2026-12-13-repeat.md#3-following-arbitrary-reductions). Every protected pair is closed, so substitution cannot change part of it. Its left operator stays inert. A concrete tower mark is an abstraction but sits only on the right. A call mark never reaches an abstraction. No mark is a variable or an application ending in a free variable. This excludes a new β or η pattern crossing into a mark. An enclosing step such as λz.(T z) → T still projects when T is a mark. The negative test also transfers to the concrete reading of a protecting operator, since that closed subterm has all its own protections within it. Its projected reduct cannot be a lambda or a standalone d(D), and no call exposes a lambda.

**Recovering the marks.** We need a reading independent of the path. In the concrete reduct recognize the **outermost** occurrences of the listed cores. Replace each by its call symbol, leaving further arguments outside. Then read all remaining tower occurrences at their entire height, replacing them by d(D).

Here are the necessary uniqueness checks.

1. A literal K or B cannot arise in the ordinary part. Each contains an inner lambda depending on its outer variable. All abstractions in the ordinary part remain closed. Nor can such a base straddle a closed mark, since it has no proper closed subterm. A full tower occurring as a right child outside the actual cores must therefore be a protected argument or extra padding. Its height is fixed by the run of consecutive lambdas above the base, ending at the parent application. A tower cannot contain a whole actual core, which is an application with a closed right child.
2. The last argument of any candidate core is a tower D. Its left operator reaches an abstraction by Section 3. Thus this argument cannot be protected or extra padding. Its parent, the root of the candidate, lies in an actual core. Conversely every actual core matches the list. Taking outermost matches therefore recovers exactly the actual cores. This works even if a discarded U contains copies of entire cores.
3. The final D fixes the base and height. The only possible competition is between Y and Xⱼ when n = j ≥ 1. If the final operator is an application, its last argument in the Y list lies in Zₙ and reaches B. In the Xⱼ list that argument is D, already normal and distinct from B. If the operator is a lambda, compare the bodies. A closed leftmost head in Y's L(t) reaches B and is followed first by the nontrivial Sₙ(z). In Xⱼ's L the corresponding head is D, and in Fₗ the first argument is just z. In the J forms the open inner lambda starts its body with Sₙ(z) applied to Sₙ(v) in Y, and z applied to Sₙ(v) in Xⱼ. Finally Q₀ and Qⱼ are different pure variable trees. Their numbers of leaves already differ. These cases distinguish the symbols.
4. After removing those cores all remaining bases belong to complete tower arguments. A standalone tower has no parent application and cannot be a reduct of an ordinary term. Two towers compare by syntax.

By Church-Rosser take a common concrete reduct of two convertible readings. The recovery gives the same auxiliary term from either history. Project the outside steps first, then add the recorded multiples of h at each surviving call using its ground equation. Copies can receive different numbers of arguments. Erased occurrences need no adjustment. This proves the converse. The auxiliary comparison therefore decides exactly the required equality.

## 5. The entire algebra over a single tower

We must still compute a value for **every** tree over Dₖ. It is insufficient to recognize the special calls alone. Work with the same fixed base B throughout this calculation.

Let F(T) = λz.(T Sₙ(z))·zᵐ. In concrete terms this is B T after a β step. Keep powers Fᵇ(T) as finite instructions until an ordinary output is needed. We use the following forms.

- A tower Dⱼ.
- An inert ordinary term of rank zero in which every abstraction body is an application. Call such a term N.
- Fᵇ(Qᵢ) for b ≥ 0, 0 ≤ i < m, or Fᵇ(N) for b ≥ 1.

In particular Y and every Xⱼ are N. Each is a single inert constant of the auxiliary language. It contains no binder, needs no protection and has rank zero. The fact that their concrete readings cannot reach a lambda follows from the two contraction tables, independently of this syntactic test.

To materialize Fᵇ(Qᵢ), push each application to Sₙ(z) through the preceding unary definition by β, renaming as needed. This gives another pure unary body, still an application. For Fᵇ(N) with b ≥ 1, the same calculation gives an inert operator N followed by nonempty unary argument trees under one binder, of kind 3. Thus all nontower results have rank zero and every abstraction in them has an application as body.

**Inert products.** Any application of two materialized nontower results is N. Indeed in the raw head table all entries start at bottom. Evaluating any letter body with these entries gives bottom because that body is an application. The initial table is already fixed. An application at the top therefore also gives bottom. For precision, if T is Qᵢ or N, the materialization of Fᵃ(T) has this property about its abstraction bodies at every a ≥ 0. At zero it is part of the definition. A further wrapper either puts the inert T under a binder with an application body or substitutes Sₙ(z) in the preceding body and appends m arguments. The result still has an application body. It introduces no nested abstraction. Thus for every materialized nontower V, the product Fᵃ(T) V is N, including at a = 0. The table argument uses no bound on reduction length.

The following operations only use already justified identities.

1. To append a tower Dⱼ to N, form N d(Dⱼ). This is protected and again N. Appending a nontower to N uses the preceding paragraph.
2. With tower on the left, pop a positive height. For B on a tower Dⱼ use Section 2. For B on a nontower increase its F exponent by one, starting with exponent zero on N.
3. To compute V = Sₙ(Dⱼ), squaring a positive height lowers it by one. Squaring B gives Q₀. Every further square is an inert product. Thus V is D_(j−n) for j ≥ n, Q₀ for j = n−1, and N for smaller j.

It remains to apply a letter or a positive F power to a tower. Call a tower, Qᵢ or N a **simple result**. No F power of positive exponent occurs in a simple result.

### A tower followed by a list of one repeated tower

To compute Dₗ·Dⱼᵘ, pop up to l times. If u ≤ l the result is D_(l−u). Otherwise let v = u−l > 0, so the remaining expression is B·Dⱼᵛ.

- If j ≥ m, consume the v arguments one by one. A positive height decreases by one and height zero becomes j−m, by Section 2. Every intermediate term is represented by a tower.
- If j < m and v = 1, return Qⱼ.
- For j < m and v ≥ 2, use Xⱼ if j > 0, or Y if j = n = 0. Append v−2 protected copies of Dⱼ to this call.
- The remaining possibility is j = 0, n > 0, v ≥ 2. Here B B B reduces to Q₀ B and then to (V V)·B^(2m−1) for V = Sₙ(B). This V is a nontower. Thus V V is N. Append the indicated B arguments and the remaining v−2 copies by protection.

All answers are simple. No step of this list calls a general product on the same data.

### A pure letter followed by a tower

Let V = Sₙ(Dⱼ) as above. The first letter gives

    Q₀ Dⱼ → (V V)·Dⱼ^(2m−1).

For j < n the product V V is N. For j = n the original Q₀ Dⱼ is an actual core of Y. For j > n, V V gives D_(j−n−1), so use the tower list calculation.

For 1 ≤ i < m the other letters give

    Qᵢ Dⱼ → (Dⱼ V)·Dⱼ^(2m−i−1).

For j > 0 this discards V and uses the tower list starting at D_(j−1). At j = 0 and n = 0, V = B. Use that list starting at B with 2m−i further copies of B. At j = 0 and n > 0, V is a nontower. Here m ≥ 2 and 2m−i−1 ≥ 1. Consume one of the copies after B V. The redex B V B gives (V V)·Bᵐ, so the product is N with further protected arguments. In particular no extra F wrapper survives. All answers are again simple.

### A wrapper followed by a tower

We now know how to append any finite list of towers to a simple result. Each such application gives another simple result by the preceding cases. To apply Fᵇ(T) with b > 0, where T is Qᵢ or N, use

    Fᵇ(T) Dⱼ → (F^(b−1)(T) V)·Dⱼᵐ.

If V is a nontower, the product in parentheses is an inert product. Otherwise it is an application to a tower with a strictly smaller exponent b. Induct on b, using the letter and N calculations at zero. Append the final m arguments only after obtaining the simple result of that shorter calculation. This returns a simple result and terminates.

The three forms are therefore closed under product. Process every finite tree over Dₖ bottom up. All remaining powers can be materialized as described above. This supplies the first condition of Section 1. Section 4 supplies the other, and the theorem follows.

## 6. Checks and limits

- For B(1,1), D₀ = B gives the inert product (Q₀ Q₀) B up to conversion in B B B. At D₁ the call Q₀ D₁ is Y with h = 0. At D₂ the same letter gives D₀ D₂, hence D₁. The three rules have different outputs.
- With B(1,2), D = D₁, the calls B D D and B B D use the same tower. The former adds zero copies, the latter one. The auxiliary equations separate these symbols. The independent height and period indices matter even here.
- When n = 0, the Y period is m−1 and each Xⱼ period is m−j−1. Since B(0,m) = W_(m+1), these are precisely the periods of C016.
- Across bases, applying B(n,m) to B(p,q) gives λz.(Sₙ(z) Sₚ(z))·z^(q+m−1). This is a pure unary function regardless of how different n and p are. When this result receives a tower, all its copies of the argument use that one tower. No fixed finite set of bases is required.

The common last variable and the closed unary descriptions of the preceding arguments are used in Section 1. The special square iterates are used in Section 5. An arbitrary unary tree a[y] in place of Sₙ(y) need not reach a tower by successive squaring or become inert after two more squares. For instance a[y] = y (y y) gives B (B B) at y = B. This is an active wrapper. A general proof would have to replace the classification of V. Bodies in which both inputs occur inside an argument, or whose new argument itself becomes head, also lie outside the sufficient conditions. No claim of a general decision or priority is made.
