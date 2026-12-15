# Exact matches and finite resolution in eleven algebraic bases

**Two binary recording rules can agree on every exact match after a relabelling of words, yet give sharply different answers through a finite grid.** We prove this for the positive roots $Q^4=Q+1$ and $\psi^4=\psi^3+1$. We also determine the least integer refinements for six bases and give uniform exponential bounds for five others, using the eleven polynomials in Table 1 of [Akiyama, Feng, Kempton and Persson](https://arxiv.org/abs/1801.07118).

## A worked example

Choose two independent, uniformly random 100-bit words. Compare their numerical values by asking whether they land in the same cell. Divide each base's natural width by 81. Allow any translation of the grid.

| Base | Fraction of apparent matches that are exact value matches |
|---|---:|
| $\psi \approx 1.380278$ | 100% |
| $Q \approx 1.220744$ | At most $567(885/1000)^{100}$, less than 0.281% |

The unconditional exact match probabilities are **equal**. The difference comes from the extra unequal pairs that the grid merges. The example compares equal *relative* refinement. In the normalized coordinates below the absolute widths are $\psi^{-100}/81$ and $Q^{-100}/81$, which differ. The second percentage is a bound on a conditional probability, not a simulation or an error rate over all pairs. `scripts/audit.py` evaluates the bound with rational arithmetic.

## Experiment and scale

Let $u=(u_0,\ldots,u_{n-1})$ be a binary word. Write

$$
V_\beta(u)=\beta\sum_{i=0}^{n-1}u_i\beta^i,\qquad
X_\beta(u)=\beta^{-n}V_\beta(u).
$$

The stored coordinate starts at zero. Appending a bit $b$ gives $X_{n+1}=X_n/\beta+b$ (`Resolution.reading_step`). The grid label is $\lfloor mV_\beta(u)-t\rfloor$, so the half-open cells have width $\beta^{-n}/m$ in $X$, for positive integer $m$ and arbitrary real shift $t$ in cell units. The factor $\beta$ in $V$ matters for the thresholds. Our conventions start at exponent zero in $X$ when reading the word backwards. The grid becomes finer with length even at fixed $m$.

For two independent uniform words of the same length let $p$ be the probability of equal values and $q$ the probability of equal labels. Each probability counts ordered pairs with denominator $4^n$. Exact equality implies label equality, so $p/q$ is the exact share among observed matches. Equality of values can occur for distinct words. At $\rho^3=\rho+1$ the digit polynomials $x^3$ and $1+x$ agree (`Resolution.cubic_alias`). No claim of recovering the entire word is made.

## Five compared theorems

[Challenge.lean](Challenge.lean) contains all definitions and statements. [Solution.lean](Solution.lean) and its imports give the proofs.

1. `Resolution.eleven_bases` proves the eleven clauses below for every positive real root of each indicated polynomial, all lengths $n\ge1$, positive integer refinements $m$, and all shifts $t$.
2. `Resolution.quartic_pair` proves an isomorphism of the exact coincidence relations, equality of exact probabilities, and a bound on the ratio of observed probabilities for the quartic pair.
3. `Resolution.threshold` turns the separation and witness clauses of `Resolves` into an **if and only if** for every positive integer $m$.
4. `Resolution.eventually_false` shows that if `Fades` holds with $0\le r<1$, then for each fixed positive integer $m$, all sufficiently large lengths have a false match at **every** grid shift.

5. `Resolution.cubic_exact_gap` proves that the **least nonzero scaled difference at the plastic number is exactly $\rho^{-9}$ for every $n\ge17$**, with the lower bound valid for all lengths. Dividing by $\rho^n$, the normalized gap is $\rho^{-(n+9)}$.

### Six least refinements

A `Resolves` row has $0<p\le q\le 1/2$, $q\le Kp$, and retained score ratio $R\ge 1/(2K-1)$. The labels test equality of values correctly for every length and offset exactly when $m\ge K$.

| Polynomial | Least $K$ | States in separation certificate | Counterexample length at $K-1$ |
|---|---:|---:|---:|
| $x^2-x-1$ | 1 | 7 | No smaller positive integer |
| $x^3-x^2-x-1$ | 1 | 7 | No smaller positive integer |
| $x^4-x^3-x^2-x-1$ | 1 | 9 | No smaller positive integer |
| $x^3-x^2-1$ | 5 | 51 | 6 |
| $x^3-x-1$ | 13 | 181 | 17 |
| $x^4-x^3-1$ | 81 | 1,255 | 24 |

In the plastic row, $12<\rho^9\approx12.56350483<13$. The exact gap has a useful interpretation. The smallest difference at length $n\ge17$ has the size of a natural cell nine levels finer. This scale count is distinct from a time duration.

For example, at $\rho$ the witness in [S5.lean](Resolution/S5.lean) has scaled difference $\rho(4+\rho-3\rho^2)\approx0.07959562349$. Its product with 12 is less than one. Place the left endpoint of a cell at the smaller value to obtain a false match. The proof covers all smaller positive refinements with the same pair. We make no minimality claim for these witness lengths or for the constants in the probability bounds.

### Five exponential bounds

A `Fades` row satisfies $0<p\le q\le1/2$ and both $p/q\le 7mr^n$ and $R\le 7mr^n$. These estimates are uniform in the grid offset. They are useful when the upper bound falls below one. A target $p/q\ge c>0$ requires $m\ge(c/7)r^{-n}$, a necessary condition alone.

| Polynomial | Certified $r$ |
|---|---:|
| $x^4-x^3-x^2+x-1$ | 853/1000 |
| $x^4-x^3+x^2-x-1$ | 682/1000 |
| $x^4-x^2-1$ | 790/1000 |
| $x^4-x-1$ | 885/1000 |
| $x^4+x^3-x^2-x-1$ | 664/1000 |

### Why the quartic pair is useful

The negative root $-1/\psi$ is a conjugate of $Q$. A digit difference polynomial vanishes at one if and only if it vanishes at the other. Complement the bits at odd zero-based indices and reverse the word. For the resulting bijection $T$,

$$
V_\psi(Tu)-V_\psi(Tv)=\psi^n\sum_i (u_i-v_i)(-1/\psi)^i .
$$

This transports entire classes of equal values. For all $n\ge1$, $m\ge81$ and independently shifted grids, the proof gives

$$
\frac{q_\psi(n,m,t')}{q_Q(n,m,t)}
=\frac{p_Q(n)}{q_Q(n,m,t)}
\le 7m(885/1000)^n .
$$

Thus a table of exact coincidence multiplicities alone cannot determine the finite-grid comparison at the respective natural widths. The argument concerns positive $\psi$. It does not set $\psi=1/Q$.

## What the information quantity measures

Consider a binary statistical experiment. Vary the weight $a$ on the exact-match class, keeping the two conditional word-pair laws fixed at their original uniform-pair values. Under exact observation the success probability is $a$. Under grid observation it is $a+(1-a)f$, where $f=(q-p)/(1-p)$ is held fixed. At $a=p$ the latter probability is $q$ and its derivative is $1-f$.

The expected squared Bernoulli score for probability $u$ and derivative $v$ is $I(u,v)=u(v/u)^2+(1-u)(-v/(1-u))^2$. The ratio in the statements is

$$
R=\frac{I(q,1-f)}{I(p,1)}=\frac{p(1-q)}{q(1-p)}.
$$

Lean defines the score expression directly and proves the simplification and bounds. The statistical interpretation follows from the specified mixture. No derivative with respect to the base, elapsed time or the digit bias is asserted. These statements concern a binary comparison, without attributing the ratio to the information in an entire word.

## Proof guide

- [Counts](Resolution/Counts.lean) groups ordered pairs by value and then by label. Cauchy–Schwarz controls merging. No cell has probability above $1/2$, since words sharing all bits except the first differ in scaled value by $\beta>1$. These observations give the score bounds.
- [Gap](Resolution/Gap.lean) evaluates a digit difference by transitions $z\mapsto\beta z+d$ with $d\in\{-1,0,1\}$. If $|z|>1/(\beta-1)$ the magnitude grows under every subsequent transition. For the remaining states the six `S` files check finite transition tables, exact polynomial identities and rational enclosures. Each nonzero scaled gap is at least $1/K$. The state counts include boundary states and need not match a graph pruned to returns to zero.
- [Clock](Resolution/Clock.lean) checks the same 181 states with a stricter test. Outside zero and a distinguished pair of opposite states every positive gap is at least $1/12$. At the exceptional positive state the identity $\rho^{10}(4+\rho-3\rho^2)=1$ follows from the cubic. Appending zero bits at the high end preserves the scaled witness.
- [Irred](Resolution/Irred.lean) and [Decay](Resolution/Decay.lean) relate real equality to divisibility by a monic irreducible polynomial. The prior exact count certificates give $\beta^n p\le r^n$ via [Four](Resolution/Four.lean) and [Quartic](Resolution/Quartic.lean). At most $7m\beta^n$ cells can be occupied, giving $q\ge(7m\beta^n)^{-1}$. [Eventual](Resolution/Eventual.lean) converts the estimate to a statement about pairs.
- [Reverse](Resolution/Reverse.lean) proves the word bijection and the conjugate argument. [Pair](Resolution/Pair.lean) combines these with the observed-probability estimates. [Reading](Resolution/Reading.lean) proves the threshold equivalence and the two elementary examples.

## Scope and verification

The qualitative relation between Pisot numbers and signed digit spectra predates this entry. The contribution here is a kernel-checked finite-resolution comparison including sharp integer thresholds, quantified loss and the paired quartic experiment. See [ORIGINS.md](ORIGINS.md) for the relation to existing theorems and formalizations. The table is fixed. There is no classification of all bases and no assertion about physical relaxation, thermodynamic time, or the Kakeya conjecture.

Use the pinned toolchain and run `lake exe cache get`, `lake build`, then `lake comparator` on a supported Linux host. Run `python3 scripts/audit.py` for the independent source and numerical checks. See [BUILD.txt](BUILD.txt) for the local checks and [MATHLIB_DEFINITIONS.md](MATHLIB_DEFINITIONS.md) for the definition audit.
