# What a finite trace determines

The first two inverse returns of one normalized radical tower are $1/2$ and $1/4$. Can another trace match those values while containing an exponentially growing term? Yes. The Lean example `two_returns_insufficient` compares

$$
A_m=2^{-m}, \qquad B_m=2^{-m}+3^m-3\cdot 2^m+3.
$$

The first two samples agree. At $m=3$ the values are $1/8$ and $49/8$. A finite sample count becomes meaningful once the number of possible distinct bases is bounded.

## A bound for a finite window

[`SpectralSupport`](../Curvy/SpectralSupport.lean) works with a sum over a finite set $S$ of distinct complex numbers,

$$
T_m=\sum_{a\in S} c_a a^m.
$$

Suppose $|T_m|\le C R^m$ for $n\le m<n+|S|$, with $C,R\ge0$. For each $a\in S$, `window_bound` gives

$$
|c_a|\,|a|^n\prod_{b\in S\setminus\{a\}}|a-b|
\le C R^n \prod_{b\in S\setminus\{a\}}(R+|b|).
$$

The proof replaces $T_m$ by $T_{m+1}-bT_m$ for each competing base $b$. Each replacement consumes one sample, removes that base and costs a factor $R+|b|$ in the bound. The product on the left explains why nearly coincident bases can make recovery from noisy samples unstable.

Two consequences use different hypotheses.

- **Exact agreement.** Apply the estimate to the difference of two expansions with $C=0$, $R=1$ and $n=1$. The first $K$ positive samples determine every nonzero coefficient if the union of possible nonzero bases has size at most $K$. Two expansions with at most $d$ bases each therefore need at most $2d$ samples. Positive samples never detect a zero base.
- **Growth at every return.** If the same $C$ and $R>0$ work for all positive $m$, move the window arbitrarily far out. For $|a|>R$ the factor $(|a|/R)^n$ is unbounded, forcing $c_a=0$. No lower bound on separation across different finite sets is needed.

[`ReturnRigidity`](../Curvy/ReturnRigidity.lean) groups repeated bases. Equal samples determine the sum of their weights. With weights $+1$ this is multiplicity. Signed contributions at the same base can cancel. The theorem `trace_comparison` combines a growth bound on one sequence with an exact expansion of that sequence and an absolute weight budget $M$. It gives $|T_1|\le MR$ independently of $C$.

The motivation is the two descriptions of progression sums in [Lichtman, Proposition 1, pp. 2–3](https://github.com/primitiveprime/TwinGoldFqt/blob/67d6ad6bf08ec995e388916cc9f79ba55e717019/TwinGoldFqt.pdf) and the shift argument in the [companion Lean draft](https://github.com/patrickdugan/TwinGoldFqt/blob/79d6c3e19ee07d72c26f27528a480c2d48212e9b/TwinGoldFqt/Pole.lean). Curvy proves the finite-window estimate directly. It needs no new dependencies or conjectural geometric inputs.

## Application to the radical towers

[`TowerSpectrum`](../Curvy/TowerSpectrum.lean) starts with the [finite matrix calculation](independent-radical-towers.md). At every depth $n$, the inverse compression for $r$ independent normalized coordinates has trace $(2^{-r})^m$ at each positive return $m$. For a candidate with bases $x_i$, set

$$
S=\{2^{-r}\}\cup\{x_i:x_i\ne0\}.
$$

If the candidate agrees at returns $1$ through $|S|$, `inverse_rigidity` forces net weight one at $2^{-r}$ and zero at every other nonzero base. For unit weights `inverse_multiplicity` gives exactly one occurrence of that base. For example, a single tower forces $1/2$ and two independent towers force $1/4$. Even the empty product is covered, with base one.

This classifies finite exponential representations of these particular trace values. It gives no dimension for the zero eigenspace, no information about Jordan block sizes and no identification of the arithmetic packet with a normalized product of towers.

## Application to the zeta spectrum

[`WindowTrace`](../Curvy/WindowTrace.lean) sums the existing graded flow traces over the whole height window before taking the absolute value. Write $m_\rho$ for the analytic multiplicity of a zero in the open critical strip. For integers $N\ge0$ and $k\ge1$ the sum is

$$
W_N(k)=\sum_{|\operatorname{Im}\rho|\le N}
 m_\rho\left(e^{\rho-1/2}\right)^k.
$$

The Lean theorem `Curvy.Geometry.rh_iff_bounded_window_traces` proves

$$
\mathrm{RH}\quad\Longleftrightarrow\quad
\forall N\in\mathbb N\;\exists C_N\ge0\;\forall k\ge1,\quad |W_N(k)|\le C_N .
$$

Under RH one can use the total multiplicity in each window. Conversely, different zeros may yield the same exponential under integer sampling. Their positive multiplicities add, so every sampled base survives grouping. Boundedness forces each base to have modulus at most one. Every zero lies in some window, giving $\operatorname{Re}\rho\le 1/2$. The existing reflection $\rho\mapsto 1-\rho$ gives the other inequality.

This [RH criterion](rh-bridge.md) permits a different constant at every height. It requires a bound for arbitrarily large times at each fixed height. The tower calculation does not supply that bound. A further argument would have to control these same aggregate sums independently.

[Return growth and Möbius cancellation](return-growth.md) computes the exact root limsup, proves that arbitrarily late blocks suffice and gives a finite arithmetic formulation of the missing bound.

## Check the results

Run `python3 scripts/verify.py` at the repository root. The suite includes the [axiom report](../scripts/audit_return_rigidity.lean). For separate kernel replay of the four modules after the build, run

```sh
lake env leanchecker -v Curvy.SpectralSupport
lake env leanchecker -v Curvy.ReturnRigidity
lake env leanchecker -v Curvy.TowerSpectrum
lake env leanchecker -v Curvy.WindowTrace
```
