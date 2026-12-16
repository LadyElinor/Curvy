# A trace from the integer lattice

[GeometryTrace](../Curvy/GeometryTrace.lean) compares two distributions for **every real smooth compactly supported time test** $g$. The global construction starts from a lattice heat sum. The local construction starts from residue rings, a Gaussian and two boundary characters. Neither definition takes a zero list as input.

The proof identifies the global defining relation with twice Riemann's $\xi$ and uses the [contour comparison](contour-comparison.md). This is an algebraic realization of the known formula. The [exterior complex](exterior-complex.md) derives that relation from the finite determinant products and a Gaussian under entire continuation.

## What is being traced?

[ThetaSpace](../Curvy/ThetaSpace.lean) starts with $K(x)=2\sum_{n\ge1}e^{-\pi n^2x}$. Let $F(x)=K(x)$ above 1 and $F(x)=x^{-1/2}K(1/x)$ on $(0,1)$, with zero elsewhere. With $\mathcal M$ the Mellin transform, set

$$
S(s)=1+\tfrac12 s(s-1)\mathcal M F(s/2),\qquad
V=\mathcal O(\mathbb C)/(S).
$$

The domain is the full algebra of entire functions modulo the principal ideal. Multiplication by the coordinate defines $X$. Evolution multiplies by $e^{(s-1/2)t}$ modulo $S$. For a test, integrate this entire multiplier against $g(t)\,dt$ before projecting. The algebraic spectrum consists of parameters $a$ where $X-a$ fails to be invertible. Division of entire functions by a linear factor proves this occurs exactly at $S(a)=0$. In particular the regularization leaves $S(0)=S(1)=1$.

[ThetaLayers](../Curvy/ThetaLayers.lean) uses the filtration $I_k=(X-a)^kV$. The quotient $I_k/I_{k+1}$ has a single cyclic generator. Multiplying by $f$ acts on it by $f(a)$, by division of $f-f(a)$ by $X-a$. The theorem `active_iff` proves that this generator survives precisely for $k<\operatorname{ord}_a S$. The proof factors $S$ globally at $a$ and cancels powers away from $a$ before taking the limit. A surviving layer determines its scalar uniquely. The diagonal matrix records those scalars.

[ThetaTrace](../Curvy/ThetaTrace.lean) sums the resulting finite matrix traces over the noninvertibility locus. Its block at $a$ is

$$
\operatorname{ord}_a S\int_{\mathbb R} e^{(a-1/2)t}g(t)\,dt .
$$

The equality $S=2\xi$ identifies that locus exactly with the open-strip zeros and preserves their orders. Absolute convergence follows from the earlier two-sided count and test decay. No simplicity or critical-line assumption enters. This prescription takes traces on the associated graded pieces. It gives no trace-class claim for an operator on a completed space.

## Local choices and their consequences

[ResidueTransfer](../Curvy/ResidueTransfer.lean) acts on real functions on $C_d=\mathbb Z/p^d\mathbb Z$. Choose the square root of the cell-count ratio as a half-density normalization,

$$
T_d f(x)=\sqrt{|C_d|/|C_{d+1}|}\ f(px).
$$

Only zero is fixed by multiplication by $p^m$ for $m\ge1$. The matrix trace of $T_d^m$ is therefore $p^{-m/2}$ at every depth. Choose the transpose for the opposite orientation, odd degree for the sign and primitive length $\log p$ for the orbit measure. Together these give

$$
-\log p\ p^{-m/2}\bigl(g(m\log p)+g(-m\log p)\bigr).
$$

The transpose is a dual action. Multiplication by $p$ on a nontrivial finite residue ring is not invertible. For inflation $J$ of functions from depth $d$ to $e\ge d$, Lean proves

$$
T_eJ=JT_d,\qquad J^\top T_e^\top=T_d^\top J^\top.
$$

**A failed refinement test.** The tempting equation $T_e^\top J=JT_d^\top$ already fails at $d=0,e=1$ for every prime. Inflate the constant one. At residue 1 the fine transpose gives zero because no residue maps to 1 under multiplication by $p$. The lifted coarse answer is $1/\sqrt p$. Equal traces alone miss this difference. The correct reverse map sums over fibers.

[GaussianPhase](../Curvy/GaussianPhase.lean) takes $G(s)=\mathcal M(e^{-\pi x})(s/2)$ and $Q(s)=G(s)/G(1-s)$. The Mellin identity gives $G=\Gamma_{\mathbb R}$ on the right half-plane. On $s=1/2+iu$ the ratio has modulus one and

$$
Q'(s)/Q(s)=\Re\psi(1/4+iu/2)-\log\pi.
$$

Integrate this density against $h(u)\,du/(2\pi)$, where $h(u)=\int e^{iut}g(t)\,dt$. The boundary term integrates $e^{-t/2}+e^{t/2}$ against $g$. The Gaussian ratio and boundary characters are explicit model choices.

## Comparison and limits

[TraceSymmetry](../Curvy/TraceSymmetry.lean) pairs $a$ with $1-a$ at equal depth. It proves that replacing $g$ by $(g(t)+g(-t))/2$ preserves the summed trace, the real-place integral, the boundary term and each prime term. Odd tests consequently give zero. This extends the even comparison while leaving antisymmetric changes to a hypothetical model detectable only through separate operator checks.

| Lean theorem in `Curvy.Geometry` | What is verified |
| --- | --- |
| `trace_formula` | The global block sum converges to the local distribution for every real smooth compact test. |
| `local_parts` | The prime sum converges and the Gaussian density times the test transform is integrable. |
| `joint_limit` | For any two cofinal finite exhaustions tending to the full sets, spectral minus prime sums tend to the phase and boundary terms. Every repetition may change depth at every step. |
| `trace_windows` | After subtracting those terms, even tests normalized at the four roadmap windows give $0,-\sqrt2\log2,-\log2,0$. |
| `reverse_obstruction` | Forward inflation cannot also serve as the reverse intertwiner. |

There are no inter-prime coefficient maps in this direct sum of local contributions. The [exterior complex](exterior-complex.md) combines their determinants and pairs the two orientations by reflection. The geometric origin of the input factors remains open. Positivity and a self-adjoint realization remain open.

Run `lake build` and `lake env lean scripts/audit_geometry.lean`. The [README](../README.md) gives the separate kernel replay commands.
