# One complex for the two time directions

The [exterior complex](../Curvy/ExteriorComplex.lean) uses the finite residue transfers, their duals and the Mellin transform of a specified Gaussian. Its differential just takes the second component of an entire pair. The [continuation theorem](../Curvy/ExteriorContinuation.lean) recovers the theta relation from these input conditions.

**What the construction determines.** With these local factors, the two exterior problems have the same unique solution for each admissible input. Both poles, the entire relation, all algebraic spectral points and their multiplicities follow. Changing the real-place factor can change the spectrum even when the reflected phase stays fixed. The last section gives a verified example.

## 1. Local differentials

At each prime choose any depth $d=D(p)$. Write $T_d$ for the [half-density transfer](theta-trace.md) on functions on $\mathbb Z/p^d\mathbb Z$. The factor $\sqrt{|C_d|/|C_{d+1}|}=p^{-1/2}$ is part of the model. Use complex coefficients, centered parameter $s-1/2$ and the linear dual pairing. The two matrices are

$$
L_p^+(s)=I-p^{1/2-s}T_d,\qquad
L_p^-(s)=L_p^+(1-s)^{\mathsf T}.
$$

[ResiduePencil](../Curvy/ResiduePencil.lean) proves that reduction pulls functions back through the forward differential. Its transpose pushes dual coefficients through the reverse differential. At both ends the full determinants are depth independent,

$$
\det L_p^+(s)=1-p^{-s},\qquad \det L_p^-(s)=1-p^{-(1-s)}.
$$

In the determinant expansion, every moved point of a contributing permutation would have to lie in the image of multiplication by $p^k$ for every $k$. At $k=d$ that image is zero. A permutation cannot move just zero, so only the diagonal product survives.

[ExteriorReturns](../Curvy/ExteriorReturns.lean) expands the logarithmic derivatives of the **reciprocal** determinants. For the forward direction the term at repetition $m\ge1$ is $-(\log p)p^{-ms}$. Reflection negates the derivative and replaces $s$ by $1-s$. The opposite orientation of the left contour restores the common negative sign. At the center the resulting pair gives

$$
-\log p\,p^{-m/2}\left(g(m\log p)+g(-m\log p)\right).
$$

The single-prime expansions converge for $\Re s>0$ and $\Re s<1$, respectively. The infinite products over all primes are used only on the exterior half-planes.

The [Frobenius extension](frobenius-circles.md) replaces each scalar coefficient with a representation. The determinant proof factors the cell map through its image, so the local Euler polynomial survives every depth. Reflection exchanges the representation and its dual.

## 2. Define the complex before continuing the products

Let $E=\mathcal O(\mathbb C)$ be the algebra of entire functions. Use the Gaussian Mellin factor $G(s)=\mathcal M(e^{-\pi x})(s/2)$. Form

$$
R(s)=G(s)\prod_p\det L_p^+(s)^{-1}\quad(\Re s>1),\qquad
L(s)=G(1-s)\prod_p\det L_p^-(s)^{-1}\quad(\Re s<0).
$$

A degree-zero cochain is a pair $(a,b)\in E^2$ with $b=aR$ on the right and $b=aL$ on the left. The cochain complex is

$$
0\longrightarrow C^0_D \xrightarrow{\ d\ } E \longrightarrow 0,\qquad d(a,b)=b .
$$

The other degrees vanish. Lean represents this two-term complex by its only differential, kernel and cokernel. The submodule of pairs is independent of all depth choices. Precomposing each component with $s\mapsto1-s$ exchanges the two conditions and commutes with $d$. This happens before any comparison with zeta.

## 3. Solve the exterior problem

The Euler product and the Gaussian Mellin identity identify $R$ with the meromorphic completion on the right. Write $P(s)=s(s-1)$ and let $S$ be the [folded heat symbol](theta-trace.md), equal to $2\xi$. On the right, $P R=S$. The identity theorem for entire functions gives

$$
P b=S a\quad\text{on }\mathbb C.
$$

The completed functional equation gives the same condition starting on the left. Thus either exterior restriction alone suffices. These are analytically dependent checks.

Since $S(0)=S(1)=1$, every input satisfies $a(0)=a(1)=0$. Entire division at these two points gives $a=Pf$. Cancellation then gives $b=Sf$. Conversely every entire $f$ gives a section. In Lean, `section_iff` proves existence and uniqueness of $f$. In particular the input $P$ has the unique output $S$. No input moment restriction or theta multiplier was imposed on the pairs.

## 4. Cohomology and the trace

[ExteriorCohomology](../Curvy/ExteriorCohomology.lean) identifies $C^0_D$ with $E$ via $f\mapsto(Pf,Sf)$. In these coordinates the differential is multiplication by $S$. Hence

$$
H^0=0,\qquad H^1\simeq E/(S).
$$

The induced involution sends multiplication by $e^{(s-1/2)t}$ to multiplication by $e^{-(s-1/2)t}$. Projecting degree-zero cochains to the *first* component gives a separate boundary quotient $E/(P)\simeq\mathbb C^2$ by evaluation at $0,1$. [ExteriorBoundary](../Curvy/ExteriorBoundary.lean) derives the two time characters $e^{-t/2},e^{t/2}$ and their integrated trace. The boundary quotient is distinct from $H^0$.

[ExteriorTrace](../Curvy/ExteriorTrace.lean) defines spectral values by failure of invertibility of $X-z$ on $H^1$, where $X$ is the coordinate class. Its multiplicity is the least $k$ at which the ideals generated by $(X-z)^k$ and $(X-z)^{k+1}$ agree. This equals the analytic order of the zeta zero. The theorem `determinant_trace` recovers the [trace identity](theta-trace.md) for every real smooth compact test using these multiplicities, the determinant coefficients, the Gaussian phase and the boundary matrix. It uses the earlier contour proof. The computation of $H^1$ itself uses only the exterior argument.

## 5. What the prime data leave free

[ExteriorControl](../Curvy/ExteriorControl.lean) replaces $G(s)$ by $q(s)G(s)$ with

$$
q(s)=1-\frac{s(s-1)}2.
$$

The multiplier is symmetric under reflection, equals one at both endpoints and is nonzero throughout the open strip. It cancels in the reflected ratio on that strip. Even the logarithmic derivative of the phase is unchanged. Every finite determinant is identical. Yet the new pairs are exactly $(Pf,qSf)$, and $2$ is a new algebraic spectral point. The polynomial also vanishes at $-1$.

This example separates two claims. The specified Gaussian and determinant products force the theta quotient. The finite determinants, endpoint normalization, reflection and central phase alone do not force that choice. The example changes the archimedean factor outside the strip. It makes no claim to satisfy the original full trace formula.

## Choosing the scale and counting the spectrum

The [selection theorem](../Curvy/RealGluing.lean) assumes a differentiable real profile $f$ with $f(0)=1$ and a rotation-invariant product $f(x)f(y)$. Use the Mellin factor of $f(\sqrt{x})$ at $s/2$ and its reflection. A common entire pair with nonzero output exists exactly for $f(x)=e^{-\pi x^2}$. The right equation alone allows every positive width. This excludes the twist under the added local hypothesis. The determinant convention, centered weight and reason for imposing the rotation action still require geometric justification.

[`Descent.spectralCount_eq`](../Curvy/SpectralCounting.lean) sums the filtration lengths through every positive height and obtains the inclusive zeta count exactly. The [counting proof](spectral-counting.md) gives both leading terms and logarithmic error. A positive Hilbert realization and the RH-equivalent upper energy bound remain open. No claim about RH follows.

## Do the two determinants retain relative residue positions?

[Marked residue returns](return-classes.md) translate the inputs of the forward and reflected matrices independently. Both determinants and the resulting section equations are unchanged. At positive residual depth the trace of the product of the two operator parts distinguishes markings that the separate determinants cannot distinguish. This additional pairing tests a finite additive constraint. Passing to the exterior sections loses it.

## Reproduce

Run `lake build`, `lake env lean scripts/audit_exterior.lean` and `lake env lean scripts/audit_counting.lean`. The [README](../README.md) lists separate kernel replays. The exterior construction uses `Curvy.Descent` and the real profile tests use `Curvy.RealStationary`.
