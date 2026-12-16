# The RH interface and spectral energy

[Curvy's exterior complex](exterior-complex.md) has a degree-one quotient $V=E/(S)$, where $E$ is the algebra of entire functions and $S=2\xi$. Let $X$ denote the class of the coordinate function. The existing comparison identifies the algebraic spectrum with the open-strip zeta zeros, retaining their full complex arguments. The filtration length $m_z$ at each point equals its analytic multiplicity.

## What the new checks establish

[RiemannBridge](../Curvy/RiemannBridge.lean) proves, for each choice of residue depths, that Mathlib's classical Riemann hypothesis is equivalent to both of the following conditions.

- Every algebraic spectral point has real part $1/2$.
- Every spectral character of the flow $U_t=e^{(X-1/2)t}$ has modulus one for all real $t$.

For the converse, one must account for zeros outside the strip because Mathlib quantifies over all nontrivial zeros. Use nonvanishing on $\Re s\ge1$ and reflect the completed zeta function to rule out $\Re s\le0$ after excluding the trivial zeros and checking $s=0$ separately.

These equivalences take no external proof as an axiom. Applying them in the forward direction requires a proof of the proposition `RiemannHypothesis`.

## Whole height windows at integer times

[WindowTrace](../Curvy/WindowTrace.lean) gives a second test using the sum of graded traces at every positive integer time. For each integer height cutoff, one constant must bound the magnitude of that sum over all those times. The [finite-window argument](return-rigidity.md#application-to-the-zeta-spectrum) proves equivalence with RH without needing individual zero measurements or a uniform bound across cutoffs. The proof uses positivity of the multiplicities when sampled exponentials coincide.

[Return growth and Möbius cancellation](return-growth.md) replaces uniform boundedness by subexponential growth on arbitrarily late blocks. A separate finite arithmetic criterion uses one real sum per order and quantifies how its growth bounds each window. The unconditional estimate still allows a base above one.

## A single vector at time one

On each whole height window, [WindowEnergy](../Curvy/WindowEnergy.lean) identifies the energy of the evolved unit with $E_N=\sum d_\rho |e^{\rho-1/2}|^2$. Its initial value is the total multiplicity $M_N$. Reflection expresses $2(E_N-M_N)$ as a sum of squares. The excess is nonnegative and nondecreasing. An arbitrarily small absolute excess along arbitrarily large cutoffs is equivalent to RH.

[LayerEnergy](../Curvy/LayerEnergy.lean) proves that the one-step upper bound $E_N\le M_N$ is equivalent, window by window, to isometry of the graded flow for all vectors and real times. [TracePositivity](../Curvy/TracePositivity.lean) gives an equivalent criterion using only the aggregate traces. [The proof guide](arithmetic-relations.md#4-one-step-on-whole-spectral-windows) explains the two-time test and why the upper bound remains open.

## Positive weights versus invariance

[SpectralEnergy](../Curvy/SpectralEnergy.lean) constructs the algebra character $\chi_z([f])=f(z)$ and the finite-window energy

$$
E_F(x)=\sum_{z\in F} m_z |\chi_z(x)|^2.
$$

Every energy is nonnegative unconditionally. Its kernel consists of classes whose evaluations vanish throughout $F$. Each term under evolution is multiplied by $\exp(2(\Re z-1/2)t)$. The isometry identity $E_F(U_tx)=E_F(x)$ for every finite window, class and time is equivalent to RH. Taking the singleton window at $z$ and the class of $1$ proves necessity. The use of finite windows avoids any assumption that an arbitrary entire representative gives a summable series.

[EnergyRadical](../Curvy/EnergyRadical.lean) proves that the family of energies separates all classes if and only if all nontrivial zeros are simple. At a repeated zero $z$, the class of $S(s)/(s-z)$ is nonzero but its square is zero. Every character kills it. Conversely, if all zeros are simple and all evaluations vanish, divide $f$ by $S$ and extend the quotient at each zero by $f'(z)/S'(z)$. The resulting entire quotient witnesses that the class of $f$ is zero.

Weights count the layers of a repeated root in a trace. They cannot distinguish individual vectors in those layers by scalar evaluation alone.

## What the arithmetic comparison supplies

OpenAI's [comparison argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CriticalLine.lean) relates four propositions. A violation of the Dedekind critical-line claim supplies a field and frequent prime excesses. A large auxiliary prime fixes the comparison. The [upper bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Statement.lean) selects two price functionals with an eventual cap for admissible examples on those excess scales. The [lower bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean) works for every such pair, with a fixed size parameter and arbitrarily large gain. Choosing a target above the cap gives the contradiction.

The quantified gain is a real number computed from a finite configuration. The interface supplies no pairing on $V$, no map to its nilpotent classes and no simplicity conclusion. The link to Curvy uses the resulting classical RH proposition. The energy in this document is constructed directly from the exterior quotient.

## A deformation test

The [symmetric multiplier](../Curvy/ExteriorControl.lean) $q(s)=1-s(s-1)/2$ preserves the finite determinants and phase on the strip while adding the point $s=2$. At this point the flow has modulus $e^{3t/2}$, strictly larger than one for positive times. The theorem `twisted_growth` rules out an oscillatory realization of this whole deformed spectrum without RH. The external strip theorem alone cannot see a new point outside the strip. Neither test uniquely determines the Gaussian. The [real profile theorem](spectral-counting.md#why-the-real-scale-is-fixed) selects it under a different assumption. Two copies of the normalized differentiable profile must have a rotation-invariant product, and both exterior equations must admit a common nonzero output.

## Can another positive form recover the missing classes?

[PositiveForms](../Curvy/PositiveForms.lean) treats a whole family of positive semidefinite Hermitian forms, linear in the first variable. Each must satisfy the algebraic adjoint identity $X^*=1-X$, written in shifted coordinates as

$$
B((X-s)x,y)=-B(x,(X-(1-\overline s))y).
$$

The theorem `Curvy.Descent.forms_iff` says that such forms can distinguish every nonzero class from zero by some diagonal value **if and only if RH holds and every nontrivial zero is simple**.

At a zero $z$, the nonzero eigenvector $x=[S/(s-z)]$ satisfies $(X-z)x=0$. If a form detects it, the adjoint identity forces $z=1-\overline z$. For a repeated root, there is also a class $y=[S/(s-z)^2]$ with $(X-z)y=x$. Now

$$
B(x,x)=B((X-z)y,x)=-B(y,(X-z)x)=0.
$$

This contradicts separation. For the converse, under RH the individual forms $B_z(x,y)=\chi_z(x)\overline{\chi_z(y)}$ satisfy the identity. Under simplicity, entire division proves that these forms separate the classes.

This is a statement about a separating **family** of forms on the full algebraic quotient. It does not construct a complete Hilbert norm or prove simplicity. An approach that only needs the diagonal layers or the quotient by the common kernel has a different burden.

## Verification across versions

Curvy uses Lean 4.36.0. The external source is [openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean), using Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Each environment checks the expanded statement of RH by definitional equality. Curvy takes RH as an explicit argument. No foreign compiled module is loaded into Curvy.

Run these in Curvy with its pinned toolchain.

```sh
lake build
lake env lean scripts/audit_rh.lean
lake env lean scripts/audit_exterior.lean
```

For the external checks use a checkout of that exact openai/math revision. Set `CURVY` to the absolute Curvy checkout path and run the following commands from the external repository's `lean` directory with its pinned toolchain.

```sh
python3 "$CURVY/scripts/check_rh_release.py" .
lake exe cache get
lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
lake env python3 "$CURVY/scripts/check_rh_release.py" . --reduction
lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main
lake env python3 "$CURVY/scripts/check_rh_release.py" . --full
```

The first invocation checks a source fingerprint for 1,080 OpenAI files reachable from the classical RH entry module by a textual import scan. It checks the two version pins and Comparator's permitted axioms. This is a source integrity check. The reduction mode verifies the implication with four explicit hypotheses. Full mode checks the classical theorem against the built imports. Both Lean modes check the exact proposition, inspect the reported axioms, and replay the selected entry modules. The script needs `lean` and `leanchecker` on PATH and the matching build on LEAN_PATH. A source fingerprint cannot certify the provenance of arbitrary compiled files. Use a fresh build.

The external [Comparator configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json) additionally covers Dirichlet and number-field statements. Running that separate challenge requires the [Comparator tools](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/README.md).
