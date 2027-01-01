# What fixes the scalar at time zero?

**31 December 2026 · [Family 389 source](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands) · [papers and guide](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026)**

The source uses a global Artin comparison even though the final calibration test sees no prime return. What enters regularization at this step is **one scalar**, the value of the wave on a normalized bump. Agreement on the other tests is a separate substantial input. A test away from zero cannot check this scalar.

## Following the written proof

Paths below are relative to the linked Langlands directory. The [receipt](calibration.json) pins the inspected files by Git blob. This is a reading of definitions, instance arguments and proof scripts. It leaves the elaborated upstream paths unverified.

| Source | Input and use |
| --- | --- |
| `FundamentalCurve/HaveRegClosure.lean` 13–29 | `HaveReg.proved` uses `Reg.finish` with `T.calibrated`. The latter supplies `artinComparison` and `artinLevelAPI`, specializes `T.time_calibration` to the bump and drops the separate proof about negative shifts. |
| `FundamentalCurve/Tower/Calibration.lean` 24–end | The bottom Galois field is identified with the rationals. Uniqueness of embeddings gives Frobenius matching there. For the trivial type, `ArtinComparison.spec` supplies conductor and shift data. Projection to the Artin level, the character formula and `ArtinComparison.smooth` identify the time distribution on **all** smooth compact tests. |
| `ArithmeticIntersections/ArtinClosure.lean` and `ArtinCompare.lean` 54–end | `of_theories` combines finite Artin, Artin and explicit uniqueness. The smooth field obtains a full law, uses `spec_analytic` and takes the first component of `compare_artin`. The comparison uses a spectral expansion, prime coefficients, bounds, admissible shifts, analytic data and summable first-prime discrepancy. Matching outside exceptional sets enters this last estimate. |
| `FiniteArtinClosure.lean`, `FiniteHecke.lean`, `ArtinImpl.lean` 70–end | The finite package bundles the explicit coefficient, shift and conductor laws with a finite Hecke law using reciprocity. The analytic route uses `artinWorks`, Brauer induction, pullback, the one-dimensional case and Global Tate laws. Packaging a field with others does not establish that each is mathematically necessary. |
| `EulerData/LFuncDefs.lean` 50–57, `EulerAnalytic.lean` 169–172, `ExplicitData/AnalyticDefs.lean` 31–end | The selected fields are meromorphic continuation and a functional equation. They yield a reflected meromorphic logarithmic law with at most simple poles and right-hand agreement. This predicate imposes no location on those poles. |
| `Explicit/Uniqueness.lean` 207–end and `Explicit/Recurrence.lean` 174–end | Recurrence applied to a discrepancy gives equality on smooth tests and recovers prime masses. The spectral side is already an input to the comparison. The guide at lines 464–470 separately credits earlier Dedekind RH and Artin holomorphy in the finite Galois count. This audit does not establish independence of that input. |

In `FundamentalCurve/Reg/Absolute.lean` the even bump $b$ equals one at zero and vanishes for $|t|\ge 1/2$. Both oriented times have magnitude at least $\log 2>1/2$. In `Reg/Finish.lean` 31–45 the prime terms therefore vanish. The conductor logarithm is zero and the shift sum is evaluation at zero. Hermitian reflection gives $D.\mathrm{trace}(b)=2\,\mathrm{archDist}(0,b)$. Vanishing of the prime samples by itself gives no value for the spectral side.

In `Deduction.lean` 254–316 and 446–487, set $g(z)=b(t(z))$ and clear a test by $f-f(1)g$. The integrated local expression consists of $2\,\mathrm{archDist}(0,b) f(1)$ plus the integral of the cleared test against the wave measure. The proof of `levy` uses inversion and no diffusion on symmetrized tests. `absolute_of` uses agreement on integrable tests vanishing at the identity, together with linearity and calibration. The required contact, mass and integrability arguments remain essential.

## Independently checked algebra

[Calibration.lean](Calibration.lean) works over a commutative ring with a marked point $e$, a bump $b(e)=1$ and an admissible family closed under clearing. Assume $L,M$ respect subtraction of scalar multiples of $b$ and agree on admissible tests with $f(e)=0$. Then

$$
L(f)-M(f)= f(e)\,[L(b)-M(b)].
$$

- `defect` and `calibrated_iff` prove this identity and the equivalence between agreement on the bump and on the entire family.
- `shift` constructs $L(f)+c f(e)$ with exactly the same restriction to the kernel of evaluation. It makes no claim that the perturbation satisfies the spectral laws.
- `refinement` proves that the defect scalar is preserved by a map taking tests to tests, preserving the marked value and intertwining both functionals, given kernel agreement and the subtraction laws at the target. It allows different bumps. Existence of such a map for Curvy remains open.

### Can a spectral condition remove the ambiguity?

**Conditional deduction.** Suppose two candidates as above on smooth compactly supported time tests have, on translates $b(t-n)$ for integers $n\ge0$, a difference equal to an absolutely summable superposition of unit phases $\sum_j a_j z_j^n$ plus finitely many terms $d_k r_k^n$ with $r_k\ne0$. Then their scalar defect vanishes.

Indeed the samples vanish for every $n\ge1$ by the support of $b$. The unit-phase class is closed under $u_n\mapsto u_{n+1}-r u_n$, since each coefficient is multiplied by $z_j-r$. It has the return property used in `noImpulse`. For any finite initial set of phases, there are positive integers bringing all their powers arbitrarily close to one. Partition the finite product of circles into cells of small diameter and take the difference of two indices visiting the same cell. The omitted tail changes by at most twice its absolute sum. Thus the zeroth value is approximated by positive-index values. If those all vanish, the zeroth value is zero.

[The Lean theorem](Calibration.lean) `noImpulse` assumes closure under these filters and this return property. It eliminates the finite exponentials one at a time. Each filter kills one term and multiplies an isolated initial discrepancy by $-r$, which is invertible. The approximation argument and application to distributions are written mathematics. The controls exhibit the failure for ratio zero. A continuous probability measure uniform on the unit circle also gives samples $1,0,0,\ldots$ by integrating the powers. The discrete expansion assumption matters.

This gives a test of independence. A second construction with the stated spectral expansion and kernel agreement would fix the scalar without importing its value. Establishing such an expansion for the competing functional is precisely a global requirement. Curvy's zero sum alone does not supply a discrete **real-frequency** expansion of this form. Paper II lines 410–419 address a stronger comparison problem. No zero location, multiplicity identification or positivity follows here.

## Signs and finite windows

`FundamentalCurve/Wave/Spectral.lean` uses poles **minus** the frequency integral. `ExplicitData/ExplicitDefs.lean` adds positive-time and conjugate-reflected halves. Its prime samples have positive sign and the conductor contributes $-(\log Q)h(0)$. Paper IV lines 2533–2543 and Curvy's zero-side convention reverse the prime sign. For a rational trivial coefficient at 4 the latter contribution is

$$
-\frac{\log 2}{2}\big(h(\log 4)+h(-\log 4)\big).
$$

For even $h$ this is $-\log 2\,h(\log 4)$. There is no sample at 6. An even test alone cannot distinguish a doubled positive sample from the oriented pair. For the discriminant-229 model the corresponding conductor signs would be $-\log(229)$ and $+\log(229)$ times the value at zero. The rational trivial calibration does not instantiate this comparison.

Apply [Curvy's finite theorem](../../Curvy/GuinandWeilWindows.lean) to the real bump profile. The **first** window permits a nonzero value at zero and gives $|W_R(b)|\le E_R(b)$ for every $R\ge1$, after the pole and real-place corrections. Thus a proposed offset $c$ in that corrected residual satisfies $|W_R(b)+c|\ge |c|-E_R(b)$. If both versions satisfy the same bound then $|c|\le2E_R(b)$. Tests confined around 4 or 6 vanish at zero by continuity and cannot make this check. No error bound is transferred to an upstream cutoff.

## Reproduction and outstanding check

From this directory, with absolute checkout and toolchain paths, run

```sh
set -eu
export PATH="$LEAN434/bin:$PATH"
python3 -B calibration.py "$MATH" > /tmp/calibration.json
python3 -B -O calibration.py "$MATH" > /tmp/calibration-repeat.json
cmp calibration.json /tmp/calibration.json
cmp calibration.json /tmp/calibration-repeat.json
export LEAN_PATH="$(mktemp -d)"
for m in Calibration Paths; do
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
  leanchecker --fresh -v "$m"
done
```

The [driver](calibration.py) checks revision, manifest, compiler and source blobs. It compiles both standalone modules, checks the five theorem reports and scanner entry point, and runs ordinary kernel replay. [Paths](Paths.lean) traverses the private kernel environment breadth first, following values including opaque bodies, types and inductive constructors. It rejects unknown names, non-theorem roots and reached axioms outside the three-name allowlist. A fixture distinguishes a private proof path, a type-only dependency and an unused declaration. The shortest path labels record how a reference was found. A body can contain types or unused arguments. A path establishes syntactic occurrence only.

The checkout has no upstream compiled modules. The following is a **pending** query for an isolated build of the pinned project with its own Lake environment. Run from its Lean directory with AUDIT pointing to this directory.

```sh
L=OAI.NumberTheory.Langlands
F=$L.FundamentalCurve
lake env lean --run "$AUDIT/Paths.lean" "$F.HaveRegClosure" "$F.HaveReg.proved" \
  "$F.Tower.calibrated" "$F.Tower.time_calibration" \
  "$L.ArithmeticIntersections.artinComparison" "$L.artinTheory" "$L.finiteArtinTheory"
```

Check upstream statement equality, axiom reports and replay separately. No upstream proof was loaded or replayed in this checkpoint. Curvy's library, pinned dependencies and manuscript are unchanged.
