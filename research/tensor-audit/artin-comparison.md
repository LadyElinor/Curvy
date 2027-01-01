# Compiled Artin comparison and the discriminant-229 local interface

**1 January 2027** · Upstream [a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) · Curvy base [PR #25](https://github.com/LadyElinor/Curvy/pull/25), head `e5c86ae5cae4b391231f36b2cf161c91468f12a2`.

## Scope

This checkpoint extends the isolated verified [spectral slice](spectral-slice.md) to the actual upstream Artin comparison and tame contacts. The upstream checkout is read-only. The two new local modules are compiled under the upstream Lean and Mathlib pins, separately from Curvy's library. They specialize the upstream definitions directly. Their field and character hypotheses spell out the remaining arithmetic interface rather than importing the Curvy field under a different toolchain.

The checkpoint does not establish the existence of an upstream spectral system, or the universal class-field reciprocity assertion in Curvy. We do not identify two harmonic spaces, transport an infinite-height trace, or infer RH/GRH.

## Where arithmetic becomes global in the comparison

Read `ArithmeticIntersections/ArtinCompare.lean`, `Explicit/Uniqueness/UniquenessAPI.lean`, `ExplicitArtinDefs.lean`, and the analytic Artin API at the pinned source. In the actual `compare_artin` statement:

- The spectral input is `IsSpectrum S h` and a full law `HasFullLaw S h w`. Mode normalization and discrete spectral structure come through `IsSpectrum.modeWave_isSpectral`; prime coefficients come through `IsSpectrum.modeWave_hasPrimeCoeffs`.
- `MatchesFrob K S h` supplies the correct Frobenius distribution away from the sparse set and an additional set summable against the **first-return** weight. Finitely many ramified primes are also excluded from the initial matching. These are arithmetic hypotheses. `fullCoeff_eq_of_frob` proves coefficient agreement at the remaining unramified primes, every repetition.
- `IsArtinExplicit ρ.char D` supplies the local coefficients at *all* primes, signed gamma-shift data, and the contact sum. `D.IsAnalytic` supplies the analytic law. The proof uses the bounded character and full coefficients, the shift condition, and summability of the initial first-prime discrepancy. It calls `Explicit.Uniqueness.compare`.
- The conclusion simultaneously identifies the smooth compactly supported test functional and the entire coefficient function, including omitted and ramified primes. The uniqueness theorem gives an actual implication from sparse matching and both global inputs to all-prime equality. Its conclusion does not construct either global input.

The private compiled reference walk has 75,599 reachable declarations at `compare_artin`, and 85,823 at `ArtinComparison.of_theories`. Their body references reach the preceding inputs. The latter calls `spec_analytic`, using `FiniteArtinTheory.explicit` and `ArtinTheory` (including continuation and the functional equation). At this root both are explicit typeclass premises, as is `Explicit.Uniqueness`. The standalone uniqueness instance was independently compiled in #25. We instantiate that instance in our downstream corollary; the finite Artin and analytic existence inputs have not been independently discharged here. The reference walks inspect body, type and constructor edges; they do not prove that any cited occurrence is semantically indispensable.

## The rank-two ramified interface

Write `Gal(K/ℚ)` for the finite Galois group in the upstream source, $I$ for inertia at a chosen place $v$, and $F$ for an arithmetic Frobenius lift. The upstream local coefficient is

$$a_v(j)=|I|^{-1}sum_{\sigma\in I}\chi(\sigma F^j).$$

The two-dimensional standard character of $S_3$ has value 2 at the identity and 0 at a transposition. At the cubic discriminant-229 ramification type, the local requirements are $e=2$, $f=1$, an inertia element $\tau\ne 1$, and these two character values. Equal cardinalities of inertia and decomposition when $f=1$ put $F$ in $I$. Right multiplication by $F^j$ is then a bijection on $I$, and the average is $(2+0)/2=1$ for **every** repeat. The local determinant on the fixed line is consequently consistent with Curvy's $1-T$, whose logarithmic return coefficients are all 1. This uses a residue degree hypothesis; unaveraged Frobenius character (0 or 2) gives the wrong answer.

The actual upstream contact rule for nontrivial tame inertia is $\operatorname{contact}_v(\tau)=\log(p)/e$; off inertia the contact is zero, and the identity contributes zero to the charge. Consequently its character charge is $\log(p)(2-0)/2=\log(p)$. If the selected places away from $q$ are unramified, the upstream `IsArtinExplicit.logQ` summability law gives $\log Q=\log q$. The theorem specializes it to $q=229$, using the odd characteristic check. At a real embedding with conjugation element 1 the signed archimedean sum is $2f(0)$, giving two real gamma shifts of zero and no shift by one; `IsArtinExplicit.neg` itself supplies the empty negative multiset. This agrees with the arithmetic correction $229^{s/2}\Gamma_{\mathbb R}(s)^2$ in [the cubic completion](../../docs/cubic-hecke-completion.md).

The compiled walk at `recovered_ramified_standard` (78,217 declarations) reaches `compare_artin`, the checked `Explicit.uniqueness` instance and the local inertia average specialization. The walk at `standard_logQ_229` (51,013 declarations) reaches both `FinPlace.contact_tame` and `artinCharge_unramified` through the new charge lemmas.

The condition that a real embedding has conjugation element 1 and the local place/character requirements stay explicit in Lean. Curvy's existing [Inertia](../../Curvy/Cubic/Inertia.lean) and [FixedLine](../../Curvy/Cubic/FixedLine.lean) give its concrete ramified fixed-line result. The present cross-project interface does not identify the two formal field objects or construct the all-prime Artin map.

## Local theorem concordance

| New declaration in namespace CurvyAudit | Checked conclusion |
| --- | --- |
| `frob_mem_inertia_of_residue_one` | Residue degree one forces the lift into inertia. |
| `artinCoeff_inertia_average` | Translation of the inertia sum preserves its value. |
| `inertia_cases_of_two` | The two inertia elements are exhausted by 1 and the specified nonidentity element. |
| `artinCoeff_two_standard` | Local averaged coefficient equals 1 at every repetition. |
| `artinCharge_two_standard` | Local charge is log(p) for odd p and the specified character values. |
| `logQ_single_ramified` | The total conductor charge reduces to the one ramified prime. |
| `recovered_ramified_standard` | The checked upstream uniqueness instance and comparison inputs give full mode coefficient 1, even at an omitted ramified prime. |
| `standard_real_shifts` | Two zero gamma shifts at real conjugation. |
| `standard_logQ_229` | Log conductor is exactly log(229), subject to the displayed arithmetic and explicit-data inputs. |

## Orientation and finite windows

The upstream `ExplicitData.half` includes positive-time prime samples, $-\tfrac12\log Q\,g(0)$ and its archimedean distribution; `trace` adds the conjugate of the reflected half. Its trace convention is poles minus spectral contributions. For the real standard character and real even test $g$, the **ramified prime term** is

$$+2\sum_{j\ge1} \log(229)\,229^{-j/2}g(j\log(229)),$$

and the conductor term is $-\log(229)g(0)$. The signs reverse in a zero-minus-poles convention. These are local terms in the full explicit formula. A different convention, or a missing reflected term, would give an incorrect coefficient. The exponent alone does not calibrate a global spectral trace.

Curvy's existing [finite windows](../../Curvy/GuinandWeilWindows.lean) bound the rational zeta residual with its own normalization and pole/gamma corrections, and [the scalar audit](calibration.md) already gives the origin-offset test on the first window. An upstream cubic mode cutoff is a different object. No transfer of that error estimate follows from matching $a_v(j)$ and $\log Q$, or even from equality of the smooth infinite test functionals. A comparison of truncations would require time and multiplicity compatibility, and justified tail bounds. The Guinand–Weil manuscript and its checked-claim boundary remain unchanged.

## Reproduction

The `artin_slice.py` driver reuses the exact-source planning and isolated-build checks from `slice.py`. It extends the root list to `ArithmeticIntersections.ArtinCompare`, `FinPlace.ContactTame`, and `FinPlace.Absolute`; no prior driver or checker is weakened.

The pinned upstream Lean is 4.34.1, compiler commit `5045d0056413266e57c625dcd7c365b10e377c52`; Mathlib is `d13f23b723b8a846827a245b89c10fc7d3f11612` and its eight pinned dependencies are recorded in the structured receipt. The plan matches exact Git source blobs from the pinned checkout. Use a fresh separate build directory for setup, or an existing validated slice whose files match from the same revision.

```sh
cd Curvy
# Put the exact upstream 4.34.1 compiler, lake and leanchecker on PATH.
MATH=/absolute/path/to/pinned/math
BUILD=/absolute/path/to/new-isolated-slice
python3 -B research/tensor-audit/artin_slice.py plan "$MATH" > /tmp/artin-plan.json
python3 -B -O research/tensor-audit/artin_slice.py plan "$MATH" > /tmp/artin-plan-opt.json
cmp /tmp/artin-plan.json /tmp/artin-plan-opt.json
python3 -B research/tensor-audit/artin_slice.py setup "$MATH" "$BUILD"
python3 -B research/tensor-audit/artin_slice.py audit "$MATH" "$BUILD" > /tmp/artin-receipt.json
cmp /tmp/artin-receipt.json research/tensor-audit/artin-receipt.json
python3 -B research/tensor-audit/artin_local.py
python3 -B -O research/tensor-audit/artin_local.py
```

The plan and its optimized repetition agree byte-for-byte. The closure consists of 293 distinct OAI source modules and 218 external import names. The three additional root counts are 255 for ArtinCompare, 43 for ContactTame and 17 for Absolute; overlap accounts for the total. The combined targets build completed in 4,159 jobs. The cache supplied pinned dependency artifacts, and the new OAI modules were built from their checked source. This is ordinary targeted kernel replay in the imported environment; a fresh full Mathlib or upstream solution replay is outside this receipt.

**Verified receipt.** [artin-receipt.json](artin-receipt.json) has SHA-256 `726d0207c73986576ac3b0752dc10f77eaae06f61e1be149d109be7626daa4ef`. All nine local theorems compile with `-DautoImplicit=false -DwarningAsError=true`. Seventeen axiom reports and four private declaration graph walks pass, each reaching only `propext`, `Classical.choice` and `Quot.sound`. Six `leanchecker -v` target module replays pass: ArtinCompare, ContactTame, Absolute, ArtinBasic, ArtinLocalBridge and ArtinCompareBridge. No added axiom or sorryAx is accepted by these checks. The receipt records the exact source blobs, package revisions, replay targets and paths. The upstream origin HEAD still matches the pinned SHA. There are no tracked upstream edits.

The independent exact finite-permutation control enumerates all three order-two inertia groups in $S_3$. It checks 144 positive repetitions and 12 outside-inertia cases, rejects unaveraged and whole-group normalized coefficients, misses no wild-characteristic refusal, and distinguishes the contact exponent and archimedean shift mutants. Normal and optimized results match. This tests the finite character calculation, rather than the spectral existence or Frobenius identification hypotheses.

The existing 34 Curvy independent controls passed under their normal invocations, and all 34 rejected optimized execution. Reproduce these checks in Curvy's checkout:

```sh
python3 -B - <<'PYTHON'
import subprocess, sys
from scripts.verify import CONTROLS
for name in CONTROLS:
    path = 'scripts/check_' + name + '.py'
    subprocess.run([sys.executable, path], check=True)
    r = subprocess.run([sys.executable, '-O', path],
                       capture_output=True, text=True)
    if r.returncode == 0 or 'PASS' in r.stdout or 'Run without -O' not in r.stderr:
        raise ValueError(name)
print('PASS', len(CONTROLS), 'with optimization refusal')
PYTHON
```

The Curvy library, gate scripts and dependency pins are byte-identical to the full verified #22 checkpoint. The paper sources are unchanged from #25. No fresh Curvy full integration gate is claimed for this research-only, separate-toolchain slice.

## Next dependency

Compile the closure of `FundamentalCurve.Tower.Calibration` and trace the actual construction of `HaveLevelWave.level`, the spectral witnesses and the analytic instance through the tower. Investigate lifting the place/character comparison under a concrete map preserving normalized weights, time and multiplicity. The proof above makes the ramified and conductor interface precise, but cannot discharge those independent premises. A fresh full upstream solution replay and comparison of the RH and Hecke RH elaborated roots also remain outstanding.
