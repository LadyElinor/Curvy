"""Exact-source follow-up to slice.py; separate upstream toolchain and roots."""
import slice as prior

L, A, E = prior.L, prior.A, prior.E
LOCAL, BRIDGE = "ArtinLocalBridge", "ArtinCompareBridge"
C = "CurvyAudit."
COMPARE = A + "ArtinCompare"
TAME = L + "FinPlace.ContactTame"
ABS = L + "FinPlace.Absolute"
prior.ROOTS += [COMPARE, TAME, ABS]
prior.MODULES = [LOCAL, BRIDGE]
prior.AXIOMS = [
    A + "compare_artin", A + "fullCoeff_eq_of_frob", A + "spec_analytic",
    A + "ArtinComparison.of_theories", L + "FinPlace.contact_tame",
    L + "artinCoeff_unramified", L + "artinCharge_unramified",
    E + "uniqueness",
] + [C + x for x in (
    "frob_mem_inertia_of_residue_one", "artinCoeff_inertia_average",
    "inertia_cases_of_two", "artinCoeff_two_standard", "artinCharge_two_standard",
    "logQ_single_ramified", "recovered_ramified_standard", "standard_real_shifts",
    "standard_logQ_229")]
prior.REPLAY = [COMPARE, TAME, ABS, L + "ArtinBasic", LOCAL, BRIDGE]
prior.QUERIES = [
    (COMPARE, A + "compare_artin", A + "IsSpectrum.modeWave_isSpectral",
     A + "IsSpectrum.modeWave_hasPrimeCoeffs", A + "fullCoeff_eq_of_frob",
     E + "Uniqueness.compare", A + "MatchesFrob", L + "IsArtinExplicit",
     L + "ExplicitData.IsAnalytic"),
    (COMPARE, A + "ArtinComparison.of_theories", A + "compare_artin",
     A + "spec_analytic", L + "ArtinTheory", L + "FiniteArtinTheory", E + "Uniqueness"),
    (BRIDGE, C + "recovered_ramified_standard", A + "compare_artin",
     E + "uniqueness", C + "artinCoeff_two_standard", A + "MatchesFrob",
     L + "ExplicitData.IsAnalytic"),
    (BRIDGE, C + "standard_logQ_229", C + "artinCharge_two_standard",
     L + "FinPlace.contact_tame", C + "logQ_single_ramified",
     L + "artinCharge_unramified"),
]

if __name__ == "__main__":
    prior.main()
