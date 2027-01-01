"""Pinned replay of the fixed-probability ramified return obstruction."""
import modes_slice as modes

prior = modes.prior
A, C = modes.A, modes.C
LOCAL = "RamifiedPowerBridge"
# Recompile the exact local dependencies, rather than relying on a previously
# produced local olean. The upstream source roots are the modes-slice roots.
prior.MODULES = ["ArtinLocalBridge", "ArtinCompareBridge", modes.LOCAL, LOCAL]
prior.AXIOMS = [C + x for x in (
    "sixth_perm_power", "traceCoeff_of_identity_power",
    "ramified_fixed_law_obstruction", "ramified_must_be_omitted",
)]
prior.REPLAY = prior.MODULES.copy()
prior.QUERIES = [
    (LOCAL, C + "ramified_must_be_omitted", C + "recovered_ramified_standard",
     C + "traceCoeff_of_identity_power", A + "HasFullLaw.fullCoeff_of_notMem",
     A + "compare_artin"),
]

if __name__ == "__main__":
    prior.main()
