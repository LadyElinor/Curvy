"""Actual pinned modes/wave closure, omitted-label control and remaining inputs."""
import tower_slice as tower

prior = tower.prior
A, F, C = tower.A, tower.F, tower.C
M = A + "ModesClosure"
W = A + "WaveClosure"
SC = A + "SignedClosure"
SX = A + "IsSpectralEnergy.SkyExists"
SE = A + "SpecSky.Selectors"
SM = A + "SpecSky.SkyMass"
SF = A + "SpecSky.SkyFinish"
WE = A + "Wave.WaveExists"
LOCAL = "ModesWaveBridge"
prior.ROOTS += [M, W]
prior.MODULES = [LOCAL]
prior.AXIOMS = [A + x for x in (
    "modesTheory", "waveTheory", "signedTheory", "IsSpectralEnergy.sky",
    "SpecSky.exact_energy", "SpecSky.heavy", "SpecSky.Exact.finish",
    "IsSpectralPair.unique", "resolverTheory", "Wave.construction", "Wave.cost",
    "PackedRep.scalar", "thetaB_zero_iff",
)] + [C + x for x in (
    "kernel_omitted", "pair_omitted", "chosen_pair_omitted", "modes_omitted",
    "energy_omitted", "spectrum_from_energy", "energy_unique_on_signals",
    "scalar_support_from_energy", "real_zero_mass_from_energy",
    "closedLevelWave", "closedWave",
)]
prior.REPLAY = [M, W, SC, SX, SE, SM, SF, WE, A + "ScalarSupport", LOCAL]
prior.QUERIES = [
    (M, A + "modesTheory", A + "signedTheory", A + "IsSpectralEnergy.sky",
     A + "SpecSky.exact_energy", A + "SpecSky.heavy", A + "SpecSky.Exact.finish",
     A + "IsSpectralPair.eq_spectralMeasure", A + "resolverTheory"),
    (W, A + "waveTheory", A + "Wave.construction", A + "Wave.dist_ext",
     A + "Wave.cost"),
    (SC, A + "signedTheory", A + "PackedRep.scalar", A + "thetaB_zero_iff",
     A + "PackedRep.division_large"),
    (LOCAL, C + "closedWave", F + "haveWave_of", F + "haveLevelWave_of",
     A + "modesTheory", A + "waveTheory", A + "HaveTapeTransfer.result"),
    (LOCAL, C + "energy_unique_on_signals", A + "modesTheory",
     A + "IsSpectralEnergy.eq_spectralEnergy", C + "chosen_pair_omitted",
     A + "spectralEnergy"),
    (LOCAL, C + "scalar_support_from_energy", A + "modesTheory",
     A + "ScalarSpectrum.zeros", A + "PackedRep.scalar"),
    (LOCAL, C + "energy_omitted", A + "IsSpectralEnergy.mixed", A + "rawForward"),
]

if __name__ == "__main__":
    prior.main()
