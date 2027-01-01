"""Pinned compiled tower calibration, level-wave production and trace transport."""
import artin_slice as artin

prior = artin.prior
L, A = prior.L, prior.A
F = L + "FundamentalCurve."
C = "CurvyAudit."
T = F + "Tower.Calibration"
W = F + "WaveTransition"
G = F + "Global"
R = F + "Reg.Finish"
CYL = L + "URep.CylChar"
S = A + "LevelSpectrum"
LOCAL, CAL = "TowerTraceBridge", "TowerCalibrationBridge"
prior.ROOTS += [T, W, G, R, CYL]
prior.MODULES = [LOCAL, CAL]
prior.AXIOMS = [
    F + "Tower.time_calibration",
    A + "PrimeMotion.IsLevel.spectrum",
    A + "Tape.Label.Phase.spectral_energy",
    A + "IsSpectralEnergy.spectrum",
    F + "haveLevelWave_of",
    F + "haveWave_of",
    F + "Tower.wave_proj",
    F + "Reg.trace_bump",
] + [C + x for x in (
    "rationalDatum_spec", "towerArtinTrace", "towerArtinTrace_eq",
    "levelArtinPullback", "levelArtinFreq", "levelArtinMass", "towerRationalTrace", "towerCanonicalCalibrated",
    "towerArtinTrace_from_transfer")]
prior.REPLAY = [T, W, G, R, S, CYL, LOCAL, CAL]
prior.QUERIES = [
    (T, F + "Tower.time_calibration", A + "ArtinComparison.spec",
     A + "ArtinComparison.smooth", F + "ArtinLevelAPI.level",
     F + "HaveLevelWave.level", F + "HaveWave.proj", A + "IsLieWave.spectrum"),
    (S, A + "PrimeMotion.IsLevel.spectrum", A + "PrimeMotion.IsLevel.exists_witness",
     A + "Tape.Label.Phase.spectral_energy", A + "HaveTapeTransfer.result",
     A + "IsSpectralEnergy.spectrum", A + "ModesTheory.spectrum_energy"),
    (W, F + "haveLevelWave_of", A + "PrimeMotion.IsLevel.spectrum",
     A + "IsSpectrum.isLieWave", A + "WaveTheory.construction",
     A + "HaveTapeTransfer.result", A + "ModesTheory.spectrum_energy"),
    (G, F + "haveWave_of", F + "Tower.wave_proj", F + "Tower.wave_glues",
     F + "HaveLevelWave.transition"),
    (LOCAL, C + "levelArtinMass", C + "levelArtinFreq", F + "Wave.Push.freq_eq", F + "ArtinLevelAPI.transition",
     F + "HaveLevelWave.transition"),
    (CAL, C + "towerArtinTrace_from_transfer", F + "haveLevelWave_of",
     F + "haveWave_of", C + "towerArtinTrace", A + "ArtinComparison.smooth",
     A + "HaveTapeTransfer.result", A + "ModesTheory.spectrum_energy",
     A + "WaveTheory.construction"),
    (CAL, C + "towerCanonicalCalibrated", C + "towerRationalTrace",
     F + "Reg.trace_bump", A + "ArtinComparison.smooth"),
]

if __name__ == "__main__":
    prior.main()
