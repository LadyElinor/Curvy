"""Exact upstream tilt closure and information boundaries, separate toolchain."""
import modes_slice as modes

prior = modes.prior
A, F, C = modes.A, modes.F, modes.C
AR = A + "Arith."
T = AR + "TiltTrick."
P = "OAI.Probability.Langlands."
CLOS = AR + "HaveTiltTrick.TiltTrickClosure"
CAN = AR + "HaveCanSpec.CanSpecClosure"
CAN_GOOD = AR + "Place.CanSpecGood"
PAIR = T + "PairedTiltTrick"
ROAD = T + "Road.TiltRoad"
HEAT = T + "TiltHeat"
RUN = T + "TiltRun"
COP = AR + "Place.Coprime"
CALL = P + "Call"
CONV = P + "CallConvolution"
LOCAL = "TiltBridge"
prior.ROOTS += [CLOS]
prior.MODULES = [modes.LOCAL, LOCAL]
prior.AXIOMS = [AR + x for x in (
    "HaveTiltTrick.proved", "HaveCanSpec.proved", "Place.canSpec_good",
    "Place.Coprime.isZero",
)] + [T + x for x in (
    "Road.ambient", "convolution", "paired", "Road.eventually_single",
    "eventually_run_near", "Road.small_excess_rat", "Road.small_excess",
    "Road.error_lim", "Road.error_lip",
)] + [P + x for x in (
    "abs_callPayoff_conv_sub_le", "measure_ext_of_callPayoff",
)] + [C + x for x in (
    "place_not_coprime_self", "coprime_places_injective", "coprime_places_infinite",
    "road_weighted_budget", "ambient_from_full_road", "levelWave_after_tilt",
    "wave_after_tilt", "joint_call_error", "joint_call_limit", "bounded_strike_blind",
)]
prior.REPLAY = [CLOS, CAN, CAN_GOOD, PAIR, ROAD, HEAT, RUN, COP, CALL, CONV, LOCAL]
prior.QUERIES = [
    (CLOS, AR + "HaveTiltTrick.proved", AR + "HaveCanSpec.proved",
     AR + "Place.canSpec_good", T + "Road.ambient",
     T + "convolution", AR + "Compatible.convolution",
     P + "measure_ext_of_callPayoff"),
    (PAIR, T + "paired", T + "Road.eventually_single",
     T + "eventually_run_near", T + "Road.error_lim",
     T + "Road.small_excess_rat", AR + "sum_weight_mul_excess_le"),
    (LOCAL, C + "wave_after_tilt", AR + "HaveTiltTrick.proved",
     A + "modesTheory", A + "waveTheory", A + "HaveTapeTransfer.result"),
    (LOCAL, C + "coprime_places_infinite", C + "place_not_coprime_self",
     AR + "Place.Coprime.isZero", AR + "Place.deg_window"),
    (LOCAL, C + "joint_call_limit", C + "joint_call_error",
     P + "abs_callPayoff_conv_sub_le", P + "measure_ext_of_callPayoff"),
]

if __name__ == "__main__":
    prior.main()
