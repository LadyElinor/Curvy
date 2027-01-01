"""Actual upstream rank/row closures and their height consequences."""
import height_anchor_slice as height

prior = height.prior
A, C, L, PH = height.A, height.C, height.L, height.PH
RANK = A + "HaveTapeRank.Rank"
ROW = A + "HaveTapeRow.Row"
DEPTH = A + "HaveTapeDepth.Depth"
EVAL = A + "Arith.EvalClosure"
RP = A + "RankProof"
RW = A + "RowProof"
RA = L + "RankAnalytic"
GRADE = A + "Tape.Grade"
RES = L + "Reservoir.Excess"
EX = A + "Arith.Excess"
LOCAL = "RankRowBridge"

# Reuse the strict checker with just the actual import roots of the new
# modules and their explicitly audited declarations. Previous receipt
# scripts are unchanged; the shared probe also imports Explicit.Returns.
prior.ROOTS = [height.TRANS, height.STAGE, height.ALIGN, height.ENERGY,
               A + "PrimeMotion", RANK, ROW, DEPTH, EVAL, RP, RW, RA,
               GRADE, RES, EX, A + "RankUpper", prior.E + "Returns"]
prior.EXACT_REPLAY = True
prior.MODULE_PROBE = True
prior.PROGRESS = True
prior.MODULES = [height.LOCAL, "RankBridge", "HorizonBridge", LOCAL]
prior.AXIOMS = [A + x for x in (
    "HaveTapeRank.proved", "HaveTapeRow.proved", "HaveTapeDepth.proved",
    "Arith.EvalRank.proved", "Arith.EvalSimplex.proved", "tapeRankProof",
    "tapeRowProof", "Arith.sum_weight_mul_excessMap_le",
)] + [L + "fromCharge", L + "IsSeparator.charge"] + [C + x for x in (
    "actual_probe_rank", "actual_kernel_rank", "actual_rank_zero_iff",
    "equal_mass_rank", "rank_width_difference", "actual_kernel_meet",
    "actual_row", "actual_grade", "finite_row_width",
    "finite_horizon_eventually_zero", "finite_horizon_obstruction",
    "phase_height_closed_rank_row", "phase_anchor_closed_rank_row",
)]
prior.REPLAY = [RANK, ROW, DEPTH, EVAL, RP, RW, RA, GRADE, RES, EX, A + "RankUpper", "RankBridge", "HorizonBridge", LOCAL]
prior.QUERIES = [
    (RANK, A + "HaveTapeRank.proved", A + "tapeRankProof",
     A + "HaveTapeDepth.proved", A + "Arith.EvalRank.proved",
     L + "fromCharge", L + "IsSeparator.charge",
     A + "Arith.sum_weight_mul_excessMap_le"),
    (ROW, A + "HaveTapeRow.proved", A + "tapeRowProof",
     A + "HaveTapeDepth.proved", A + "Arith.EvalRank.proved",
     A + "Tape.gradeProof"),
    (LOCAL, C + "phase_height_closed_rank_row", C + "phase_from_height",
     A + "HaveTapeRank.proved", A + "HaveTapeRow.proved", L + "finalize_phase"),
    (LOCAL, C + "phase_anchor_closed_rank_row", C + "phase_from_stage_anchor",
     A + "HaveTapeRank.proved", A + "HaveTapeRow.proved", PH + "align"),
    (LOCAL, C + "finite_row_width", C + "actual_row", A + "HaveTapeRow.proved",
     A + "tapeRowProof"),
    ("RankBridge", C + "actual_kernel_meet", A + "HaveTapeRank.proved",
     L + "Interpolates.kernel_inf"),
    ("HorizonBridge", C + "finite_horizon_obstruction",
     C + "finite_horizon_eventually_zero", A + "horizonSum",
     A + "PrimeMotion.measure_of_notMem"),
]

if __name__ == "__main__":
    prior.main()
