"""Pinned actual phase height alignment and finalization, no full transfer assumption."""
import tilt_slice as tilt

prior = tilt.prior
A, F, C = tilt.A, tilt.F, tilt.C
L = A + "Tape.Label."
PH = L + "Phase."
KG = A + "KernelSource.Good."
TRANS = L + "TransferHeight"
STAGE = PH + "StageTransfer"
ALIGN = A + "KernelAlignment"
CONTACT = L + "ContactPrice"
CM = A + "ContactMixed"
ENERGY = A + "EnergyProfile"
LOCAL = "HeightAnchorBridge"

prior.ROOTS += [TRANS, STAGE]
prior.MODULES = [LOCAL]
prior.AXIOMS = [L + x for x in (
    "canonical", "finalize_phase", "Phase.align", "Phase.primal_fee",
    "Phase.eventually_addContacts_submod", "Phase.mixed_of_energy", "Interpolates.kernel_inf",
)] + [KG + x for x in ("align_law", "align_pair")] + [A + x for x in (
    "HasMixed.of_contacts", "Semienergy.profile_smul", "HasAffineHeight.ne_top_iff",
)] + [C + x for x in (
    "energy_at_width", "height_eq_iff_energy", "height_cross_width",
    "energy_eq_of_profile_anchors", "energy_eq_of_fixed_anchor",
    "heights_eq_of_fixed_anchor", "finite_height_error", "scaled_height_error",
    "coordinate_anchor_blind", "phase_from_height", "canonical_energy_eq",
    "regular_iff_height", "phase_from_stage_anchor",
)]
prior.REPLAY = [TRANS, STAGE, ALIGN, CONTACT, CM, ENERGY, A + "TransferAPI", LOCAL]
prior.QUERIES = [
    (TRANS, L + "canonical", A + "HasHeightLaw.isEnergy",
     A + "HaveTapeRank.result", A + "Tape.Label.energy", A + "HasAffineHeight.ne_top_iff"),
    (TRANS, L + "finalize_phase", PH + "mixed_of_energy",
     PH + "eventually_addContacts_submod", PH + "primal_fee",
     A + "HasMixed.of_contacts", A + "HaveTapeRank.result", A + "HaveTapeRow.result"),
    (STAGE, PH + "align", A + "Packet.Energization.exists_energized",
     KG + "align_law", L + "canonical", A + "HasHeightLaw.affine"),
    (ALIGN, KG + "align_law", A + "Semienergy.profile_smul",
     A + "RecoveryTheory.of_right_covariant", A + "HasHeightLaw.recover"),
    (LOCAL, C + "phase_from_stage_anchor", PH + "align", L + "finalize_phase",
     KG + "align_law", A + "Packet.Energization.exists_energized",
     A + "HaveTapeRank.result", A + "HaveTapeRow.result"),
    (LOCAL, C + "heights_eq_of_fixed_anchor", C + "energy_eq_of_fixed_anchor",
     C + "height_eq_iff_energy", A + "Semienergy.profile_smul"),
    (LOCAL, C + "regular_iff_height", C + "phase_from_height",
     L + "finalize_phase", L + "canonical", A + "HasAffineHeight.ne_top_iff"),
]

if __name__ == "__main__":
    prior.main()
