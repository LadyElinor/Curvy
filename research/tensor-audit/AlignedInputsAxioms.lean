module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeWire.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.ReversePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseMotionValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RecoveryClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RichClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.TransferProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure

/-! Axiom surface for the compiled aligned-stage input closures.

This module deliberately prints only upstream declarations. It prints the
compiled epoch-richness and energization closures, while the full aligned
stage and transfer remain separate source-only boundaries. -/

#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeWire.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseOf.horizon
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Recovery.trim
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.epochTheoryPlus
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.certification
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.energization
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.aligned_stage
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.transfer_height_aligned
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.transfer_height
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.modesTheory
