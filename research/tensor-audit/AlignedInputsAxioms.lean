module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeWire.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.ReversePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseMotionValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RecoveryClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel

/-! Axiom surface for the compiled aligned-stage input closures.

This module deliberately prints only upstream declarations.  It does not
assert the aligned stage, epoch richness, or energization; those remain a
separate source-only boundary until their larger build is available. -/

#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeWire.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.proved
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseOf.horizon
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.Recovery.trim
#print axioms OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI.proved
