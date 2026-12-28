/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Definitions
public import PiDisjunctivity.BlockValue
public import PiDisjunctivity.Digits
public import PiDisjunctivity.Disjunctivity
public import PiDisjunctivity.Cylinders
public import PiDisjunctivity.Conjectures
public import PiDisjunctivity.OrbitEquivalence
public import PiDisjunctivity.OrbitCriteria
public import PiDisjunctivity.AffineOrbit
public import PiDisjunctivity.BBP.Series
public import PiDisjunctivity.BBP.Orbit
public import PiDisjunctivity.BBP.Tail
public import PiDisjunctivity.BBP.TailAsymptotics
public import PiDisjunctivity.BBP.ShiftedTailMoments
public import PiDisjunctivity.BBP.MomentTaylorWeights
public import PiDisjunctivity.BBP.MomentDyadicResidues
public import PiDisjunctivity.BBP.MomentResidueGrid
public import PiDisjunctivity.BBP.JointGridBounds
public import PiDisjunctivity.BBP.JointPrefixGrid
public import PiDisjunctivity.BBP.ShiftedTailExpansion
public import PiDisjunctivity.BBP.ShiftedTailSigns
public import PiDisjunctivity.BBP.ShiftedTailShadow
public import PiDisjunctivity.BBP.ShiftedSuffix
public import PiDisjunctivity.BBP.DyadicTailShadow
public import PiDisjunctivity.BBP.RationalPrefix
public import PiDisjunctivity.BBP.RationalEntry
public import PiDisjunctivity.BBP.PrimeDenominator
public import PiDisjunctivity.BBP.EulerCover
public import PiDisjunctivity.PrimeGrid17
public import PiDisjunctivity.ShiftedGrid
public import PiDisjunctivity.RationalHexOrbit
public import PiDisjunctivity.BBP.DenominatorGrid
public import PiDisjunctivity.BBP.DyadicGrid
public import PiDisjunctivity.BBP.DyadicComparison
public import PiDisjunctivity.FiniteWordDiscrepancy
public import PiDisjunctivity.OneSidedBBPDisjunctivity
public import PiDisjunctivity.RationalGridDiscrepancy
public import PiDisjunctivity.RationalLock
public import PiDisjunctivity.Moments.HausdorffChebyshev
public import PiDisjunctivity.Moments.HausdorffLeibnizCollapse
public import PiDisjunctivity.BBP.AlteredSeedCountermodel
public import PiDisjunctivity.BBP.FiveAdicNonCancellation
public import PiDisjunctivity.BBP.AcceleratedFiveAdicShadow
public import PiDisjunctivity.BBP.CollisionVisitationBridge
public import PiDisjunctivity.BBP.ExceptionalDirectionLift
public import PiDisjunctivity.BBP.TwoOrderHeightRigidity
public import PiDisjunctivity.BBP.CrossAnchorObstruction
public import PiDisjunctivity.BBP.WallCAvoidingModels
public import PiDisjunctivity.BBP.MultiShiftNonCollapse
public import PiDisjunctivity.BBP.ThueMorseThreshold
public import PiDisjunctivity.BBP.ThueMorseSubshift
public import PiDisjunctivity.BBP.CancellingDipoleCountermodel
public import PiDisjunctivity.BBP.TwoAdicSmoothCountermodel
public import PiDisjunctivity.Stoneham.Normality
public import PiDisjunctivity.Stoneham.DivisorBound
public import PiDisjunctivity.Stoneham.WeylDifferencing
public import PiDisjunctivity.Stoneham.SimultaneousLTE
public import PiDisjunctivity.Stoneham.MultiPrimeExpSum
public import PiDisjunctivity.Stoneham.SmoothBBPNormal
public import PiDisjunctivity.Stoneham.MultiStonehamNormal
public import PiDisjunctivity.Stoneham.WeightedStonehamDichotomy
public import PiDisjunctivity.Stoneham.GrowingSmoothBBPNormal
public import PiDisjunctivity.Stoneham.ExplicitGrowingSmoothBBP
public import PiDisjunctivity.Stoneham.TwoTierSquarefreeBBPNormal
import PiDisjunctivity.Examples

/-! Hexadecimal disjunctivity: foundations, orbit criteria, BBP analytic lemmas, and examples. -/
