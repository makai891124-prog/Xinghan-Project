#!/usr/bin/env python3
"""Prepare and replay the plane reduction in a fresh Lake workspace.

Run with --source to use a local Git mirror. Otherwise the pinned upstream
files and dependencies are fetched. Only the selected modules are exported.
The Lean audit checks the axioms of the *displayed types*, including premises.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "source-lock.json").read_bytes())
SHA = "20fa34599f5189dd569d96dd22f306c94ab1c446"
URL = "https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4.git"
ROOTS = "Discretize Finitize Coloring Cube Jordan".split()
PRIOR = "Kempe Transport Shadow Double Boundary Reduction Euler Bridge Cross Hub Fixed OrbitCount Orbit Return".split()
PRIOR += """
Lock Cuts Interior Realize Circuit Roles Residue Overlap Names ClockBalance
LowerCount Consequence Fiber Sieve CycleBound Reroute LaneHall SwitchSieve BitFiber
FiberSize LaneWeight BitMove ThreeReadings TwinOrbit ClauseSurgery FiberTest FiberJam Matched FiberGlue
EarlyRun TenCycle SignCube TenClock TenLocal TenWeight TenParts TenPatch TenLift
""".split()
ORDER = """
Fibre Orbits Atlas TaitAtlas Heawood Target Splitting Defects Branching Frames
Rotation Pins Balance Polar Growth Spanning Trace Forest Begin
Mixed Slices Leading Minor Switches Response Reach Families
Echo Playback Sight
Closed Coherence Pieces Windows Payment OrderChain Ladder BuildProbe
Reanchor PatchGrow OriginChoice
FreeForest Erasure Mobile Choices Census Capacity
Frames3 Projections FourCorners Offsets Bills FrameMap SameReading ThreePins
FiveFlow FiveGradient Lanes LanePick LaneParity FiveLanes FivePair FiveParity
Intensity CutLaw FiveCuts FiveGoal
Cyclic HalfMatch LongEven ClockFace TenTicks BitTransport ShortLong TenGoal
Integral TallClock Journeys Street Minty Tolls Tight Passage DropZero Locked
Drawing Bypass Fuse DartCount Scene Density Pinch Fresh FivePlane MinimalNet FiveSite TwelveSites SingleFace Doors
Separation Gather CliqueFour Star RingData Pentagon TwoRecords PairExact Threads
Shrink Apex PentagonCross Change Oblong ThreeEach MinorBridge OldCritical Seats AllClocks
Twins ReadPairs ComplementPair AcrossPair FreeCount FiveTotals Quarter AllTables ProjectionGoal OppositePair OneError SharedWeight SixWheel OuterWeights Catalogue PentWeight AdjacentFive FourAcross
Fences SidePaint SmallCut TrailSets SplitTrail TwoGathers TwoContacts EdgeBarrier FreeFlanks ChangeSide ThreeSides FrozenTriple
EdgeInclusion CutAreas TintArea SpanningCount OnePair SpanningGoal
ColourPair RouteCount ColourRoutes LiftRoute RepairFault Sheltered DiscardTests TestedGoal
EndFamily SquareBalance NineCells SilentBins ReachBins FixedNinth EndConnection
EndLocks CellNumbers ReachLocked FullFive ThreeFifths WheelFraction
MovesAt FirstSweep ThreeMoves LevelDouble ShortConnection FractionGoal
DiskOrder DiskSigns TurnFlags RecoverDisk ArcScore ArcCuts BandConnection
DiskReading DiskCancel EqualBatches IntegerDisk DiskExpansion HighestMoment ProjectedRows ArcRows ArcSize RimConnection
NestedCuts IncomingHeight EliminateBits TurnSum StrictHeight MarkGrid MarkBasis CountByMarks BandReturn LinkedSum BothBands LastTerm WeightLayers MassFormula ArcFactorial
ThirdMask MaskedEdges BlockPalette ThirdCoefficient MaskRepair FixedPart MorePositions MaskGoal TestedParts
ThirdContact CountContacts IsolatedFive ThreeSix LightEdges
ParityTest SectorSignal TestTriangle SingleSector FourSites WheelTest
SmallerJoin DoubleJoin TwinSides ForcedPair FarSlots ChooseSides
PairSignal PairComplement CollisionTest ExactThree ExteriorCount SideTestGoal
MatchSides MatchExact
SpinOperators SpinPass SpinLine SpinBatch SpinTurns SpinDiagonal SpinValue
SpinAverage SpinCut SpinFront SpinLinked SpinOne SpinMoves SpinReach
SpinFive SpinBehind SpinPrices SpinCosts SpinShort SpinTotals SpinRatio
SpinAxes SpinHalves SpinParity SpinExtra SpinDiagonals SpinWheel SpinGap
TreeShape TreeTriangular TreeTape TreeTransition TreeWord TreeRead TreeRun
TreeQuaternion TreeRigid TreeJam TreeExample TreeCrossed TreeStrip TreeCurve
TreeFans TreeGuard TreeAttach TreeTwoFans
TreeBoundary TreeEdgeBlock TreeTurn TreeRules
TreeLayout TreeFlux TreeOrder TreeDistance TreeSeparate
TreeRibbon TreeSwitch TreeStripes TreePalette TreeTable
TreeRotate TreeCaps TreeRows TreeLift
TreeTrace TreeOpposite TreeStrand TreeHalve TreePower
TreePrefix TreeSubword TreeWindows TreeChips TreePool TreeOmit
TreeDensity TreeSites TreeSprout TreeGarden TreeGrowth TreeCompare
TreeReadings TreeMenu TreeCommon TreeIncidence TreeFloor
TreeSocket TreeOutside TreeCounts TreeCouple TreeFactor
TreeWeight TreeIsolate TreeBills TreeSplit TreeBillMean TreeBillCost
TreeTuned TreeProbeCost TreeLoss TreeBarrier
TreeFourBlocks TreePermutation TreeWide TreeFees
TreeMean TreeMeter TreeBias TreeProfile TreeResolution TreeMemory
TreeGraft TreeMount TreeSeam TreeInterface TreeCapping TreeRename TreeStem TreeTwoSeam
TreeVary TreeDual TreePulses TreeDerivation TreeDerivative TreeForestSignal
TreeInsideCount TreeFlanks TreeTransfer TreeOutsideCount TreeTwoFlanks TreePortLaw TreeThreeForms TreeThreeSeam
TreeFiveCycle TreeWheelMeet TreeFiveCodes TreeFiveCurrent TreeReroot
TreeRotatePorts TreeCapAtOne TreeSpokes TreeOneSpoke TreeInnerWheel
TreeWheelInsert TreeOuterWheel TreeComplementary TreeTightSeam TreeRigidGoal
JoinBoundary JoinTwoCuts JoinPhase JoinRead JoinWrite
JoinInverse JoinFreedom JoinCount JoinPulse
JoinCarry JoinTest JoinHome JoinSelect
JoinEncode JoinBlocks JoinMatchingGoal
JoinMass JoinOddPart JoinTriple JoinCost
JoinTutte JoinAgreed JoinLift JoinFirst
JoinOddTest JoinSimultaneous JoinFootprint
JoinOddFoot JoinSpokes
MixNetwork MixEnsemble MixSupport MixSeats MixSingle MixTake MixProper
MixStep MixRemainder MixProgress MixProject MixNewMass
MixContract MixPick MixJoint MixMarginals MixGlue
MixDecompose MixCount MixPlane MixThirds
MixCharge MixPressure MixBill MixMany MixThree
MixSixth MixEqual MixExtreme
MixSigned MixCritical
MixQuartet MixRepeated MixBank MixPolar MixNarrow MixIdle MixSide
MixPreserve MixGrowth MixEnclose MixSlots MixTwoSlots MixSegment MixTwin MixPiece MixRegular
MixJoining MixBits MixFlux MixCrossing MixTriangleLaw
MixTracePair MixSideTrace MixSeparate MixRoutes MixMiddle MixSix
MixShare MixCeiling MixPartner MixThreeColours
MixThirdGoal MixMinimum MixTilt MixRigid
MixRechoose MixPivot MixSkip
MixBest MixRaise
RimProbeWord RimProbeDefinition RimProbeSpare RimProbeRich
RimProbeFan RimProbeTurn RimProbeHub RimProbeImages
RimProbeChange RimProbeShorten RimProbeFour RimProbeSafe
RimProbeTests RimProbeExact RimProbeRows RimProbeRotate
RimProbeWheel RimProbeGoal
RimProbeAlternate RimProbeMoment RimProbePin RimProbeGrid
RimProbeSix RimProbePalette RimProbeIsolate RimProbeFrame
RimProbeReadA RimProbeReadB RimProbeReadC RimProbeReadD RimProbeReadE RimProbeReadAll
RimProbeRigid RimProbeCommon RimProbeNamed RimProbePaths RimProbeUniversal RimProbePositive
RimProbeOrbit RimProbeDouble RimProbeCriterion
RimProbeMatrix RimProbeSites RimProbeFreeze RimProbeFactors
RimProbePressure RimProbeThin RimProbeExchange RimProbeFreedom
RimProbeRestricted RimProbeSurplus RimProbeSubgraph
RimProbeDiamond RimProbeCorner
RimProbeSlice RimProbeTen RimProbeDihedral RimProbeArc
RimProbeRuns RimProbePivot RimProbePairs
RimProbeOdd RimProbeStripes
RimProbeCrown
RimProbeRooted RimProbeRoots RimProbeFanArc
RimProbeFibres RimProbeChords RimProbeInterlace
RimProbeWalk RimProbeFolds
RimProbeCutPath
RimProbeInside RimProbeSurround RimProbeGather
RimProbeAnchors RimProbePetal
RimProbePattern
RimProbeRestore
RimProbeBalance RimProbeSquareWord RimProbeSquareMix
RimProbeDiagonal RimProbeCap RimProbeBelt
RimProbeSquareSide RimProbeGlue
RimProbeJoinSquare
RimProbePocket RimProbePocketEdges
RimProbePocketFence RimProbeShift
RimProbeNoPetals
RimProbeCornerMap RimProbeCornerFace RimProbePartCounts
RimProbeCornerParts RimProbeCornerCount RimProbeAddEdge
RimProbeMaximal
RimProbeTriangleCount
RimProbeNoCut RimProbeBridgeArc RimProbeSkip
RimProbeDartRing RimProbeFullFan
RimProbeEveryRim
RimProbeMutual RimProbeFiveLinks RimProbeJointSite
RimProbeFiveBase RimProbeMiddle
RimProbeMiddleEdges RimProbeInterleave
RimProbeBuildTen
RimProbeWeight RimProbeLightSum
RimProbeLightPair RimProbeLowRing
RimProbeShortfall
RimProbeEighteen
RimProbeOpenArc
RimProbeFenceHits
RimProbeFenceDegree
RimProbeFiveConnected
RimProbeFiveBand
RimProbePentCap RimProbePentPaint RimProbePentTrack RimProbePentSpare RimProbePentPivot RimProbePentGrid RimProbePentTrace
RimProbePentCurrent
RimProbePentagon
RimProbeOtherSide
RimProbeTwoCentres RimProbeCutTriangle RimProbeCutChain RimProbeCutCycle RimProbeInternalSix
RimProbeCutLift
RimProbeSafeShrink
RimProbeForkPaint
RimProbeForkArc RimProbeForkDegree RimProbeForkTest RimProbeMarkCount
RimProbeMarkStep
RimProbeMarkAll
RimProbeDirectMerge
RimProbeFifteen RimProbeArcBarrier RimProbeArcCounts
RimProbeArcDifference
RimProbeArcRecovery
RimProbeArcOpen
RimProbeTwoArcs
RimProbeSaturated
RimProbeFourCells RimProbeWideCells RimProbeSixTurns RimProbeOppositeLace RimProbeSixSum
RimProbeSixLinks
RimProbeSixSector
RimProbeTripleMass
RimProbeShortGap RimProbeTriplePositive RimProbeSixRoutes RimProbeHookChord RimProbeExchangeEdge RimProbeExtraLink RimProbeNestedPairs
RimProbeForceTriple
RimProbeForceNested
RimProbeTwistTurn
RimProbePrefixLaw RimProbeTriangleDisk RimProbeSevenPrefix RimProbeAcrossA RimProbeAcrossB RimProbeAcrossC RimProbeAcrossD
RimProbeTriangleZero
RimProbeTriangleLace
RimProbeOuterRing
RimProbeOuterEnds RimProbeOuterFive RimProbeOuterBridge RimProbePairOnSix RimProbeSevenAround RimProbeThreePaints RimProbePairDisk
RimProbePairBlocks
RimProbeFourStarts
RimProbeNameFactor
RimProbeSidePatterns RimProbeSideCount RimProbeRadial RimProbeRadialFive RimProbeSixBalance
RimProbePinnedSplit
RimProbeRadialPair
RimProbeFibreCount
RimProbeBucketSix RimProbeSixSingles RimProbeSoloTable
RimProbeTenMass
RimProbeDoubleHoles
RimProbeEnclosed
RimProbeLastStart RimProbeWholeWindow RimProbeWindowSwap RimProbeWindowFloor RimProbeWindowHall
RimProbeWindowAccess
RimProbeWindowNine
RimProbeBlockSelections
RimProbeOrbitFloor RimProbeMixedBlocks RimProbeRigidBlocks RimProbeOrbitTest
RimProbeJointFloor
RimProbeSoloCertificate
RimProbePentLevel
RimProbePentGap RimProbePentBudget RimProbePentPeel RimProbePentDomino RimProbePentShort RimProbePentPack RimProbePentOptimal RimProbePentRebuild
RimProbePentDecode
RimProbePentSurvival
RimProbeGapCode
RimProbeGapTable RimProbeGapCouple RimProbeGapEars RimProbeGapTransfer
RimProbeGapDark
RimProbeGapTrade
RimProbeTwoPosts
RimProbeStarMove RimProbeStarSealed RimProbeStarTravel RimProbeStarStat RimProbeStarBoth RimProbeStarInside RimProbeStarOutside RimProbeLeftStar RimProbeRightStar RimProbeStarLoop RimProbeStarReturn RimProbeStarHalf RimProbeStarCap RimProbeStarBlank
RimProbeStarEight
RimProbeStarMultiple
RimProbeStarChanged
RimProbeStarAcross RimProbeStarAlong RimProbeStarTurnA RimProbeStarTurnB RimProbeStarExchange RimProbeStarNatural RimProbeStarRotated RimProbeStarEvery
RimProbeStarMask
RimProbeStarTest
RimProbeCompass
RimProbeViews RimProbeViewAdvance RimProbeViewLabels RimProbeViewPair RimProbeViewTable RimProbeViewMass RimProbeViewCount RimProbeViewDistance RimProbeViewMetric RimProbeViewCross RimProbeViewForm RimProbeViewExit RimProbeViewTriangle
RimProbeViewBound
RimProbeViewCeiling
RimProbeSpotCount
RimProbeSpotNames RimProbeSpotSides RimProbeSpotWeight RimProbeSpotSix RimProbeSpotPass RimProbeSpotBridge RimProbeSpotCircle RimProbeSpotLink RimProbeSpotTotal RimProbeSpotShare RimProbeSpotUnits RimProbeSpotScale RimProbeSpotParity RimProbeSpotLoop
RimProbeSpotRange
RimProbeSpotFour
RimProbeTwinPair
RimProbeTwinBalance RimProbeTwinBlank RimProbeTwinOne RimProbeTwinRecognise
RimProbeTwinLink
RimProbeTwinAll
RimProbeLoadEdges
RimProbeLoadGrow RimProbeLoadPair RimProbeLoadSite RimProbeLoadMix RimProbeLoadSum RimProbeLoadCap RimProbeLoadRoots RimProbeLoadNear RimProbeLoadSeven RimProbeLoadShift RimProbeLoadChoice RimProbeLoadWatch
RimProbeLoadOverlap
RimProbeLoadThirty
RimProbeCrossCore
RimProbeCrossEuler RimProbeCrossStrip RimProbeCrossCap RimProbeCrossFour RimProbeCrossSum RimProbeCrossChoice RimProbeCrossNext RimProbeCrossFree RimProbeCrossAvoid RimProbeNearTransfer RimProbeNearLabels RimProbeNearFirst RimProbeNearSingle
RimProbeNearChange
RimProbeNearTwo
RimProbeMassHalf
RimProbeMassCube
RimProbeMassTiny
RimProbeMassForty
RimProbeDartClique
RimProbeDartTurn RimProbeDartThird RimProbeDartFaces RimProbeDartHole RimProbeDartOdd RimProbeDartDisk RimProbeDialWrap RimProbeDialSignal RimProbeDialRing RimProbeDialPass RimProbeDialRun
RimProbeDialEnd
RimProbeDialTwice
RimProbeClockShift
RimProbeClockTwo RimProbeClockColumn RimProbeClockGuard RimProbeClockPair RimProbeClockInside RimProbeClockStep
RimProbeClockRest
RimProbeClockAlternate
RimProbeClockEdge
RimProbeClockExtra RimProbeClockMarks RimProbeClockStable RimProbeClockLow
RimProbeClockStart
RimProbeClockSite
RimProbeGaugeCell
RimProbeGaugeUnique RimProbeGaugeCut RimProbeGaugeLimits RimProbeGaugeKeep RimProbeGaugeOuter RimProbeGaugeAnchor RimProbePanelSwap
RimProbePanelRead
RimProbePanelCount
RimProbeTripleMove
RimProbeTripleTick RimProbeTripleTrace RimProbeTripleBook RimProbeTripleWheel RimProbeTripleIdentify RimProbeTripleSync RimProbeTripleFoot RimProbeTripleOutside
RimProbeTripleMate
RimProbeTripleCross
RimProbeTripleInk
RimProbeTripleTriangle RimProbeTripleRepeat RimProbeTripleAll RimProbeTripleDichotomy RimProbeTripleSum
RimProbeTripleFourth
RimProbeTripleCount
RimProbeWordsWidth
RimProbeWordsTests RimProbeWordsClose RimProbeWordsRing RimProbeWordsTestFan
RimProbeWordsSpot
RimProbeWordsCritical
RimProbeWordsExact
RimProbePowerCut RimProbePowerPositions RimProbePowerOne RimProbePowerMap RimProbePowerPins
RimProbePowerOutside
RimProbePowerLift
RimProbeJointFlow
RimProbeJointSquare RimProbeJointOdd RimProbeJointXor RimProbeJointAlternate RimProbeJointBit
RimProbeJointWindow
RimProbeJointDisk
RimProbeJointDecode
RimProbeJointBan
RimProbeJointSpread
RimProbeJointRepair
RimProbeJointSides
RimProbeJointRead
RimProbeJointSnag
RimProbeSeatMark
RimProbeSeatTriangle RimProbeSeatTurn RimProbeSeatGap RimProbeSeatLift
RimProbeSeatFlow
RimProbeSeatLock
RimProbeSeatTape
RimProbeSeatOdd RimProbeSeatRotor RimProbeSeatFold RimProbeSeatShift RimProbeSeatEdges
RimProbeSeatSpokes
RimProbeSeatStar
RimProbeDecadeRim
RimProbeDecadeOdd
RimProbeDecadeDrift
RimProbeDecadeReturn
RimProbeSwing
RimProbeSwingStar RimProbeSwingTime RimProbeSwingPath RimProbeSwingBand
RimProbeSwingOne
RimProbeSwingAll
RimProbeMassDart
RimProbeMassCut RimProbeMassMinor RimProbeMassInk RimProbeMassPhase RimProbeMassTime RimProbeMassSheet
RimProbeMassSplit
RimProbeMassWitness
RimProbeEvenShield
RimProbeEvenAnchor RimProbeEvenBound RimProbeEvenExact RimProbeEvenVolume RimProbeEvenLoad
RimProbeEvenBranch
RimProbeEvenGap
RimProbeExactPart
RimProbeExactEuler RimProbeExactCount RimProbeExactCuts RimProbeExactRim RimProbeExactPulse RimProbeExactMarch RimProbeExactFamily RimProbeExactTrace RimProbeExactSite
RimProbeExactResponse
RimProbeExactTally
RimProbeArrowRule
RimProbeArrowSplice RimProbeArrowFilm RimProbeArrowPath RimProbeArrowDial RimProbeArrowLogic RimProbeArrowSplit RimProbeArrowBoard RimProbeArrowBind RimProbeArrowShift RimProbeArrowHeight RimProbeArrowWalk
RimProbeArrowTwist
RimProbeArrowOcean
RimProbeLonePair
RimProbeLoneFive RimProbeLoneFour RimProbeLoneSpin RimProbeLoneLoop RimProbeLoneCut
RimProbeLoneTest
RimProbeLoneStar
RimProbeSideDisk
RimProbeSideTwin RimProbeSideMirror RimProbeSideSix RimProbeSideThree
RimProbeSideHeld
RimProbeSideArrow
RimProbeDuoPair
RimProbeDuoSix RimProbeDuoInside RimProbeDuoThin RimProbeDuoBlock RimProbeDuoTransfer RimProbeDuoLow RimProbeDuoHigh RimProbeDuoVolume
RimProbeDuoHits
RimProbeDuoTotals
RimProbeScaleBetween
RimProbeScaleStep RimProbeScaleSix RimProbeScaleThree RimProbeScaleSlots RimProbeScaleExtra RimProbeScaleRange RimProbeScaleWings
RimProbeScaleClock
RimProbeScaleLimits
RimProbePortRead
RimProbePortPlace RimProbePortTurn RimProbePortLift RimProbePortFill RimProbePortSplit RimProbePortDisk RimProbePortStar
RimProbePortStep
RimProbePortTime
RimProbeCoastBase
RimProbeCoastShared RimProbeCoastTwo RimProbeCoastOne RimProbeCoastEight RimProbeCoastFan RimProbeCoastSole RimProbeCoastPairs RimProbeCoastSignal
RimProbeCoastTotal
RimProbeThinFrame
RimProbeQuartetFourth
RimProbeQuartetTurn RimProbeQuartetBlock RimProbeQuartetFace RimProbeQuartetWalk RimProbeQuartetCross RimProbeQuartetSpace RimProbeQuartetWide RimProbeQuartetTotal RimProbeGapLast RimProbeGapFinal RimProbeGapTravel RimProbeGapInside
RimProbeGapTwo
RimProbeGapCount
RimProbeFoldFlag
RimProbeFoldClose RimProbeFoldPick RimProbeFoldCount RimProbeFoldEven RimProbeFoldTriangle RimProbeFoldSeats RimProbeFoldWindow RimProbeFoldRound RimProbeFoldMap RimProbeFoldDisk RimProbeFoldLine RimProbeFoldBoard RimProbeFoldOverlap RimProbeFoldRun RimProbeFoldLate RimProbeFoldTwice RimProbeFoldTrack
RimProbeFoldWindowTen
RimProbeFoldWeight
RimProbeWheelBeat
RimProbeWheelTurn RimProbeWheelThree RimProbeWheelPrice RimProbeWheelLink RimProbeWheelSum RimProbeWheelMeter RimProbeWheelTick RimProbeWheelBoth RimProbeWheelWires RimProbeWheelDegree
RimProbeWheelClock
RimProbeWheelFive
RimProbeTreeGrow
RimProbeTreeCost RimProbeTreePass RimProbeTreeConnected RimProbeTreeSides RimProbeTreeSum RimProbeTreeLimits RimProbeTreeFlow RimProbeTreeUpper RimProbeTreeTick RimProbeTreeExact
RimProbeTreeSlots
RimProbeTreeWhole
RimProbeFieldCloud
RimProbeFieldMerge RimProbeFieldDivide RimProbeFieldSite RimProbeFieldEdge RimProbeFieldPanel RimProbeFieldMinor
RimProbeFieldMark
RimProbeFieldNormal
RimProbeFieldApart
RimProbeFieldMany RimProbeFieldDegree RimProbeFieldBounds RimProbeFieldLines RimProbeFieldEnds RimProbeFieldMap RimProbeFieldSlopes RimProbeFieldSwatch RimProbeFieldSeparate RimProbeFieldCancel RimProbeFieldEight
RimProbeFieldFinite
RimProbeFieldMoment
RimProbeFieldPorts
RimProbeFieldLinks RimProbeFieldFan RimProbeFieldFour RimProbeFieldCube RimProbeFieldPower RimProbeFieldProduct RimProbeFieldVacant RimProbeFieldGate RimProbeFieldExtra RimProbeFieldSignal RimProbeFieldRaise RimProbeFieldSplit RimProbeFieldChoice RimProbeFieldBudget RimProbeFieldScan RimProbeFieldDetect RimProbeFieldRead RimProbeFieldRange RimProbeFieldHits RimProbeFieldEmpty RimProbeFieldTips RimProbeFieldTen RimProbeFieldRow RimProbeFieldLevel RimProbeFieldOrbit RimProbeFieldOrder RimProbeFieldBits RimProbeFieldNames RimProbeFieldGoal
RimProbeFieldRim
RimProbeFieldFive
RimProbeBoxForm
RimProbeBoxJoin RimProbeBoxSpoke RimProbeBoxData RimProbeBoxTrace RimProbeBoxCenter RimProbeBoxLead RimProbeBoxRow RimProbeBoxScore RimProbeBoxLegal RimProbeBoxExtend RimProbeBoxGraph RimProbeBoxInject RimProbeBoxEdges RimProbeBoxOrder RimProbeBoxProduct RimProbeBoxFactor RimProbeBoxCombine RimProbeBoxLift RimProbeBoxSend RimProbeBoxFloor RimProbeBoxOpen RimProbeBoxRise RimProbeBoxBelt RimProbeBoxPaint RimProbeBoxBeltSize RimProbeBoxNecklace RimProbeBoxEuler RimProbeBoxMap RimProbeBoxTies RimProbeBoxSphere RimProbeBoxSurface RimProbeBoxTiles RimProbeBoxOuter RimProbeBoxInner RimProbeBoxSteps RimProbeBoxTileRead RimProbeBoxTileLink RimProbeBoxPlanar RimProbeBoxSingle RimProbeBoxWall RimProbeBoxPortMap RimProbeBoxCorrespond RimProbeBoxOrient
RimProbeBoxActual
RimProbeBoxLimit
RimProbeArmTrace
RimProbeArmPolar RimProbeArmMove RimProbeArmExpand RimProbeArmRead RimProbeArmFold RimProbeArmCell RimProbeArmJoin RimProbeArmSum RimProbeArmBelt RimProbeArmGlue RimProbeArmChart RimProbeArmSheet RimProbeArmTiles RimProbeArmPoles RimProbeArmUnit RimProbeArmBound RimProbeArmShift RimProbeArmStart RimProbeArmStep RimProbeArmLower RimProbeArmRoot
RimProbeArmFloor
RimProbeArmExact
RimProbeCutPlanar
RimProbeCutTotal RimProbeCutBound RimProbeCutFactor RimProbeCutUnit RimProbeCutAgree RimProbeCutGoal RimProbeCutSquare RimProbeCutMate RimProbeCutMinimum RimProbeCutOrtho RimProbeCutJoint RimProbeCutPalette RimProbeCutCube RimProbeCutKey RimProbeCutNear RimProbeCutSlice RimProbeCutRead RimProbeCutPositive RimProbeCutThird RimProbeCutForce RimProbeCutMiss RimProbeCutContract RimProbeCutFix RimProbeCutChange RimProbeCutSlide RimProbeCutStuck RimProbeCutSide RimProbeCutTips RimProbeCutCollapse RimProbeCutLoss RimProbeCutOpposite RimProbeCutNames RimProbeCutTurn RimProbeCutControl RimProbeCutReach RimProbeCutPartner RimProbeCutPicked RimProbeCutKernel RimProbeCutHinge RimProbeCutEqual RimProbeCutFull
RimProbeCutBest
RimProbeCutMultiplicity
RimProbeForkReach
RimProbeForkCorner RimProbeForkSplit RimProbeForkOne RimProbeForkRepair RimProbeForkToggle RimProbeForkFree RimProbeForkGap RimProbeForkJoin RimProbeForkHalf RimProbeForkBalance RimProbeForkTilt RimProbeForkTriangle RimProbeForkCancel RimProbeForkPair RimProbeForkParity RimProbeForkSides RimProbeForkPath RimProbeForkReverse RimProbeForkBridge RimProbeForkExact RimProbeWallCount RimProbeWallBest RimProbeWallOne RimProbeWallThree RimProbeWallEntry RimProbeWallSwap RimProbeWallGate RimProbeWallTint RimProbeWallThird RimProbeWallTotal RimProbeWallSum RimProbeWallInner RimProbeWallPower RimProbeWallOther RimProbeWallCenter
RimProbeWallStar
RimProbeWallSigns
RimProbeEvenWall
RimProbeEvenFlag RimProbeEvenError RimProbeEvenTops RimProbeEvenHalf RimProbeEvenSplit RimProbeEvenStable RimProbeEvenCut RimProbeEvenPair RimProbeEvenFinish RimProbeEvenLocal RimProbeEvenPaper RimProbeEvenTwice RimProbeEvenRead RimProbeEvenOdd RimProbeEvenLift RimProbeEvenProbe RimProbeEvenMatch RimProbeEvenTurns RimProbeEvenPerfect RimProbeEvenKeys RimProbeEvenDecode RimProbeEvenPanel RimProbeEvenEuler RimProbeEvenLeaves RimProbeEvenBundles RimProbeEvenOrbit RimProbeEvenTight RimProbeEvenDraw RimProbeEvenAll RimProbeEvenForm RimProbeEvenKernel RimProbeEvenSigns RimProbeEvenZero RimProbeEvenSum RimProbeEvenWallRows RimProbeEvenSizes RimProbeEvenPairs
RimProbeEvenMass
RimProbeEvenTarget
RimProbePipeEdge
RimProbePipeChange RimProbePipeReach RimProbePipeGrow RimProbePipeFlood RimProbePipeLoss RimProbePipePick RimProbePipeSlack RimProbePipeOptimal RimProbePipeBound RimProbePipeDual RimProbePipeNode RimProbePipeFace RimProbePipeSame RimProbePipePulse RimProbePipeSelect RimProbePipeOne RimProbePipeGoal RimProbePipeSum RimProbePipeResidual RimProbePipeDebit RimProbePipeWitness RimProbePipeExtremum RimProbePipeSides RimProbePipeSigns RimProbePipeChangePair RimProbePipeExchange RimProbePipeSwap RimProbePipeOpposite RimProbePipeOneGap RimProbePipePlug RimProbePipeTurn RimProbePipeMark RimProbePipeAcross RimProbePipeCorner RimProbePipeRecord RimProbePipeShort
RimProbePipeCore
RimProbePipeEdgeTest
RimProbeRiseFlow
RimProbeRiseStep RimProbeRiseUp RimProbeRiseHeight RimProbeRiseDrop RimProbeRiseFinish RimProbeRiseLevel RimProbeRiseGradient RimProbeRiseMove RimProbeRiseLink RimProbeRiseDual RimProbeRiseSector RimProbeRiseEdge RimProbeRiseWall RimProbeRisePaint RimProbeRiseReverse RimProbeRisePeriod RimProbeRiseCircle RimProbeRiseArcs RimProbeRiseJoined RimProbeRiseGate RimProbeRiseCount RimProbeRiseParity RimProbeRiseLength RimProbeRiseOrder RimProbeRiseHall RimProbeRiseQuota RimProbeRiseBalance RimProbeRiseRing RimProbeRisePair RimProbeRiseTest RimProbeRiseGoal RimProbeRiseCensus RimProbeRisePivot
RimProbeRisePay
RimProbeRiseScope
RimProbeGridCell
RimProbeGridAssign RimProbeGridCover RimProbeGridTall RimProbeGridLift RimProbeGridMeet RimProbeGridTwo RimProbeGridPigeon RimProbeGridAgree RimProbeGridCommon RimProbeGridExtend RimProbeGridPair RimProbeGridFix RimProbeGridAxis RimProbeGridBound RimProbeGridSpace RimProbeGridSpare RimProbeGridCorner RimProbeGridMeetAll RimProbeGridMatch RimProbeGridAll RimProbeGridFour RimProbeGridMany RimProbeGridOpen RimProbeGridOrder RimProbeGridKey RimProbeGridNode RimProbeGridLock RimProbeGridBoth RimProbeGridChoice RimProbeGridEcho RimProbeGridFill RimProbeGridType RimProbeGridNoThird RimProbeGridVisible RimProbeGridOuter RimProbeGridColour RimProbeGridRim
RimProbeGridName
RimProbeGridCycle
RimProbeWeaveAny
RimProbeWeaveLock RimProbeWeaveKeep RimProbeWeaveJoin RimProbeWeaveAnchor RimProbeWeaveCost RimProbeWeaveChanged RimProbeWeavePaid RimProbeWeaveBudget RimProbeWeaveArcs RimProbeWeaveReach RimProbeWeaveCross RimProbeWeaveGap RimProbeWeaveSlice RimProbeWeaveEnter RimProbeWeaveWalk RimProbeWeaveLink RimProbeWeaveFlat RimProbeWeaveCut RimProbeWeaveSend RimProbeWeaveTrail RimProbeWeaveMap RimProbeWeaveLine RimProbeWeaveWrap RimProbeWeaveAngle RimProbeWeaveGraph RimProbeWeaveDrop RimProbeWeaveSides RimProbeWeaveSites RimProbeWeaveOdd RimProbeWeaveNeed RimProbeWeaveUnion RimProbeWeaveBridge RimProbeWeaveSector RimProbeWeaveStitch RimProbeWeavePatch RimProbeWeaveCount RimProbeWeaveGuard RimProbeWeaveRoute RimProbeWeaveReturn RimProbeWeavePath RimProbeWeaveRing RimProbeWeaveClose RimProbeWeaveLong
RimProbeWeavePlane
RimProbeWeaveGlue
RimProbeApartPick
RimProbeApartBest RimProbeApartMark RimProbeApartMask RimProbeApartTouch RimProbeApartCover RimProbeApartArc RimProbeApartSet RimProbeApartPath RimProbeApartReturn RimProbeApartRead RimProbeApartOdd RimProbeApartShare RimProbeApartPanel RimProbeApartMove RimProbeApartMin RimProbeApartFlow RimProbeApartStep RimProbeApartSpot RimProbeApartWay RimProbeApartStart RimProbeApartExit RimProbeApartClosed RimProbeApartContact RimProbeApartForce RimProbeApartUnion RimProbeApartHall RimProbeApartKeep RimProbeApartWalk RimProbeApartSwitch RimProbeApartClass RimProbeApartClash RimProbeApartShift RimProbeApartSwap RimProbeApartCycle RimProbeApartSense RimProbeApartRing RimProbeApartOne RimProbeApartLock RimProbeApartReal RimProbeApartMap RimProbeApartHole RimProbeApartTest RimProbeApartFail
RimProbeApartReduce
RimProbeApartGoal AuditRoute
""".split()
AXIOMS = {"Quot.sound", "Classical.choice", "propext"}


def ensure(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def call(*args, cwd, capture=False, env=None, data=None):
    p = subprocess.run(
        list(map(str, args)), cwd=cwd, input=data, env=env,
        stdout=subprocess.PIPE if capture else None, check=True,
    )
    return p.stdout


def git(path, *args, data=None):
    return call("git", "-c", "core.longpaths=true", *args, cwd=path,
                capture=True, data=data)


def clone(path, url, rev, bare=False):
    path.mkdir(parents=True, exist_ok=False)
    git(path, "init", "--quiet", *(["--bare"] if bare else []))
    git(path, "remote", "add", "origin", url)
    if bare:
        git(path, "config", "remote.origin.promisor", "true")
        git(path, "config", "remote.origin.partialclonefilter", "blob:none")
    for attempt in range(3):
        try:
            git(path, "fetch", "--quiet", "--no-tags", "--depth=1",
                *(["--filter=blob:none"] if bare else []), "origin", rev)
            break
        except subprocess.CalledProcessError:
            if attempt == 2:
                raise
    if not bare:
        git(path, "-c", "core.autocrlf=false", "checkout", "--quiet", "--detach", rev)
        ensure(git(path, "rev-parse", "HEAD").decode().strip() == rev, path.name)


def export(repo, root, fetch):
    ensure(LOCK["commit"] == SHA and LOCK["upstream"] == URL, "unexpected pin")
    checks = LOCK["sha256"]
    tree = git(repo, "ls-tree", "-r", "-z", SHA)
    entries = {}
    for line in tree.split(b"\0"):
        if line:
            meta, name = line.split(b"\t", 1)
            if name.decode() in checks:
                mode, typ, oid = meta.split()
                ensure(mode in (b"100644", b"100755") and typ == b"blob", name)
                entries[name.decode()] = oid
    ensure(entries.keys() == checks.keys(), "missing source")
    batch = b"".join(oid + b"\n" for oid in entries.values())
    if fetch:
        git(repo, "fetch", "--no-tags", "--quiet", "--recurse-submodules=no",
            "--filter=blob:none", "--stdin", "origin", data=batch)
    raw = git(repo, "cat-file", "--batch", data=batch)
    for name, oid in entries.items():
        header, raw = raw.split(b"\n", 1)
        ident, typ, size = header.split()
        ensure(oid == ident and typ == b"blob", name)
        n = int(size)
        data, raw = raw[:n], raw[n + 1:]
        ensure(hashlib.sha256(data).hexdigest() == checks[name], name)
        p = root / name
        ensure(root in p.resolve().parents and not p.exists(), name)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)


def dependency(root, p):
    rev, url, name = p["rev"], p["url"], p["name"]
    ensure(re.fullmatch(r"[a-zA-Z0-9_.-]+", name) and name not in {".", ".."}, name)
    ensure(re.fullmatch(r"[a-f0-9]{40}", rev), name)
    ensure(url.startswith(("https://github.com/leanprover-community/",
                           "https://github.com/leanprover/")), url)
    clone(root / ".lake" / "packages" / name, url, rev)
    print("dependency", name, rev, flush=True)


def prior_bytes(name):
    # Both historical subprojects use the module name Balance. Only change the
    # older module's file name and its one direct import in this replay directory.
    src = "Balance" if name == "ClockBalance" else name
    data = (HERE.parent / "Lean" / (src + ".lean")).read_bytes()
    if name == "LowerCount":
        assert data.count(b"import Balance") == 1
        data = data.replace(b"import Balance", b"import ClockBalance")
    return data


def prepare(root, repo):
    fetch = repo is None
    if fetch:
        repo = root / ".upstream.git"
        clone(repo, URL, SHA, bare=True)
    export(repo, root, fetch)
    for m in PRIOR:
        name = m + ".lean"
        (root / name).write_bytes(prior_bytes(m))
    for m in ORDER:
        name = m + ".lean"
        shutil.copyfile(HERE / name, root / name)
    packages = json.loads((root / "lake-manifest.json").read_bytes())["packages"]
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(lambda p: dependency(root, p), packages))


def sources(root):
    selected = list((root / "FourColor").rglob("*.lean"))
    ensure(len(selected) == 26, "upstream module count")
    for path, sha in LOCK["sha256"].items():
        ensure(hashlib.sha256((root / path).read_bytes()).hexdigest() == sha, path)
    known = {f.relative_to(root).with_suffix("").as_posix().replace("/", ".")
             for f in selected}
    ensure(set(root.glob("*.lean")) == {root / (m + ".lean") for m in PRIOR + ORDER}, "local modules")
    libs = set()
    for f in selected + [root / (n + ".lean") for n in PRIOR + ORDER]:
        src = f.read_text(encoding="utf-8")
        ensure(not re.search(r"\b(sorry|admit|native_decide|unsafe)\b|(?m:^\s*(?:protected\s+|private\s+)?axiom\s)", src), f.name)
        if f.parent == root:
            ref = prior_bytes(f.stem) if f.stem in PRIOR else (HERE / f.name).read_bytes()
            ensure(f.read_bytes() == ref, f.name)
        for m in re.findall(r"^import\s+([\w.]+)", src, re.M):
            if f.stem in PRIOR:
                ensure(m == "Std" or m in PRIOR[:PRIOR.index(f.stem)], f"{f.name} imports {m}")
            elif m.startswith("Mathlib."):
                libs.add(m)
            else:
                ensure(m in known, f"{f.name} depends on unlisted {m}")
        if f.parent == root:
            known.add(f.stem)
    print("sources verified", len(selected), "+", len(PRIOR), "+", len(ORDER), flush=True)
    return sorted(libs)


def audit(root, output):
    expected = re.findall(r"^#print axioms (\S+)$", (root / "AuditRoute.lean").read_text("utf8"), re.M)
    found = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                       output)
    ensure([n for n, _ in found] == expected and len(expected) == len(set(expected)) > 0,
           "missing or duplicate axiom report")
    used = {a.strip() for _, group in found for a in group.split(",") if a.strip()}
    ensure(used <= AXIOMS, f"unexpected axioms {used - AXIOMS}")
    ensure("solution : Xinghan.Plane.BalanceGoal" in output, "missing premise in final check")
    print("audit", len(found), "declarations", sorted(used))
    print("PASS for the reduction. BalanceGoal remains an explicit premise.")


def build(root, skip_cache):
    libs = sources(root)
    version = call("lean", "--version", cwd=root, capture=True).decode()
    print(version.strip(), flush=True)
    ensure("version 4.35.0-rc2" in version, "Lean version mismatch")
    if not skip_cache:
        call("lake", "exe", "cache", "get", *libs, cwd=root)
    # Local proofs can use Mathlib modules not pulled in by the map frontend.
    call("lake", "build", *libs, *["FourColor." + t for t in ROOTS], cwd=root)
    env = os.environ.copy()
    dep = call("lake", "env", sys.executable, "-c",
               "import os;print(os.environ['LEAN_PATH'])", cwd=root, capture=True).decode().strip()
    env["LEAN_PATH"] = dep + os.pathsep + str(root)
    for name in PRIOR:
        print("checking previous", name, flush=True)
        call("lean", "-j", "2", "--tstack=131072", "-o", name + ".olean",
             name + ".lean", cwd=root, env=env)
    for name in ORDER:
        print("checking", name, flush=True)
        cmd = ["lean", "-j", "2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
               "--tstack=131072", "-o", name + ".olean", name + ".lean"]
        if name != "AuditRoute":
            call(*cmd, cwd=root, env=env)
        else:
            out = subprocess.run(cmd, cwd=root, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (root / "axioms.log").write_bytes(out.stdout)
            text = out.stdout.decode()
            if out.returncode:
                print(text)
                out.check_returncode()
            print(text[text.index("def Xinghan.Plane.SignGoal"):])
            audit(root, text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="a NEW directory outside this source directory")
    parser.add_argument("--source", type=Path, help="optional existing Git clone of the upstream")
    parser.add_argument("--resume", action="store_true", help="reuse a prepared workspace you trust")
    parser.add_argument("--no-cache", action="store_true", help="let Lake build dependencies locally")
    args = parser.parse_args()
    root = args.work.resolve()
    ensure(root != HERE and HERE not in root.parents, "use an external workspace")
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ["PYTHONUTF8"] = "1"
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        os.environ.pop(k, None)
    if not args.resume:
        root.mkdir(parents=True, exist_ok=False)
        prepare(root, args.source.resolve() if args.source else None)
    build(root, args.no_cache)


if __name__ == "__main__":
    main()
