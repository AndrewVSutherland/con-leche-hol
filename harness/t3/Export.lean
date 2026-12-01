import ConLeche.Cached.CheckerC
import ConLeche.Cached.CoreC
import ConLeche.Cached.Decls
import ConLeche.Cached.ExprNodes
import ConLeche.Cached.ExprOpsC
import ConLeche.Cached.IndBlock
import ConLeche.Cached.IndPass
import ConLeche.Cached.IndPositivity
import ConLeche.Cached.IndRec
import ConLeche.Cached.IndTail
import ConLeche.Cached.IotaReadC
import ConLeche.Cached.Justify
import ConLeche.Cached.Needs
import ConLeche.Cached.ParsedC
import ConLeche.Cached.StateC
import ConLeche.Denotes
import ConLeche.IsModel
import ConLeche.Kernel.Basis
import ConLeche.Kernel.Basis.And
import ConLeche.Kernel.Basis.Builder
import ConLeche.Kernel.Basis.Empty
import ConLeche.Kernel.Basis.Eq
import ConLeche.Kernel.Basis.False
import ConLeche.Kernel.Basis.Names
import ConLeche.Kernel.Basis.Nat
import ConLeche.Kernel.Basis.Quot
import ConLeche.Kernel.Canon
import ConLeche.Kernel.CheckDecl
import ConLeche.Kernel.Checker
import ConLeche.Kernel.CheckerBase
import ConLeche.Kernel.Core
import ConLeche.Kernel.CoreDefs
import ConLeche.Kernel.CoreIO
import ConLeche.Kernel.DeclCheck
import ConLeche.Kernel.Env
import ConLeche.Kernel.Error
import ConLeche.Kernel.Exclusive
import ConLeche.Kernel.Expr
import ConLeche.Kernel.ExprOps
import ConLeche.Kernel.FEnv
import ConLeche.Kernel.Inductives.BlockInstall
import ConLeche.Kernel.Inductives.BlockRec
import ConLeche.Kernel.Inductives.BlockShape
import ConLeche.Kernel.Inductives.BlockTail
import ConLeche.Kernel.Inductives.ClassRead
import ConLeche.Kernel.Inductives.FieldTele
import ConLeche.Kernel.Inductives.GenRec
import ConLeche.Kernel.Inductives.IotaEq
import ConLeche.Kernel.Inductives.IotaRead
import ConLeche.Kernel.Inductives.Positivity
import ConLeche.Kernel.Inductives.RecCheck
import ConLeche.Kernel.Inductives.StreamRecs
import ConLeche.Kernel.Inductives.StructInstall
import ConLeche.Kernel.Inductives.StructParts
import ConLeche.Kernel.Inductives.SumInstall
import ConLeche.Kernel.Inductives.SumParts
import ConLeche.Kernel.Install
import ConLeche.Kernel.Level
import ConLeche.Kernel.MixHash
import ConLeche.Kernel.Name
import ConLeche.Kernel.NatHash
import ConLeche.Kernel.NatOpPinSet
import ConLeche.Kernel.PropRead
import ConLeche.Kernel.PropWhen
import ConLeche.Kernel.PtrDecEq
import ConLeche.Kernel.StdAxioms
import ConLeche.Kernel.TrustAxioms
import ConLeche.Kernel.TrustPins
import ConLeche.Kernel.TypeChecker
import ConLeche.Model.AxiomMem
import ConLeche.Model.AxiomPin
import ConLeche.Model.AxiomReduce
import ConLeche.Model.BasisAtBlock
import ConLeche.Model.BasisBlocks
import ConLeche.Model.BasisCons
import ConLeche.Model.BasisEmpty
import ConLeche.Model.BasisEq
import ConLeche.Model.BasisFalse
import ConLeche.Model.BasisLfp
import ConLeche.Model.BasisQuot
import ConLeche.Model.BasisRename
import ConLeche.Model.BasisStep
import ConLeche.Model.BasisTypeOk
import ConLeche.Model.Capstone
import ConLeche.Model.Claims
import ConLeche.Model.ClaimsIO
import ConLeche.Model.Cover
import ConLeche.Model.CtxOkKit
import ConLeche.Model.CtxOkP
import ConLeche.Model.Currency
import ConLeche.Model.DeclsRun
import ConLeche.Model.Denotes
import ConLeche.Model.DivMod
import ConLeche.Model.DivModCert
import ConLeche.Model.Env.BlockLfp
import ConLeche.Model.Env.BlockLfpMono
import ConLeche.Model.Env.BlockLfpTup
import ConLeche.Model.Env.CanonCrest
import ConLeche.Model.Env.EnvModel
import ConLeche.Model.Env.EnvModelM
import ConLeche.Model.Env.Laws
import ConLeche.Model.Env.LeafInterp
import ConLeche.Model.Env.LfpAcc
import ConLeche.Model.Env.LfpFormer
import ConLeche.Model.Env.LfpHoleOp
import ConLeche.Model.EqTower
import ConLeche.Model.Fold
import ConLeche.Model.Harvest
import ConLeche.Model.IndCons
import ConLeche.Model.IndDomGrade
import ConLeche.Model.IndFrame
import ConLeche.Model.IndOpenRev
import ConLeche.Model.IndPinGrade
import ConLeche.Model.IndPointKit
import ConLeche.Model.IndReduct
import ConLeche.Model.IndStageKit
import ConLeche.Model.IndSubst
import ConLeche.Model.IndTele
import ConLeche.Model.IndTowerRead
import ConLeche.Model.Inductives.BlockAbsRead
import ConLeche.Model.Inductives.BlockAccRun
import ConLeche.Model.Inductives.BlockAccRunCont
import ConLeche.Model.Inductives.BlockAssembly
import ConLeche.Model.Inductives.BlockCaps
import ConLeche.Model.Inductives.BlockCover
import ConLeche.Model.Inductives.BlockCtorFuns
import ConLeche.Model.Inductives.BlockCtorReads
import ConLeche.Model.Inductives.BlockCtorsLoop
import ConLeche.Model.Inductives.BlockData
import ConLeche.Model.Inductives.BlockDatum
import ConLeche.Model.Inductives.BlockDeclRun
import ConLeche.Model.Inductives.BlockGradeRowsRun
import ConLeche.Model.Inductives.BlockHoleFold
import ConLeche.Model.Inductives.BlockHoleGrade
import ConLeche.Model.Inductives.BlockHoleRead
import ConLeche.Model.Inductives.BlockLeafOk
import ConLeche.Model.Inductives.BlockLfpHoles
import ConLeche.Model.Inductives.BlockModel
import ConLeche.Model.Inductives.BlockModelRecords
import ConLeche.Model.Inductives.BlockPosRun
import ConLeche.Model.Inductives.BlockRecAssembly
import ConLeche.Model.Inductives.BlockRecData
import ConLeche.Model.Inductives.BlockRecGraph
import ConLeche.Model.Inductives.BlockRecIdxConv
import ConLeche.Model.Inductives.BlockRecLaw
import ConLeche.Model.Inductives.BlockRecMem
import ConLeche.Model.Inductives.BlockRecOpenerRead
import ConLeche.Model.Inductives.BlockRecPreHpre
import ConLeche.Model.Inductives.BlockRecPreRun
import ConLeche.Model.Inductives.BlockRecRead
import ConLeche.Model.Inductives.BlockRecRule
import ConLeche.Model.Inductives.BlockRecTyShapeRun
import ConLeche.Model.Inductives.BlockRecTyping
import ConLeche.Model.Inductives.BlockRep
import ConLeche.Model.Inductives.BlockRuleFit
import ConLeche.Model.Inductives.BlockRuleGrading
import ConLeche.Model.Inductives.BlockRuleParams
import ConLeche.Model.Inductives.BlockRuleRun
import ConLeche.Model.Inductives.BlockRunFacts
import ConLeche.Model.Inductives.BlockStageCtors
import ConLeche.Model.Inductives.BlockStageFormer
import ConLeche.Model.Inductives.BlockStageRec
import ConLeche.Model.Inductives.BlockStageTables
import ConLeche.Model.Inductives.ClassGenMinor
import ConLeche.Model.Inductives.ClassGenRead
import ConLeche.Model.Inductives.ClassGenStep
import ConLeche.Model.Inductives.ClassGenUniq
import ConLeche.Model.Inductives.ClassRecKit
import ConLeche.Model.Inductives.ContAcc
import ConLeche.Model.Inductives.ContAccFrame
import ConLeche.Model.Inductives.ContAccRel
import ConLeche.Model.Inductives.ContCtor
import ConLeche.Model.Inductives.ContFrame
import ConLeche.Model.Inductives.ContInst
import ConLeche.Model.Inductives.ContInstRule
import ConLeche.Model.Inductives.ContLeaf
import ConLeche.Model.Inductives.ContN2
import ConLeche.Model.Inductives.ContSem
import ConLeche.Model.Inductives.ContSubst
import ConLeche.Model.Inductives.ContWalk
import ConLeche.Model.Inductives.DeclBlock
import ConLeche.Model.Inductives.DeclBlockStep
import ConLeche.Model.Inductives.DeclNative
import ConLeche.Model.Inductives.DeclaredShapes
import ConLeche.Model.Inductives.FamilyRun
import ConLeche.Model.Inductives.FixKit
import ConLeche.Model.Inductives.FormerInEnv
import ConLeche.Model.Inductives.GenCallData
import ConLeche.Model.Inductives.GenCallKit
import ConLeche.Model.Inductives.GenClassNodes
import ConLeche.Model.Inductives.GenClsCall
import ConLeche.Model.Inductives.GenClsData
import ConLeche.Model.Inductives.GenClsFrame
import ConLeche.Model.Inductives.GenClsMinor
import ConLeche.Model.Inductives.GenClsRhs
import ConLeche.Model.Inductives.GenClsRows
import ConLeche.Model.Inductives.GenClsSem
import ConLeche.Model.Inductives.GenFrameTie
import ConLeche.Model.Inductives.GenNodeCalls
import ConLeche.Model.Inductives.GenNodeList
import ConLeche.Model.Inductives.GenOutFacts
import ConLeche.Model.Inductives.GenOutKeyFit
import ConLeche.Model.Inductives.GenRecAssembly
import ConLeche.Model.Inductives.GenRecClasses
import ConLeche.Model.Inductives.GenRecExtra
import ConLeche.Model.Inductives.GenRecFinal
import ConLeche.Model.Inductives.GenRecFit
import ConLeche.Model.Inductives.GenRecFit1
import ConLeche.Model.Inductives.GenRecFit2
import ConLeche.Model.Inductives.GenRecFitBase
import ConLeche.Model.Inductives.GenRecParams
import ConLeche.Model.Inductives.GenRecPins
import ConLeche.Model.Inductives.GenRecPre
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.GenRecRules
import ConLeche.Model.Inductives.GenRecStage
import ConLeche.Model.Inductives.GenRuleFree
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenSynKit
import ConLeche.Model.Inductives.HoleOverride
import ConLeche.Model.Inductives.LfpCover
import ConLeche.Model.Inductives.NestPosAcc
import ConLeche.Model.Inductives.NestPosAccKit
import ConLeche.Model.Inductives.NestPosMono
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Model.Inductives.NestPosRed
import ConLeche.Model.Inductives.NestedRecPins
import ConLeche.Model.Inductives.NestedRecRest
import ConLeche.Model.Inductives.PosDerivAcc
import ConLeche.Model.Inductives.PosDerivMono
import ConLeche.Model.Inductives.PosDerivNodes
import ConLeche.Model.Inductives.PosDerivShape
import ConLeche.Model.Inductives.PosDerivTie
import ConLeche.Model.Inductives.PosFieldLeaf
import ConLeche.Model.Inductives.RunEnv
import ConLeche.Model.Inductives.StreamRecsSem
import ConLeche.Model.Inductives.StreamRecsSwap
import ConLeche.Model.Inductives.StructEntryKit
import ConLeche.Model.Inductives.StructFrameKit
import ConLeche.Model.Inductives.StructRecKit
import ConLeche.Model.Inductives.SumKit
import ConLeche.Model.Inductives.TableInstall
import ConLeche.Model.Inductives.TargetCallAdm
import ConLeche.Model.Inductives.TargetCallCarrier
import ConLeche.Model.Inductives.TargetCallCore
import ConLeche.Model.Inductives.TargetCallEntry
import ConLeche.Model.Inductives.TargetCallEval
import ConLeche.Model.Inductives.TargetCallFrame
import ConLeche.Model.Inductives.TargetCallKid
import ConLeche.Model.Inductives.TargetCallKit
import ConLeche.Model.Inductives.TargetCallLand
import ConLeche.Model.Inductives.TargetCallMaj
import ConLeche.Model.Inductives.TargetCallPatch
import ConLeche.Model.Inductives.TargetCallRead
import ConLeche.Model.Inductives.TargetCallTie
import ConLeche.Model.Inductives.TargetCallWalk
import ConLeche.Model.Inductives.TargetClass
import ConLeche.Model.Inductives.TargetClassRows
import ConLeche.Model.Inductives.TargetClasses
import ConLeche.Model.Inductives.TargetDefeqTie
import ConLeche.Model.Inductives.TargetFrame
import ConLeche.Model.Inductives.TargetGraph
import ConLeche.Model.Inductives.TargetIhData
import ConLeche.Model.Inductives.TargetIhSlot
import ConLeche.Model.Inductives.TargetNestKit
import ConLeche.Model.Inductives.TargetNodeAdm
import ConLeche.Model.Inductives.TargetNodeCalls
import ConLeche.Model.Inductives.TargetNodeCover
import ConLeche.Model.Inductives.TargetNodeDyn
import ConLeche.Model.Inductives.TargetNodeDynOf
import ConLeche.Model.Inductives.TargetNodeList
import ConLeche.Model.Inductives.TargetNodePres
import ConLeche.Model.Inductives.TargetNodeRb
import ConLeche.Model.Inductives.TargetNodeRead
import ConLeche.Model.Inductives.TargetNodeSem
import ConLeche.Model.Inductives.TargetNodeTie
import ConLeche.Model.Inductives.TargetOutChain
import ConLeche.Model.Inductives.TargetOutIdx
import ConLeche.Model.Inductives.TargetOutRow
import ConLeche.Model.Inductives.TargetOutRows
import ConLeche.Model.Inductives.TargetOutSat
import ConLeche.Model.Inductives.TargetRecRead
import ConLeche.Model.Inductives.TargetResidue
import ConLeche.Model.Inductives.TargetRuleData
import ConLeche.Model.Inductives.TypeStep
import ConLeche.Model.Install
import ConLeche.Model.IotaReadSem
import ConLeche.Model.IsModelBridge
import ConLeche.Model.Levels
import ConLeche.Model.NatEqs
import ConLeche.Model.NatSem
import ConLeche.Model.NatStep
import ConLeche.Model.NatWf
import ConLeche.Model.OfEnvModelM
import ConLeche.Model.OpenedCtx
import ConLeche.Model.PureChecker
import ConLeche.Model.Reading.Levels
import ConLeche.Model.Reading.LpDefF
import ConLeche.Model.Reading.SubstFvars
import ConLeche.Model.RecRulesCons
import ConLeche.Model.ReduceOps
import ConLeche.Model.RuleEqsSound
import ConLeche.Model.Rules.CertsSound
import ConLeche.Model.Rules.DefEqSound
import ConLeche.Model.Rules.DefEqSoundKit
import ConLeche.Model.Rules.EtaSoundKit
import ConLeche.Model.Rules.FormerSound
import ConLeche.Model.Rules.GuardSound
import ConLeche.Model.Rules.IORel
import ConLeche.Model.Rules.InferSound
import ConLeche.Model.Rules.InferSoundKit
import ConLeche.Model.Rules.Inputs
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.IotaSoundKit
import ConLeche.Model.Rules.Motive
import ConLeche.Model.Rules.ProofFastSound
import ConLeche.Model.Rules.Recompose
import ConLeche.Model.Rules.RedSound
import ConLeche.Model.Rules.RedSoundKit
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.UnitSound
import ConLeche.Model.Swap
import ConLeche.Model.Tiers
import ConLeche.Model.WellDenotedTransport
import ConLeche.PinGen.Certs
import ConLeche.Rules.Derived
import ConLeche.Rules.Rel
import ConLeche.Rules.Rigid
import ConLeche.Semantics.BasisOk
import ConLeche.Semantics.BasisRules
import ConLeche.Semantics.BasisType
import ConLeche.Semantics.Bridge.Decl
import ConLeche.Semantics.Bridge.DeclRun
import ConLeche.Semantics.Bridge.Sound
import ConLeche.Semantics.Decl
import ConLeche.Semantics.DeclRun
import ConLeche.Semantics.DeclWF
import ConLeche.Semantics.DefEqList
import ConLeche.Semantics.DefEqStep
import ConLeche.Semantics.DivModEval
import ConLeche.Semantics.EnvFacts
import ConLeche.Semantics.EqTower
import ConLeche.Semantics.Frame
import ConLeche.Semantics.Hoist
import ConLeche.Semantics.IndBlockFacts
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Semantics.Inductives.DeclBlockWF
import ConLeche.Semantics.Inductives.FieldsEqOn
import ConLeche.Semantics.Inductives.HoleAcc
import ConLeche.Semantics.Inductives.HoleMono
import ConLeche.Semantics.Inductives.TeleAcc
import ConLeche.Semantics.Interp
import ConLeche.Semantics.Kit
import ConLeche.Semantics.LitParams
import ConLeche.Semantics.LitStep
import ConLeche.Semantics.NatFrag
import ConLeche.Semantics.NoBVar
import ConLeche.Semantics.Sat
import ConLeche.Semantics.Skeleton
import ConLeche.Semantics.SubstAV
import ConLeche.Semantics.Tower.BlockRecTower
import ConLeche.Semantics.Tower.BlockTower
import ConLeche.Semantics.Tower.FixTower
import ConLeche.Semantics.Tower.SumTower
import ConLeche.Semantics.Tower.TowerKit
import ConLeche.Semantics.WellDenoted
import ConLeche.SetModel.Access
import ConLeche.SetModel.GraphRec
import ConLeche.SetModel.HoleClose
import ConLeche.SetModel.Iter
import ConLeche.SetModel.NestRec
import ConLeche.SetModel.NestRecCls
import ConLeche.SetModel.Ops
import ConLeche.SetModel.TaggedSum
import ConLeche.SetModel.Tower
import ConLeche.SetModel.TupleTower
import ConLeche.SetModel.UnionRec
import ConLeche.SetModel.Value
import ConLeche.SetTheory.Basic
import ConLeche.SetTheory.Core
import ConLeche.SetTheory.Derive.Choice
import ConLeche.SetTheory.Derive.Empty
import ConLeche.SetTheory.Derive.Graphs
import ConLeche.SetTheory.Derive.Lfp
import ConLeche.SetTheory.Derive.LfpFam
import ConLeche.SetTheory.Derive.LfpTuple
import ConLeche.SetTheory.Derive.Natrec
import ConLeche.SetTheory.Derive.Omega
import ConLeche.SetTheory.Derive.Pair
import ConLeche.SetTheory.Derive.Pt
import ConLeche.SetTheory.Derive.Quot
import ConLeche.SetTheory.Derive.Sep
import ConLeche.SetTheory.Derive.Sigma
import ConLeche.SetTheory.Derive.Tg
import ConLeche.SetTheory.Derive.TypeU
import ConLeche.SetTheory.Derive.Univ
import ConLeche.SetTheory.Derive.Universe
import ConLeche.Term.Const
import ConLeche.Term.Subst
import ConLeche.Term.Syntax
import ConLeche.Verify.Abstract
import ConLeche.Verify.AbstractRange
import ConLeche.Verify.BasisBlock
import ConLeche.Verify.BetaSpine
import ConLeche.Verify.BinderLoop
import ConLeche.Verify.BridgeDecl
import ConLeche.Verify.BridgeWfImp
import ConLeche.Verify.Cached.BinderLoopC
import ConLeche.Verify.Cached.BlockOverlay
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Verify.Cached.BlockRunC
import ConLeche.Verify.Cached.BridgeC
import ConLeche.Verify.Cached.BridgeCS1
import ConLeche.Verify.Cached.BridgeCS3
import ConLeche.Verify.Cached.BridgeCS4
import ConLeche.Verify.Cached.BridgeCSDecl
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.Cached.DiscC1
import ConLeche.Verify.Cached.DiscC2
import ConLeche.Verify.Cached.DiscC3
import ConLeche.Verify.Cached.DiscC4
import ConLeche.Verify.Cached.DiscC5
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Cached.Grind
import ConLeche.Verify.Cached.GuardsC
import ConLeche.Verify.Cached.IndBlockC
import ConLeche.Verify.Cached.IndPositivityC
import ConLeche.Verify.Cached.IndRecC
import ConLeche.Verify.Cached.IndTailC
import ConLeche.Verify.Cached.IndWalksC
import ConLeche.Verify.Cached.IotaReadC
import ConLeche.Verify.Cached.KnotC
import ConLeche.Verify.Cached.KnotCongr
import ConLeche.Verify.Cached.MainC
import ConLeche.Verify.Cached.NestPosC
import ConLeche.Verify.Cached.OpsC
import ConLeche.Verify.Cached.PinOverlay
import ConLeche.Verify.Cached.PinsC
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Cached.SimC
import ConLeche.Verify.Cached.SimCEff
import ConLeche.Verify.Cached.SimCS
import ConLeche.Verify.Cached.TargetRecC
import ConLeche.Verify.Cached.WalkersC
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Close
import ConLeche.Verify.Deep
import ConLeche.Verify.Denote
import ConLeche.Verify.Denote.AcvalCongr
import ConLeche.Verify.Denote.Closed
import ConLeche.Verify.Denote.ConstsBound
import ConLeche.Verify.Denote.Depth
import ConLeche.Verify.Denote.EnvExt
import ConLeche.Verify.Denote.EnvExtend
import ConLeche.Verify.Denote.ErasedEq
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.Denote.Inst
import ConLeche.Verify.Denote.Install
import ConLeche.Verify.Denote.Lemmas
import ConLeche.Verify.Denote.OpenRevDenote
import ConLeche.Verify.Denote.OpenVars
import ConLeche.Verify.Denote.Pinned
import ConLeche.Verify.Denote.Shift
import ConLeche.Verify.Denote.StrLit
import ConLeche.Verify.Denote.SubstConst
import ConLeche.Verify.Denote.TeleOpen
import ConLeche.Verify.Denote.VClosed
import ConLeche.Verify.DivModInv
import ConLeche.Verify.Driver.Copies
import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.EnvBound
import ConLeche.Verify.EnvExt
import ConLeche.Verify.EnvExt.Reads
import ConLeche.Verify.EnvExt.Rel
import ConLeche.Verify.EnvExt.Whnf
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.EnvPreds
import ConLeche.Verify.EnvWF
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.Extend.Recs
import ConLeche.Verify.Extend.RecsTy
import ConLeche.Verify.Extend.Sibs
import ConLeche.Verify.Fueled
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.BlockRecRun
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.ClassGenMinorSyn
import ConLeche.Verify.Inductives.ClassGenScope
import ConLeche.Verify.Inductives.ClassGenSyntax
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.Inductives.DirectGen
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.GenDepth
import ConLeche.Verify.Inductives.GenK53Rename
import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.HoleBack
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.IotaRead
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.NestedRead
import ConLeche.Verify.Inductives.NfMemberFree
import ConLeche.Verify.Inductives.PosAnn
import ConLeche.Verify.Inductives.PosDeriv
import ConLeche.Verify.Inductives.PosDerivFun
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.PosNodes
import ConLeche.Verify.Inductives.PositivityInv
import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Inductives.RecCheckScope
import ConLeche.Verify.Inductives.RecStage
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.Inductives.StreamRecsInv
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.Inductives.UniformOcc
import ConLeche.Verify.InferIOLeaves
import ConLeche.Verify.InferIOLemmas
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels
import ConLeche.Verify.InstList
import ConLeche.Verify.InstSpine
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Knot
import ConLeche.Verify.Leaves
import ConLeche.Verify.Level
import ConLeche.Verify.LooseBVar
import ConLeche.Verify.Mono
import ConLeche.Verify.NatOpFrag
import ConLeche.Verify.OfReducePin
import ConLeche.Verify.PairM
import ConLeche.Verify.PinRen
import ConLeche.Verify.ProjGuard
import ConLeche.Verify.ProjTele
import ConLeche.Verify.PropRead
import ConLeche.Verify.PropReadInst
import ConLeche.Verify.PropWhen
import ConLeche.Verify.ReducePinInv
import ConLeche.Verify.Resolves
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.Rules.Certs
import ConLeche.Verify.Rules.DefEqBridge
import ConLeche.Verify.Rules.DefEqStepInv
import ConLeche.Verify.Rules.Defs
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.Rules.RedBridge
import ConLeche.Verify.Rules.Refine
import ConLeche.Verify.Shift
import ConLeche.Verify.StdAxiomPin
import ConLeche.Verify.StrLitExpr
import ConLeche.Verify.Subst
import ConLeche.Verify.SubstFvars
import Lean
/-! Export of the trusted closure as S-expressions (JSON), read by harness/t2/gen.py.
usage: run by harness/regen_check.sh, which redirects the fixed /root/con-leche-hol/ paths below to a copy of the repository
computes the closure of the roots in /root/con-leche-hol/harness/t3/roots.txt, writes /root/con-leche-hol/harness/t3/export.jsonl -/
open Lean Meta Elab Command

namespace CLExport

structure St where
  matchers : NameSet := {}
  beqs : Array (Expr × Expr) := #[]
  consts : NameSet := {}

abbrev M := StateRefT St TermElabM

def uname (n : Name) : String := ((privateToUserName? n).getD n).toString (escape := false)

def binfo : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

def J (xs : Array Json) : Json := Json.arr xs
def S (s : String) : Json := Json.str s
def B (b : Bool) : Json := Json.bool b
def N (n : Nat) : Json := Json.num n

partial def ex (e : Expr) : M Json := do
  match e with
  | .mdata _ b => ex b
  | .const n _ => do
      if (← getMatcherInfo? n).isSome then modify fun s => { s with matchers := s.matchers.insert n }
      modify fun s => { s with consts := s.consts.insert n }
      return J #[S "c", S (uname n)]
  | .app .. => do
      let f := e.getAppFn
      let args := e.getAppArgs
      if f.isConstOf ``BEq.beq && args.size ≥ 2 && !args[0]!.hasLooseBVars && !args[1]!.hasLooseBVars
          && !args[0]!.hasFVar && !args[1]!.hasFVar then
        modify fun s => if s.beqs.any (fun p => p.1 == args[0]! && p.2 == args[1]!) then s
          else { s with beqs := s.beqs.push (args[0]!, args[1]!) }
      return J (#[S "a", ← ex f] ++ (← args.mapM ex))
  | .fvar id => do
      let d ← id.getDecl
      return J #[S "v", S (toString id.name), S (d.userName.toString (escape := false))]
  | .lam n t b bi => do
      let tj ← ex t
      let isP ← isProp t
      withLocalDecl n bi t fun x => do
        let bj ← ex (b.instantiate1 x)
        return J #[S "lam", S (toString x.fvarId!.name), S (n.toString (escape := false)), tj, bj, S (binfo bi), B isP]
  | .forallE n t b bi => do
      let tj ← ex t
      let isP ← isProp t
      let dep := b.hasLooseBVars
      withLocalDecl n bi t fun x => do
        let bj ← ex (b.instantiate1 x)
        return J #[S "pi", S (toString x.fvarId!.name), S (n.toString (escape := false)), tj, bj, S (binfo bi), B isP, B dep]
  | .letE n t v b _ => do
      let tj ← ex t
      let vj ← ex v
      withLetDecl n t v fun x => do
        let bj ← ex (b.instantiate1 x)
        return J #[S "let", S (toString x.fvarId!.name), S (n.toString (escape := false)), tj, vj, bj]
  | .lit (.natVal n) => return J #[S "nat", S (toString n)]
  | .lit (.strVal s) => return J #[S "str", S s]
  | .proj s i b => return J #[S "proj", S (uname s), N i, ← ex b]
  | .sort l => return J #[S "sort", S (if l.isZero then "Prop" else "Type")]
  | .bvar i => return J #[S "bvar", N i]
  | .mvar _ => return J #[S "mvar"]

/-- kind of each leading binder of a constant's type -/
def paramKinds (type : Expr) : MetaM (Array Json) :=
  forallTelescope type fun xs _ => xs.mapM fun x => do
    let d ← x.fvarId!.getDecl
    let t ← instantiateMVars d.type
    let k ← do
      if (← (do let tt ← whnf t; forallTelescope tt fun _ r => pure (r.isSort && !r.isProp))) then pure "type"
      else if d.binderInfo == .instImplicit then pure ("inst:" ++ uname t.getAppFn.constName!)
      else if (← isProp t) then pure "proof"
      else pure "val"
    return Json.mkObj [("name", S (d.userName.toString (escape := false))), ("bi", S (binfo d.binderInfo)), ("kind", S k)]

/-- The consumers of the proof-carrying memo walks: `resX {c} {M} (s : Squash ({r // r = c} × M)) = c` (`resX_eq`). -/
def resNames : List Name := [``ConLeche.Expr.resTerm, ``ConLeche.Expr.resBool, ``ConLeche.Expr.resNat]

def mentionsRes (e : Expr) : Bool := (e.find? fun t => resNames.any t.isConstOf).isSome

/-- `resX c M s rest…` ↦ `c rest…`, everywhere. -/
def eraseRes (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun t => do
    let f := t.getAppFn
    if resNames.any f.isConstOf && t.getAppNumArgs ≥ 3 then
      let args := t.getAppArgs
      return .done (mkAppN args[0]! (args.extract 3 args.size))
    else return .continue)

/-- For a definition whose unfolding equation mentions `resX`: state the equation with every `resX c M s` replaced by `c`,
prove it from `f.eq_def` by rewriting with `resTerm_eq`, `resBool_eq`, `resNat_eq`, and add it to the environment
(kernel-checked) as `f.eq_erased`.  Returns the new theorem's name. -/
def mkErased (declName eqThm : Name) : TermElabM Name := do
  let ci ← getConstInfo eqThm
  let lvls := ci.levelParams.map mkLevelParam
  let name := declName ++ `eq_erased
  let (ty, val) ← forallTelescope ci.type fun xs body => do
    let some (_, lhs, rhs) := body.eq? | throwError "not an equation: {eqThm}"
    let rhs' ← eraseRes rhs
    let mvar ← mkFreshExprMVar (← mkEq rhs rhs')
    let stx ← `(tactic| (simp only [ConLeche.Expr.resTerm_eq, ConLeche.Expr.resBool_eq, ConLeche.Expr.resNat_eq]))
    Lean.Elab.Term.runTactic mvar.mvarId! stx .term
    let pf ← instantiateMVars mvar
    let val ← mkLambdaFVars xs (← mkEqTrans (mkAppN (mkConst eqThm lvls) xs) pf)
    let ty ← mkForallFVars xs (← mkEq lhs rhs')
    pure (ty, val)
  addDecl (.thmDecl { name := name, levelParams := ci.levelParams, type := ty, value := (← instantiateMVars val) })
  return name

def exDecl (n : Name) (real : Name) : M Json := do
  let env ← getEnv
  let some ci := env.find? real | throwError "not found {n}"
  let tj ← ex ci.type
  let pk ← paramKinds ci.type
  let base := [("name", Json.str (uname n)), ("type", tj), ("params", J pk)]
  match ci with
  | .inductInfo iv => do
      let ctors ← iv.ctors.toArray.mapM fun c => do
        let cv ← getConstInfo c
        return Json.mkObj [("name", S (uname c)), ("type", ← ex cv.type), ("params", J (← paramKinds cv.type))]
      let (fields, projs) := match getStructureInfo? env real with
        | some si => (si.fieldNames.map (fun f => Json.str (f.toString (escape := false))),
                      si.fieldNames.map (fun f => Json.str (uname (real ++ f))))
        | none => (#[], #[])
      let isP ← forallTelescope ci.type fun _ r => pure (r.isSort && r.sortLevel!.isZero)
      return Json.mkObj (base ++ [("kind", S "inductive"), ("numParams", N iv.numParams), ("numIndices", N iv.numIndices),
        ("all", J (iv.all.toArray.map (fun a => Json.str (uname a)))), ("ctors", J ctors),
        ("isStructure", B (isStructure env real)), ("isClass", B (isClass env real)), ("fields", J fields), ("projs", J projs),
        ("isProp", B isP)])
  | .defnInfo dv => do
      let eqn ← try getUnfoldEqnFor? real (nonRec := true) catch _ => pure none
      let mut erased := false
      let ej ← match eqn with
        | some e => do
            let c ← getConstInfo e
            if mentionsRes c.type then
              let e' ← (mkErased real e : TermElabM Name)
              erased := true
              pure (← ex (← getConstInfo e').type)
            else pure (← ex c.type)
        | none => pure Json.null
      let vj ← if eqn.isNone then ex dv.value else pure Json.null
      return Json.mkObj (base ++ [("kind", S "def"), ("eqn", ej), ("value", vj),
        ("isInstance", B (← isInstance real)), ("erased", B erased)])
  | .thmInfo _ => return Json.mkObj (base ++ [("kind", S "theorem")])
  | .opaqueInfo _ => return Json.mkObj (base ++ [("kind", S "opaque")])
  | _ => return Json.mkObj (base ++ [("kind", S "other")])

end CLExport

open CLExport in
run_cmd do
  let lines ← IO.FS.lines "/root/con-leche-hol/harness/t3/roots.txt"
  let env ← getEnv
  let mut out : Array String := #[]
  let mut st : St := {}
  let mut todo : List Name := lines.toList.filter (fun l => !l.trimAscii.isEmpty) |>.map (fun l => l.trimAscii.toString.toName)
  let mut done : NameSet := {}
  let mut thmrefs : NameSet := {}
  let roots := todo
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | continue
    let some mi := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[mi.toNat]!
    if !(`ConLeche).isPrefixOf mod then continue
    if (← liftTermElabM (getMatcherInfo? n)).isSome then continue
    match ci with
    | .ctorInfo v => todo := v.induct :: todo; continue
    | .recInfo _ => out := out.push (Json.mkObj [("recursor", Json.str (uname n))]).compress; continue
    | .thmInfo _ => if !roots.contains n then thmrefs := thmrefs.insert n; continue
    | _ => pure ()
    if isAuxRecursor env n || isNoConfusion env n then continue
    if let some pi := env.getProjectionFnInfo? n then
      if let some (.ctorInfo cv) := env.find? pi.ctorName then todo := cv.induct :: todo; continue
    let (j, st') ← liftTermElabM ((exDecl n n).run { st with consts := {} })
    st := st'
    out := out.push j.compress
    for c in st.consts.toList do
      if !done.contains c then todo := c :: todo
  for t in thmrefs.toList do
    out := out.push (Json.mkObj [("thmref", Json.str (uname t))]).compress
  -- matchers
  let mut mdone : NameSet := {}
  todo := st.matchers.toList
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if mdone.contains m then continue
    mdone := mdone.insert m
    let (j, st') ← liftTermElabM (do
      let some info ← getMatcherInfo? m | throwError "no matcher"
      let ci ← getConstInfo m
      let tj ← (ex ci.type).run st
      pure (Json.mkObj [("matcher", Json.str (uname m)), ("type", tj.1), ("numParams", N info.numParams),
        ("numDiscrs", N info.numDiscrs), ("altNumParams", J (info.altNumParams.map N))], tj.2))
    st := st'
    out := out.push j.compress
  -- LawfulBEq obligations for every closed `BEq.beq α inst` seen
  let mut i := 0
  for (a, inst) in st.beqs do
    let r ← liftTermElabM do
      let ty ← mkAppM ``LawfulBEq #[a]
      let ty := mkAppN ty.getAppFn #[a, inst]
      let ok ← try let _ ← synthInstance ty; pure true catch _ => pure false
      pure (Json.mkObj [("beq", Json.str (toString (← ppExpr a))), ("inst", Json.str (toString (← ppExpr inst))), ("lawful", B ok)])
    out := out.push r.compress
    i := i + 1
  IO.FS.writeFile "/root/con-leche-hol/harness/t3/export.jsonl" ("\n".intercalate out.toList ++ "\n")
