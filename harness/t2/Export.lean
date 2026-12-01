import ConLeche.Kernel.Basis
import ConLeche.Kernel.Basis.And
import ConLeche.Kernel.Basis.Builder
import ConLeche.Kernel.Basis.Empty
import ConLeche.Kernel.Basis.Eq
import ConLeche.Kernel.Basis.False
import ConLeche.Kernel.Basis.Names
import ConLeche.Kernel.Basis.Nat
import ConLeche.Kernel.Basis.Quot
import ConLeche.Kernel.CoreDefs
import ConLeche.Kernel.Env
import ConLeche.Kernel.Expr
import ConLeche.Kernel.ExprOps
import ConLeche.Kernel.Inductives.IotaEq
import ConLeche.Kernel.Level
import ConLeche.Kernel.MixHash
import ConLeche.Kernel.Name
import ConLeche.Kernel.NatHash
import ConLeche.Kernel.PropRead
import ConLeche.Kernel.PropWhen
import ConLeche.Model.CtxOkKit
import ConLeche.Model.Currency
import ConLeche.Model.Env.EnvModel
import ConLeche.Model.Env.Laws
import ConLeche.Model.OpenedCtx
import ConLeche.Model.Reading.Levels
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
import ConLeche.Model.Rules.RedSound
import ConLeche.Model.Rules.RedSoundKit
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.UnitSound
import ConLeche.Model.WellDenotedTransport
import ConLeche.Rules.Rel
import ConLeche.Rules.Rigid
import ConLeche.Semantics.BasisOk
import ConLeche.Semantics.DefEqList
import ConLeche.Semantics.DefEqStep
import ConLeche.Semantics.Frame
import ConLeche.Semantics.Interp
import ConLeche.Semantics.Kit
import ConLeche.Semantics.LitParams
import ConLeche.Semantics.LitStep
import ConLeche.Semantics.Sat
import ConLeche.Semantics.Skeleton
import ConLeche.Semantics.Tower.TowerKit
import ConLeche.Semantics.WellDenoted
import ConLeche.SetModel.Ops
import ConLeche.SetModel.Tower
import ConLeche.SetModel.TupleTower
import ConLeche.SetModel.Value
import ConLeche.SetTheory.Basic
import ConLeche.SetTheory.Core
import ConLeche.SetTheory.Derive.Choice
import ConLeche.SetTheory.Derive.Empty
import ConLeche.SetTheory.Derive.Graphs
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
import ConLeche.Verify.Denote
import ConLeche.Verify.Denote.Closed
import ConLeche.Verify.Denote.Depth
import ConLeche.Verify.Denote.ErasedEq
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.Denote.Inst
import ConLeche.Verify.Denote.Lemmas
import ConLeche.Verify.Denote.OpenRevDenote
import ConLeche.Verify.Denote.OpenVars
import ConLeche.Verify.Denote.Pinned
import ConLeche.Verify.Denote.Shift
import ConLeche.Verify.Denote.StrLit
import ConLeche.Verify.Denote.TeleOpen
import ConLeche.Verify.Denote.VClosed
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.EnvPreds
import ConLeche.Verify.EnvWF
import ConLeche.Verify.Inductives.NestedRead
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels
import ConLeche.Verify.InstList
import ConLeche.Verify.InstSpine
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.Leaves
import ConLeche.Verify.Level
import ConLeche.Verify.LooseBVar
import ConLeche.Verify.ProjGuard
import ConLeche.Verify.ProjTele
import ConLeche.Verify.PropRead
import ConLeche.Verify.PropReadInst
import ConLeche.Verify.PropWhen
import ConLeche.Verify.Shift
import ConLeche.Verify.StrLitExpr
import ConLeche.Verify.Subst
import Lean
/-! Export of the trusted closure as S-expressions (JSON), read by harness/t2/gen.py.
usage: run by harness/regen_check.sh, which redirects the fixed /root/con-leche-hol/ paths below to a copy of the repository
reads  /root/con-leche-hol/harness/t2/decls.txt (one Lean name per line), writes /root/con-leche-hol/harness/t2/export.jsonl -/
open Lean Meta Elab Command

namespace CLExport

structure St where
  matchers : NameSet := {}
  beqs : Array (Expr × Expr) := #[]

abbrev M := StateRefT St MetaM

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
      let ej ← match eqn with
        | some e => do let c ← getConstInfo e; pure (← ex c.type)
        | none => pure Json.null
      let vj ← if eqn.isNone then ex dv.value else pure Json.null
      return Json.mkObj (base ++ [("kind", S "def"), ("eqn", ej), ("value", vj),
        ("isInstance", B (← isInstance real))])
  | .thmInfo _ => return Json.mkObj (base ++ [("kind", S "theorem")])
  | .opaqueInfo _ => return Json.mkObj (base ++ [("kind", S "opaque")])
  | _ => return Json.mkObj (base ++ [("kind", S "other")])

end CLExport

open CLExport in
run_cmd do
  let lines ← IO.FS.lines "/root/con-leche-hol/harness/t2/decls.txt"
  let env ← getEnv
  let mut priv : Std.HashMap Name Name := {}
  for (c, _) in env.constants.toList do
    if let some u := privateToUserName? c then priv := priv.insert u c
  let mut out : Array String := #[]
  let mut st : St := {}
  for l in lines do
    if l.trimAscii.isEmpty then continue
    let n := l.trimAscii.toString.toName
    let real := if env.contains n then n else (priv[n]?).getD n
    let (j, st') ← liftTermElabM ((exDecl n real).run st)
    st := st'
    out := out.push j.compress
  -- matchers
  let mut done : NameSet := {}
  let mut todo := st.matchers.toList
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if done.contains m then continue
    done := done.insert m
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
  IO.FS.writeFile "/root/con-leche-hol/harness/t2/export.jsonl" ("\n".intercalate out.toList ++ "\n")
