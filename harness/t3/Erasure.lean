import ConLeche.Model.PureChecker
import Lean
/-! The 21 Lean equations that replace the proof-carrying memo walks (STATEMENT_MAP_T3.md, section 1).
For each consumer `f` below, `erased_eq f` takes Lean's unfolding equation `f.eq_def`, replaces every
`resTerm c M s`, `resBool c M s`, `resNat c M s` by `c`, proves the result by rewriting with the Lean theorems
`ConLeche.Expr.resTerm_eq`, `resBool_eq`, `resNat_eq` (ConLeche/Cached/ExprOpsC.lean:128, 1392, 1907) and adds it to the
environment as the theorem `f.eq_erased` (checked by Lean's kernel).  Then the theorem and its axioms are printed.
Run (from the Lean checkout):  lake env lean <repository>/harness/t3/Erasure.lean > docs/check_t3/ERASED_EQUATIONS.txt  (harness/regen_check.sh does it)
`harness/t3/Export.lean` contains the same construction and exports the statements of `f.eq_erased` to HOL. -/
open Lean Meta Elab Command

def resNames : List Name := [``ConLeche.Expr.resTerm, ``ConLeche.Expr.resBool, ``ConLeche.Expr.resNat]

def eraseRes (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun t => do
    let f := t.getAppFn
    if resNames.any f.isConstOf && t.getAppNumArgs ≥ 3 then
      let args := t.getAppArgs
      return .done (mkAppN args[0]! (args.extract 3 args.size))
    else return .continue)

def mkErased (declName : Name) : TermElabM Name := do
  let some eqThm ← getUnfoldEqnFor? declName (nonRec := true) | throwError "no unfolding equation for {declName}"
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

elab "erased_eq " id:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let thm ← liftTermElabM (mkErased n)
  let ci ← getConstInfo thm
  let fmt ← liftTermElabM (ppExpr ci.type)
  let axs ← collectAxioms thm
  IO.println s!"theorem {thm} :\n  {fmt.pretty 110}\n-- axioms: {axs.toList}\n"

erased_eq ConLeche.Expr.mentionsAnyConstC
erased_eq ConLeche.Expr.instLevelParams
erased_eq ConLeche.Cached.constsResolveFC
erased_eq ConLeche.Expr.allLevelParamsDefinedC
erased_eq ConLeche.Expr.substConstAllC
erased_eq ConLeche.Expr.instantiateRevRange
erased_eq ConLeche.Expr.instantiate1C
erased_eq ConLeche.Expr.instantiateListC
erased_eq ConLeche.Expr.wscopedBC
erased_eq ConLeche.Expr.leavesSubC
erased_eq ConLeche.Expr.abstractRangeC
erased_eq ConLeche.Expr.hasLooseBVarInC
erased_eq ConLeche.Expr.hasLooseBVarBC
erased_eq ConLeche.Expr.abstract1C
erased_eq ConLeche.Expr.liftLooseBVarsC
erased_eq ConLeche.Expr.targetAbsC
erased_eq ConLeche.Expr.replaceFVarsC
erased_eq ConLeche.Expr.nestOccC
erased_eq ConLeche.Expr.instantiateLiftC
erased_eq ConLeche.Expr.replaceAppsC
erased_eq ConLeche.Expr.depthC
