Theory FragT_Rules
Ancestors list arithmetic option pair Frag_Prelude FragT_Env

(* Lean: Fragment.Red  whitepaper/Fragment/Rules.lean:58-527; Fragment.DefEq  whitepaper/Fragment/Rules.lean:529-668; Fragment.DefEqLams  whitepaper/Fragment/Rules.lean:670-714; Fragment.DefEqIn  whitepaper/Fragment/Rules.lean:716-737; Fragment.Infer  whitepaper/Fragment/Rules.lean:739-796 *)
Inductive Red:
[Red_refl:]
  (!(Gamma : Expr list) (e : Expr).
     Red lo env Gamma e e)
[Red_trans:]
  (!(Gamma : Expr list) (e1 : Expr) (e2 : Expr) (e3 : Expr).
     Red lo env Gamma e1 e2 /\
     Red lo env Gamma e2 e3
     ==>
     Red lo env Gamma e1 e3)
[Red_appFn:]
  (!(Gamma : Expr list) (f : Expr) (f' : Expr) (a : Expr).
     Red lo env Gamma f f'
     ==>
     Red lo env Gamma (Expr_app f a) (Expr_app f' a))
[Red_beta:]
  (!(Gamma : Expr list) (A : Expr) (b : Expr) (a : Expr).
     Red lo env Gamma (Expr_app (Expr_lam A b) a) (Expr_inst b a 0))
[Red_zeta:]
  (!(Gamma : Expr list) (TT : Expr) (v : Expr) (b : Expr).
     Red lo env Gamma (Expr_letE TT v b) (Expr_inst b v 0))
[Red_delta:]
  (!(Gamma : Expr list) (c : Name) (ls : Level list) (ci : ConstInfo) (v : Expr).
     Env_findQ env c = SOME ci /\
     ConstInfo_valueQ ci = SOME v /\
     LENGTH ls = LENGTH ci.lparams
     ==>
     Red lo env Gamma (Expr_const c ls) (Expr_instL ci.lparams ls v))
[Red_iota:]
  (!(Gamma : Expr list) (c : Name) (us : Level list) (ci : ConstInfo) (numParams : num)
    (numMotives : num) (numMinors : num) (numIndices : num) (rules : RecRule list)
    (args : Expr list) (major : Expr) (cj : Name) (usj : Level list) (cij : ConstInfo)
    (margs : Expr list) (rl : RecRule) (dM : Expr) (bM : Expr) (tM : Expr) (doms' : Expr list)
    (tys' : Expr list) (residual : Expr) (II : Name) (lsI : Level list) (rps : Expr list)
    (ridx : Expr list).
     Env_findQ env c = SOME ci /\
     ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules /\
     LENGTH us = LENGTH ci.lparams /\
     LENGTH args = numParams + numMotives + numMinors + numIndices + 1 /\
     Expr_hasPis ci.type (numParams + numMotives + numMinors + numIndices + 1) /\
     Red lo env Gamma (List_getD args (numParams + numMotives + numMinors + numIndices) (Expr_bvar 0)) major /\
     major = Expr_mkAppN (Expr_const cj usj) margs /\
     MEM rl rules /\
     rl.ctor = cj /\
     rl.inst = NONE /\
     Env_findQ env cj = SOME cij /\
     LENGTH usj = LENGTH cij.lparams /\
     LENGTH margs = numParams + rl.nfields /\
     Expr_hasPis cij.type (numParams + rl.nfields) /\
     Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE (numParams + numMotives + numMinors + numIndices) args) = SOME (Expr_pi dM bM) /\
     Infer lo env Gamma major tM /\
     DefEq lo env Gamma tM dM /\
     Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' /\
     LENGTH tys' = LENGTH doms' /\
     (!p. MEM p (ZIP (margs, tys')) ==> Infer lo env Gamma (FST p) (SND p)) /\
     (!p. MEM p (ZIP (tys', doms')) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Level_eqList lo usj (DROP (LENGTH us - LENGTH usj) us) /\
     (!p. MEM p (ZIP (TAKE numParams margs, TAKE numParams args)) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual /\
     residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) /\
     LENGTH rps = numParams /\
     (!p. MEM p (ZIP (ridx, DROP (numParams + numMotives + numMinors) (TAKE (numParams + numMotives + numMinors + numIndices) args))) ==> DefEq lo env Gamma (FST p) (SND p))
     ==>
     Red lo env Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE (numParams + numMotives + numMinors) args ++ DROP numParams margs)))
[Red_iotaProp:]
  (!(Gamma : Expr list) (c : Name) (us : Level list) (ci : ConstInfo) (numParams : num)
    (numMotives : num) (numMinors : num) (numIndices : num) (rules : RecRule list)
    (args : Expr list) (major : Expr) (cj : Name) (usj : Level list) (cij : ConstInfo)
    (margs : Expr list) (rl : RecRule) (dM : Expr) (bM : Expr) (doms' : Expr list)
    (tys' : Expr list) (residual : Expr) (II : Name) (lsI : Level list) (rps : Expr list)
    (ridx : Expr list) (Ii : ConstInfo) (u : Level).
     Env_findQ env c = SOME ci /\
     ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules /\
     LENGTH us = LENGTH ci.lparams /\
     LENGTH args = numParams + numMotives + numMinors + numIndices + 1 /\
     Expr_hasPis ci.type (numParams + numMotives + numMinors + numIndices + 1) /\
     Red lo env Gamma (List_getD args (numParams + numMotives + numMinors + numIndices) (Expr_bvar 0)) major /\
     major = Expr_mkAppN (Expr_const cj usj) margs /\
     MEM rl rules /\
     rl.ctor = cj /\
     rl.inst = NONE /\
     Env_findQ env cj = SOME cij /\
     LENGTH usj = LENGTH cij.lparams /\
     LENGTH margs = numParams + rl.nfields /\
     Expr_hasPis cij.type (numParams + rl.nfields) /\
     Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE (numParams + numMotives + numMinors + numIndices) args) = SOME (Expr_pi dM bM) /\
     Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' /\
     LENGTH tys' = LENGTH doms' /\
     (!p. MEM p (ZIP (margs, tys')) ==> Infer lo env Gamma (FST p) (SND p)) /\
     (!p. MEM p (ZIP (tys', doms')) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Level_eqList lo usj (DROP (LENGTH us - LENGTH usj) us) /\
     (!p. MEM p (ZIP (TAKE numParams margs, TAKE numParams args)) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual /\
     residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) /\
     LENGTH rps = numParams /\
     (!p. MEM p (ZIP (ridx, DROP (numParams + numMotives + numMinors) (TAKE (numParams + numMotives + numMinors + numIndices) args))) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Env_findQ env II = SOME Ii /\
     LENGTH lsI = LENGTH Ii.lparams /\
     Expr_hasPis Ii.type (LENGTH (rps ++ ridx)) /\
     Expr_piResidual (Expr_instL Ii.lparams lsI Ii.type) (rps ++ ridx) = SOME (Expr_sort u) /\
     lo.eq u Level_zero
     ==>
     Red lo env Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE (numParams + numMotives + numMinors) args ++ DROP numParams margs)))
[Red_iotaNested:]
  (!(Gamma : Expr list) (c : Name) (us : Level list) (ci : ConstInfo) (numParams : num)
    (numMotives : num) (numMinors : num) (numIndices : num) (rules : RecRule list)
    (args : Expr list) (major : Expr) (cj : Name) (usj : Level list) (cij : ConstInfo) (I' : Name)
    (nPc : num) (nfj : num) (margs : Expr list) (rl : RecRule) (lvs : Level list)
    (pinst : Expr list) (dM : Expr) (bM : Expr) (tM : Expr) (doms' : Expr list) (tys' : Expr list)
    (residual : Expr) (II : Name) (lsI : Level list) (rps : Expr list) (ridx : Expr list).
     Env_findQ env c = SOME ci /\
     ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules /\
     LENGTH us = LENGTH ci.lparams /\
     LENGTH args = numParams + numMotives + numMinors + numIndices + 1 /\
     Expr_hasPis ci.type (numParams + numMotives + numMinors + numIndices + 1) /\
     Red lo env Gamma (List_getD args (numParams + numMotives + numMinors + numIndices) (Expr_bvar 0)) major /\
     major = Expr_mkAppN (Expr_const cj usj) margs /\
     MEM rl rules /\
     rl.ctor = cj /\
     rl.inst = SOME (lvs, pinst) /\
     Env_findQ env cj = SOME cij /\
     cij.kind = ConstKind_ctor I' nPc nfj /\
     LENGTH usj = LENGTH cij.lparams /\
     LENGTH margs = nPc + rl.nfields /\
     Expr_hasPis cij.type (nPc + rl.nfields) /\
     Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE (numParams + numMotives + numMinors + numIndices) args) = SOME (Expr_pi dM bM) /\
     Infer lo env Gamma major tM /\
     DefEq lo env Gamma tM dM /\
     Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' /\
     LENGTH tys' = LENGTH doms' /\
     (!p. MEM p (ZIP (margs, tys')) ==> Infer lo env Gamma (FST p) (SND p)) /\
     (!p. MEM p (ZIP (tys', doms')) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Level_eqList lo usj (MAP (Level_subst ci.lparams us) lvs) /\
     LENGTH pinst = nPc /\
     (!p. MEM p (ZIP (TAKE nPc margs, MAP (\e. Expr_instChain (Expr_instL ci.lparams us e) (TAKE numParams args)) pinst)) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual /\
     residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) /\
     LENGTH rps = nPc /\
     (!p. MEM p (ZIP (ridx, DROP (numParams + numMotives + numMinors) (TAKE (numParams + numMotives + numMinors + numIndices) args))) ==> DefEq lo env Gamma (FST p) (SND p))
     ==>
     Red lo env Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE (numParams + numMotives + numMinors) args ++ DROP nPc margs)))
[Red_iotaSlot:]
  (!(Gamma : Expr list) (c : Name) (us : Level list) (ci : ConstInfo) (numParams : num)
    (numMotives : num) (numMinors : num) (numIndices : num) (rules : RecRule list)
    (args : Expr list) (major : Expr) (cj : Name) (usj : Level list) (cij : ConstInfo)
    (margs : Expr list) (rl : RecRule) (dM : Expr) (bM : Expr) (doms' : Expr list)
    (tys' : Expr list) (residual : Expr) (II : Name) (lsI : Level list) (rps : Expr list)
    (ridx : Expr list).
     Env_findQ env c = SOME ci /\
     ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules /\
     LENGTH us = LENGTH ci.lparams /\
     LENGTH args = numParams + numMotives + numMinors + numIndices + 1 /\
     Expr_hasPis ci.type (numParams + numMotives + numMinors + numIndices + 1) /\
     Red lo env Gamma (List_getD args (numParams + numMotives + numMinors + numIndices) (Expr_bvar 0)) major /\
     major = Expr_mkAppN (Expr_const cj usj) margs /\
     MEM rl rules /\
     rl.ctor = cj /\
     rl.inst = NONE /\
     Env_findQ env cj = SOME cij /\
     LENGTH usj = LENGTH cij.lparams /\
     LENGTH margs = numParams + rl.nfields /\
     Expr_hasPis cij.type (numParams + rl.nfields) /\
     Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE (numParams + numMotives + numMinors + numIndices) args) = SOME (Expr_pi dM bM) /\
     Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' /\
     LENGTH tys' = LENGTH doms' /\
     (!p. MEM p (ZIP (margs, tys')) ==> Infer lo env Gamma (FST p) (SND p)) /\
     (!p. MEM p (ZIP (tys', doms')) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Level_eqList lo usj (DROP (LENGTH us - LENGTH usj) us) /\
     (!p. MEM p (ZIP (TAKE numParams margs, TAKE numParams args)) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual /\
     residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) /\
     LENGTH rps = numParams /\
     (!p. MEM p (ZIP (ridx, DROP (numParams + numMotives + numMinors) (TAKE (numParams + numMotives + numMinors + numIndices) args))) ==> DefEq lo env Gamma (FST p) (SND p))
     ==>
     Red lo env Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE (numParams + numMotives + numMinors) args ++ DROP numParams margs)))
[Red_iotaNestedSlot:]
  (!(Gamma : Expr list) (c : Name) (us : Level list) (ci : ConstInfo) (numParams : num)
    (numMotives : num) (numMinors : num) (numIndices : num) (rules : RecRule list)
    (args : Expr list) (major : Expr) (cj : Name) (usj : Level list) (cij : ConstInfo) (I' : Name)
    (nPc : num) (nfj : num) (margs : Expr list) (rl : RecRule) (lvs : Level list)
    (pinst : Expr list) (dM : Expr) (bM : Expr) (doms' : Expr list) (tys' : Expr list)
    (residual : Expr) (II : Name) (lsI : Level list) (rps : Expr list) (ridx : Expr list).
     Env_findQ env c = SOME ci /\
     ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules /\
     LENGTH us = LENGTH ci.lparams /\
     LENGTH args = numParams + numMotives + numMinors + numIndices + 1 /\
     Expr_hasPis ci.type (numParams + numMotives + numMinors + numIndices + 1) /\
     Red lo env Gamma (List_getD args (numParams + numMotives + numMinors + numIndices) (Expr_bvar 0)) major /\
     major = Expr_mkAppN (Expr_const cj usj) margs /\
     MEM rl rules /\
     rl.ctor = cj /\
     rl.inst = SOME (lvs, pinst) /\
     Env_findQ env cj = SOME cij /\
     cij.kind = ConstKind_ctor I' nPc nfj /\
     LENGTH usj = LENGTH cij.lparams /\
     LENGTH margs = nPc + rl.nfields /\
     Expr_hasPis cij.type (nPc + rl.nfields) /\
     Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE (numParams + numMotives + numMinors + numIndices) args) = SOME (Expr_pi dM bM) /\
     Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' /\
     LENGTH tys' = LENGTH doms' /\
     (!p. MEM p (ZIP (margs, tys')) ==> Infer lo env Gamma (FST p) (SND p)) /\
     (!p. MEM p (ZIP (tys', doms')) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Level_eqList lo usj (MAP (Level_subst ci.lparams us) lvs) /\
     LENGTH pinst = nPc /\
     (!p. MEM p (ZIP (TAKE nPc margs, MAP (\e. Expr_instChain (Expr_instL ci.lparams us e) (TAKE numParams args)) pinst)) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual /\
     residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) /\
     LENGTH rps = nPc /\
     (!p. MEM p (ZIP (ridx, DROP (numParams + numMotives + numMinors) (TAKE (numParams + numMotives + numMinors + numIndices) args))) ==> DefEq lo env Gamma (FST p) (SND p))
     ==>
     Red lo env Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE (numParams + numMotives + numMinors) args ++ DROP nPc margs)))
[Red_iotaStrict:]
  (!(Gamma : Expr list) (c : Name) (us : Level list) (ci : ConstInfo) (numParams : num)
    (numMotives : num) (numMinors : num) (numIndices : num) (rules : RecRule list)
    (args : Expr list) (major : Expr) (cj : Name) (usj : Level list) (cij : ConstInfo)
    (margs : Expr list) (rl : RecRule) (dM : Expr) (bM : Expr) (I0 : Name) (ls0 : Level list)
    (dargs : Expr list) (ci0 : ConstInfo) (nP0 : num) (nI0 : num) (cs0 : Name list) (S0 : IndSpec)
    (residual : Expr) (II : Name) (lsI : Level list) (rps : Expr list) (ridx : Expr list).
     Env_findQ env c = SOME ci /\
     ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules /\
     LENGTH us = LENGTH ci.lparams /\
     LENGTH args = numParams + numMotives + numMinors + numIndices + 1 /\
     Expr_hasPis ci.type (numParams + numMotives + numMinors + numIndices + 1) /\
     Red lo env Gamma (List_getD args (numParams + numMotives + numMinors + numIndices) (Expr_bvar 0)) major /\
     major = Expr_mkAppN (Expr_const cj usj) margs /\
     MEM rl rules /\
     rl.ctor = cj /\
     rl.inst = NONE /\
     Env_findQ env cj = SOME cij /\
     LENGTH usj = LENGTH cij.lparams /\
     LENGTH margs = numParams + rl.nfields /\
     Expr_hasPis cij.type (numParams + rl.nfields) /\
     Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE (numParams + numMotives + numMinors + numIndices) args) = SOME (Expr_pi dM bM) /\
     dM = Expr_mkAppN (Expr_const I0 ls0) dargs /\
     Env_findQ env I0 = SOME ci0 /\
     ci0.kind = ConstKind_induct nP0 nI0 cs0 S0 /\
     LENGTH ls0 = LENGTH ci0.lparams /\
     LENGTH dargs = nP0 + nI0 /\
     Expr_hasPis ci0.type (nP0 + nI0) /\
     lo.le (Level_succ Level_zero) (Level_subst ci0.lparams ls0 S0.toIndBase.sort) /\
     Level_eqList lo usj (DROP (LENGTH us - LENGTH usj) us) /\
     (!p. MEM p (ZIP (TAKE numParams margs, TAKE numParams args)) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual /\
     residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) /\
     LENGTH rps = numParams /\
     (!p. MEM p (ZIP (ridx, DROP (numParams + numMotives + numMinors) (TAKE (numParams + numMotives + numMinors + numIndices) args))) ==> DefEq lo env Gamma (FST p) (SND p))
     ==>
     Red lo env Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE (numParams + numMotives + numMinors) args ++ DROP numParams margs)))
[Red_iotaNestedStrict:]
  (!(Gamma : Expr list) (c : Name) (us : Level list) (ci : ConstInfo) (numParams : num)
    (numMotives : num) (numMinors : num) (numIndices : num) (rules : RecRule list)
    (args : Expr list) (major : Expr) (cj : Name) (usj : Level list) (cij : ConstInfo) (I' : Name)
    (nPc : num) (nfj : num) (margs : Expr list) (rl : RecRule) (lvs : Level list)
    (pinst : Expr list) (dM : Expr) (bM : Expr) (I0 : Name) (ls0 : Level list) (dargs : Expr list)
    (ci0 : ConstInfo) (nP0 : num) (nI0 : num) (cs0 : Name list) (S0 : IndSpec) (residual : Expr)
    (II : Name) (lsI : Level list) (rps : Expr list) (ridx : Expr list).
     Env_findQ env c = SOME ci /\
     ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules /\
     LENGTH us = LENGTH ci.lparams /\
     LENGTH args = numParams + numMotives + numMinors + numIndices + 1 /\
     Expr_hasPis ci.type (numParams + numMotives + numMinors + numIndices + 1) /\
     Red lo env Gamma (List_getD args (numParams + numMotives + numMinors + numIndices) (Expr_bvar 0)) major /\
     major = Expr_mkAppN (Expr_const cj usj) margs /\
     MEM rl rules /\
     rl.ctor = cj /\
     rl.inst = SOME (lvs, pinst) /\
     Env_findQ env cj = SOME cij /\
     cij.kind = ConstKind_ctor I' nPc nfj /\
     LENGTH usj = LENGTH cij.lparams /\
     LENGTH margs = nPc + rl.nfields /\
     Expr_hasPis cij.type (nPc + rl.nfields) /\
     Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE (numParams + numMotives + numMinors + numIndices) args) = SOME (Expr_pi dM bM) /\
     dM = Expr_mkAppN (Expr_const I0 ls0) dargs /\
     Env_findQ env I0 = SOME ci0 /\
     ci0.kind = ConstKind_induct nP0 nI0 cs0 S0 /\
     LENGTH ls0 = LENGTH ci0.lparams /\
     LENGTH dargs = nP0 + nI0 /\
     Expr_hasPis ci0.type (nP0 + nI0) /\
     lo.le (Level_succ Level_zero) (Level_subst ci0.lparams ls0 S0.toIndBase.sort) /\
     Level_eqList lo usj (MAP (Level_subst ci.lparams us) lvs) /\
     LENGTH pinst = nPc /\
     (!p. MEM p (ZIP (TAKE nPc margs, MAP (\e. Expr_instChain (Expr_instL ci.lparams us e) (TAKE numParams args)) pinst)) ==> DefEq lo env Gamma (FST p) (SND p)) /\
     Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual /\
     residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) /\
     LENGTH rps = nPc /\
     (!p. MEM p (ZIP (ridx, DROP (numParams + numMotives + numMinors) (TAKE (numParams + numMotives + numMinors + numIndices) args))) ==> DefEq lo env Gamma (FST p) (SND p))
     ==>
     Red lo env Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE (numParams + numMotives + numMinors) args ++ DROP nPc margs)))
[Red_iotaK:]
  (!(Gamma : Expr list) (c : Name) (us : Level list) (ci : ConstInfo) (numParams : num)
    (numMotives : num) (numMinors : num) (numIndices : num) (rules : RecRule list)
    (args : Expr list) (rl : RecRule) (tM : Expr) (II : Name) (lsI : Level list) (targs : Expr list)
    (tF : Expr).
     Env_findQ env c = SOME ci /\
     ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules /\
     LENGTH us = LENGTH ci.lparams /\
     LENGTH args = numParams + numMotives + numMinors + numIndices + 1 /\
     Expr_hasPis ci.type (numParams + numMotives + numMinors + numIndices + 1) /\
     MEM rl rules /\
     rl.k /\
     Infer lo env Gamma (List_getD args (numParams + numMotives + numMinors + numIndices) (Expr_bvar 0)) tM /\
     Red lo env Gamma tM (Expr_mkAppN (Expr_const II lsI) targs) /\
     Infer lo env Gamma (Expr_mkAppN (Expr_const rl.ctor lsI) (TAKE numParams targs)) tF /\
     DefEq lo env Gamma tF (Expr_mkAppN (Expr_const II lsI) targs)
     ==>
     Red lo env Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE (numParams + numMotives + numMinors) args)))
[DefEq_refl:]
  (!(Gamma : Expr list) (a : Expr).
     DefEq lo env Gamma a a)
[DefEq_symm:]
  (!(Gamma : Expr list) (a : Expr) (b : Expr).
     DefEq lo env Gamma a b
     ==>
     DefEq lo env Gamma b a)
[DefEq_redL:]
  (!(Gamma : Expr list) (a : Expr) (a' : Expr) (b : Expr).
     Red lo env Gamma a a' /\
     DefEq lo env Gamma a' b
     ==>
     DefEq lo env Gamma a b)
[DefEq_sort:]
  (!(Gamma : Expr list) (u : Level) (v : Level).
     lo.eq u v
     ==>
     DefEq lo env Gamma (Expr_sort u) (Expr_sort v))
[DefEq_const:]
  (!(Gamma : Expr list) (c : Name) (ls : Level list) (ls' : Level list).
     Level_eqList lo ls ls'
     ==>
     DefEq lo env Gamma (Expr_const c ls) (Expr_const c ls'))
[DefEq_pi:]
  (!(Gamma : Expr list) (A1 : Expr) (B1 : Expr) (A2 : Expr) (B2 : Expr).
     DefEq lo env Gamma A1 A2 /\
     DefEq lo env (A2 :: Gamma) B1 B2
     ==>
     DefEq lo env Gamma (Expr_pi A1 B1) (Expr_pi A2 B2))
[DefEq_lam:]
  (!(Gamma : Expr list) (A1 : Expr) (b1 : Expr) (A2 : Expr) (b2 : Expr) (t1 : Expr) (t2 : Expr).
     DefEq lo env Gamma A1 A2 /\
     DefEq lo env (A2 :: Gamma) b1 b2 /\
     Infer lo env (A2 :: Gamma) b1 t1 /\
     Infer lo env (A2 :: Gamma) b2 t2 /\
     DefEq lo env (A2 :: Gamma) t1 t2
     ==>
     DefEq lo env Gamma (Expr_lam A1 b1) (Expr_lam A2 b2))
[DefEq_lamProp:]
  (!(Gamma : Expr list) (A1 : Expr) (b1 : Expr) (A2 : Expr) (b2 : Expr) (s : Expr) (u : Level).
     DefEq lo env Gamma A1 A2 /\
     DefEq lo env (A2 :: Gamma) b1 b2 /\
     Infer lo env Gamma A2 s /\
     Red lo env Gamma s (Expr_sort u) /\
     lo.eq u Level_zero
     ==>
     DefEq lo env Gamma (Expr_lam A1 b1) (Expr_lam A2 b2))
[DefEq_lamConst:]
  (!(Gamma : Expr list) (A1 : Expr) (b1 : Expr) (A2 : Expr) (b2 : Expr).
     DefEq lo env Gamma A1 A2 /\
     DefEq lo env (A2 :: Gamma) b1 b2 /\
     ~ Expr_usesVar 0 b1 /\
     ~ Expr_usesVar 0 b2
     ==>
     DefEq lo env Gamma (Expr_lam A1 b1) (Expr_lam A2 b2))
[DefEq_etaProp:]
  (!(Gamma : Expr list) (A1 : Expr) (b1 : Expr) (b : Expr) (tb : Expr) (A2 : Expr) (B : Expr)
    (s : Expr) (u : Level).
     Infer lo env Gamma b tb /\
     Red lo env Gamma tb (Expr_pi A2 B) /\
     DefEq lo env Gamma A2 A1 /\
     DefEq lo env (A1 :: Gamma) b1 (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) /\
     Infer lo env Gamma A1 s /\
     Red lo env Gamma s (Expr_sort u) /\
     lo.eq u Level_zero
     ==>
     DefEq lo env Gamma (Expr_lam A1 b1) b)
[DefEq_appIn:]
  (!(Gamma : Expr list) (f1 : Expr) (a1 : Expr) (f2 : Expr) (a2 : Expr) (tf : Expr) (SS : Expr)
    (B : Expr).
     DefEq lo env Gamma f1 f2 /\
     Infer lo env Gamma f1 tf /\
     Red lo env Gamma tf (Expr_pi SS B) /\
     DefEqIn lo env Gamma SS a1 a2
     ==>
     DefEq lo env Gamma (Expr_app f1 a1) (Expr_app f2 a2))
[DefEq_app:]
  (!(Gamma : Expr list) (f1 : Expr) (a1 : Expr) (f2 : Expr) (a2 : Expr).
     DefEq lo env Gamma f1 f2 /\
     DefEq lo env Gamma a1 a2
     ==>
     DefEq lo env Gamma (Expr_app f1 a1) (Expr_app f2 a2))
[DefEq_eta:]
  (!(Gamma : Expr list) (A1 : Expr) (b1 : Expr) (b : Expr) (tb : Expr) (A2 : Expr) (B : Expr)
    (t1 : Expr).
     Infer lo env Gamma b tb /\
     Red lo env Gamma tb (Expr_pi A2 B) /\
     DefEq lo env Gamma A2 A1 /\
     DefEq lo env (A1 :: Gamma) b1 (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) /\
     Infer lo env (A1 :: Gamma) b1 t1 /\
     DefEq lo env (A1 :: Gamma) t1 B
     ==>
     DefEq lo env Gamma (Expr_lam A1 b1) b)
[DefEq_proofIrrel:]
  (!(Gamma : Expr list) (a : Expr) (ta : Expr) (tta : Expr) (b : Expr) (tb : Expr) (ttb : Expr)
    (u : Level) (v : Level).
     Infer lo env Gamma a ta /\
     Infer lo env Gamma ta tta /\
     Red lo env Gamma tta (Expr_sort u) /\
     lo.eq u Level_zero /\
     Infer lo env Gamma b tb /\
     Infer lo env Gamma tb ttb /\
     Red lo env Gamma ttb (Expr_sort v) /\
     lo.eq v Level_zero
     ==>
     DefEq lo env Gamma a b)
[DefEq_lams:]
  (!(Gamma : Expr list) (a : Expr) (b : Expr).
     DefEqLams lo env Gamma a b
     ==>
     DefEq lo env Gamma a b)
[DefEqLams_refl:]
  (!(Gamma : Expr list) (a : Expr).
     DefEqLams lo env Gamma a a)
[DefEqLams_inner:]
  (!(Gamma : Expr list) (A1 : Expr) (b1 : Expr) (A2 : Expr) (b2 : Expr) (t1 : Expr) (t2 : Expr).
     DefEq lo env Gamma A1 A2 /\
     DefEq lo env (A2 :: Gamma) b1 b2 /\
     Infer lo env (A2 :: Gamma) b1 t1 /\
     Infer lo env (A2 :: Gamma) b2 t2 /\
     DefEq lo env (A2 :: Gamma) t1 t2
     ==>
     DefEqLams lo env Gamma (Expr_lam A1 b1) (Expr_lam A2 b2))
[DefEqLams_outer:]
  (!(Gamma : Expr list) (A1 : Expr) (b1 : Expr) (A2 : Expr) (b2 : Expr).
     DefEq lo env Gamma A1 A2 /\
     DefEqLams lo env (A2 :: Gamma) b1 b2
     ==>
     DefEqLams lo env Gamma (Expr_lam A1 b1) (Expr_lam A2 b2))
[DefEqIn_of:]
  (!(Gamma : Expr list) (TT : Expr) (a : Expr) (b : Expr).
     DefEq lo env Gamma a b
     ==>
     DefEqIn lo env Gamma TT a b)
[DefEqIn_symm:]
  (!(Gamma : Expr list) (TT : Expr) (a : Expr) (b : Expr).
     DefEqIn lo env Gamma TT a b
     ==>
     DefEqIn lo env Gamma TT b a)
[DefEqIn_lam:]
  (!(Gamma : Expr list) (TT : Expr) (D : Expr) (E : Expr) (A1 : Expr) (b1 : Expr) (A2 : Expr)
    (b2 : Expr).
     Red lo env Gamma TT (Expr_pi D E) /\
     DefEqIn lo env (A2 :: Gamma) E b1 b2
     ==>
     DefEqIn lo env Gamma TT (Expr_lam A1 b1) (Expr_lam A2 b2))
[DefEqIn_eta:]
  (!(Gamma : Expr list) (TT : Expr) (D : Expr) (E : Expr) (A1 : Expr) (b1 : Expr) (b : Expr).
     Red lo env Gamma TT (Expr_pi D E) /\
     DefEqIn lo env (A1 :: Gamma) E b1 (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0))
     ==>
     DefEqIn lo env Gamma TT (Expr_lam A1 b1) b)
[Infer_bvar:]
  (!(Gamma : Expr list) (i : num) (A : Expr).
     oEL i Gamma = SOME A
     ==>
     Infer lo env Gamma (Expr_bvar i) (Expr_liftN (i + 1) A 0))
[Infer_sort:]
  (!(Gamma : Expr list) (u : Level).
     Infer lo env Gamma (Expr_sort u) (Expr_sort (Level_succ u)))
[Infer_const:]
  (!(Gamma : Expr list) (c : Name) (ls : Level list) (ci : ConstInfo).
     Env_findQ env c = SOME ci /\
     LENGTH ls = LENGTH ci.lparams
     ==>
     Infer lo env Gamma (Expr_const c ls) (Expr_instL ci.lparams ls ci.type))
[Infer_pi:]
  (!(Gamma : Expr list) (A : Expr) (B : Expr) (s : Expr) (t : Expr) (u : Level) (v : Level).
     Infer lo env Gamma A s /\
     Red lo env Gamma s (Expr_sort u) /\
     Infer lo env (A :: Gamma) B t /\
     Red lo env (A :: Gamma) t (Expr_sort v)
     ==>
     Infer lo env Gamma (Expr_pi A B) (Expr_sort (Level_imax u v)))
[Infer_lam:]
  (!(Gamma : Expr list) (A : Expr) (b : Expr) (s : Expr) (bt : Expr) (u : Level).
     Infer lo env Gamma A s /\
     Red lo env Gamma s (Expr_sort u) /\
     Infer lo env (A :: Gamma) b bt
     ==>
     Infer lo env Gamma (Expr_lam A b) (Expr_pi A bt))
[Infer_app:]
  (!(Gamma : Expr list) (f : Expr) (a : Expr) (tf : Expr) (A : Expr) (B : Expr) (ta : Expr).
     Infer lo env Gamma f tf /\
     Red lo env Gamma tf (Expr_pi A B) /\
     Infer lo env Gamma a ta /\
     DefEq lo env Gamma ta A
     ==>
     Infer lo env Gamma (Expr_app f a) (Expr_inst B a 0))
[Infer_letE:]
  (!(Gamma : Expr list) (TT : Expr) (v : Expr) (b : Expr) (s : Expr) (tv : Expr) (B : Expr)
    (u : Level).
     Infer lo env Gamma TT s /\
     Red lo env Gamma s (Expr_sort u) /\
     Infer lo env Gamma v tv /\
     DefEq lo env Gamma tv TT /\
     Infer lo env Gamma (Expr_inst b v 0) B
     ==>
     Infer lo env Gamma (Expr_letE TT v b) B)
End
