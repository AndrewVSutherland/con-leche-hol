Theory CLT_Verify_EnvWF
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Kernel_PropWhen CLT_Verify_Inductives_NestedRead
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.TableWF  ConLeche/Verify/EnvWF.lean:130-143 *)
Definition CL_TableWF_def:
  CL_TableWF env (tbl:CL_ProjTable) <=>
    IS_SOME (CL_Env_findQ env tbl.structName) /\
    LENGTH tbl.bodies = tbl.numFields /\
    (!i b.
       oEL i tbl.bodies = SOME b ==>
       ~CL_Expr_hasFvar b /\
       CL_Expr_allLevelParamsDefined tbl.levelParams b /\
       CL_Expr_constsResolve env b /\
       CL_Expr_looseBVarsBounded (tbl.numParams + 1) b)
End

(* Lean: ConLeche.IndWF  ConLeche/Verify/EnvWF.lean:145-150 *)
Definition CL_IndWF_def:
  CL_IndWF c <=>
    !(cv:CL_ConstantVal) caps.
      c = CL_ConstantInfo_indInfo cv caps ==> caps.neverZero ==> CL_PropWhen_isNever (CL_formerZ cv)
End

(* Lean: ConLeche.CtorWF  ConLeche/Verify/EnvWF.lean:156-160 *)
Definition CL_CtorWF_def:
  CL_CtorWF c <=>
    !(cv:CL_ConstantVal) nP nF TT.
      c = CL_ConstantInfo_ctorInfo cv nP nF TT ==>
      (?us. CL_Expr_getAppFn (CL_Expr_piResult cv.type) = CL_Expr_const TT us)
End

(* Lean: ConLeche.RuleWF  ConLeche/Verify/EnvWF.lean:175-184 *)
Definition CL_RuleWF_def:
  CL_RuleWF c <=>
    !(cv:CL_ConstantVal) mI rP isK (rules:CL_RecRule list).
      c = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
      (!(r:CL_RecRule). MEM r rules ==> rP <= mI /\ IS_SOME (CL_Expr_stripLams (rP + r.nfields) r.rhs))
End

(* Lean: ConLeche.ConstWF  ConLeche/Verify/EnvWF.lean:101-125 *)
Definition CL_ConstWF_def:
  CL_ConstWF env c <=>
    ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal c).type /\
    CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal c).levelParams
      (CL_ConstantInfo_toConstantVal c).type /\
    CL_Expr_constsResolve env (CL_ConstantInfo_toConstantVal c).type /\
    CL_Expr_looseBVarsBounded 0 (CL_ConstantInfo_toConstantVal c).type /\
    (!(cv:CL_ConstantVal) value (hint:CL_ReducibilityHint).
       c = CL_ConstantInfo_defnInfo cv value hint ==>
       ~CL_Expr_hasFvar value /\
       CL_Expr_allLevelParamsDefined cv.levelParams value /\
       CL_Expr_constsResolve env value /\
       CL_Expr_looseBVarsBounded 0 value) /\
    (!(cv:CL_ConstantVal) mI rP isK (rules:CL_RecRule list).
       c = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
       (!(r:CL_RecRule).
          MEM r rules ==>
          ~CL_Expr_hasFvar r.rhs /\
          CL_Expr_allLevelParamsDefined cv.levelParams r.rhs /\
          CL_Expr_constsResolve env r.rhs /\
          CL_Expr_looseBVarsBounded 0 r.rhs /\
          (!lvls pins.
             r.fire = CL_RecRuleFire_nested lvls pins ==>
             CL_NestedRead (\x. CL_Expr_constsResolve env x) cv.levelParams cv.type mI rP (LENGTH pins) lvls
               pins)))
End

(* Lean: ConLeche.EnvWF  ConLeche/Verify/EnvWF.lean:206-219 *)
Definition CL_EnvWF_def:
  CL_EnvWF env <=>
    (!c. MEM c env.consts ==> CL_ConstWF env c) /\
    (!c. MEM c env.consts ==> CL_litShapeOk c) /\
    (!(t:CL_ProjTable). MEM t env.tables ==> CL_TableWF env t) /\
    (!c. MEM c env.consts ==> CL_IndWF c) /\
    (!c. MEM c env.consts ==> CL_CtorWF c) /\
    (!c. MEM c env.consts ==> CL_RuleWF c)
End
