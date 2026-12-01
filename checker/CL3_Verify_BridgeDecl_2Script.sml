Theory CL3_Verify_BridgeDecl_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_CheckerBase
  CLT_Kernel_Name CLT_Kernel_Level CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_FieldTele
  CLT3_Kernel_Core CLT3_Kernel_Level CLT_Kernel_CoreDefs CLT3_Kernel_ExprOps CLT_Kernel_Basis_Names
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_CheckerBase_1 CL3_Verify_BridgeDecl_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bridge_if_apply:
  (if b then (x:'a -> 'b) else y) a = (if b then x a else y a)
Proof
  Cases_on `b` >> simp []
QED

val bridge_atF = [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
                  bridge_if_apply, pairTheory.ELIM_UNCURRY, LET_THM, CL_unwrapOr_atF];

(* Lean: ConLeche.checkSpineAt_datF  Verify_BridgeDecl.lean:192 *)
Theorem CL_checkSpineAt_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (d:num) (FF:num) (ds:CL_Expr list) (TT:CL_Expr).
    CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d TT ds FF =
      CL_checkSpineAt_CheckM (CL_fueledOps mode FF) env d TT ds
Proof
  Induct_on `ds` >> rpt gen_tac
  >> simp ([CL_checkSpineAt_FueledM_def, CL_checkSpineAt_CheckM_def] @ bridge_atF )
  >> Cases_on `TT`
  >> simp ([CL_checkSpineAt_FueledM_def, CL_checkSpineAt_CheckM_def] @ bridge_atF @ [ CL_fueledOpsM_inferType_atF, CL_fueledOpsM_isDefEq_atF])
QED

(* Lean: ConLeche.familyKeyCheck_datF  Verify_BridgeDecl.lean:203 *)
Theorem CL_familyKeyCheck_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (d:num) (c:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (FF:num).
    CL_familyKeyCheck_FueledM (CL_fueledOpsM mode) env findQ d c us ds FF =
      CL_familyKeyCheck_CheckM (CL_fueledOps mode FF) env findQ d c us ds
Proof
  rpt gen_tac >> Cases_on `findQ c` >-
    simp ([CL_familyKeyCheck_FueledM_def, CL_familyKeyCheck_CheckM_def] @ bridge_atF )
  >> Cases_on `x`
  >> simp ([CL_familyKeyCheck_FueledM_def, CL_familyKeyCheck_CheckM_def] @ bridge_atF @ [ CL_familyTelescope_datF, CL_checkSpineAt_datF])
QED

(* Lean: ConLeche.familyKeyChecks_datF  Verify_BridgeDecl.lean:213 *)
Theorem CL_familyKeyChecks_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (d:num) (us:CL_Level list) (ds:CL_Expr list) (FF:num) (cs:CL_Name list).
    CL_familyKeyChecks_FueledM (CL_fueledOpsM mode) env findQ d us ds cs FF =
      CL_familyKeyChecks_CheckM (CL_fueledOps mode FF) env findQ d us ds cs
Proof
  Induct_on `cs` >>
  simp ([CL_familyKeyChecks_FueledM_def, CL_familyKeyChecks_CheckM_def,
         CL_familyKeyCheck_datF] @ bridge_atF)
QED

(* Lean: ConLeche.nestInstType_datF  Verify_BridgeDecl.lean:222 *)
Theorem CL_nestInstType_datF:
  !(mode:CL_CheckMode) (ctx:CL_NestCtx) (env:CL_Env) (hi:num) (key:CL_NestKey) (FF:num).
    CL_nestInstType_FueledM ctx (CL_fueledOpsM mode) env hi key FF =
      CL_nestInstType_CheckM ctx (CL_fueledOps mode FF) env hi key
Proof
  simp ([CL_nestInstType_FueledM_def, CL_nestInstType_CheckM_def,
         CL_familyTelescope_datF, CL_liftFueled_atF] @ bridge_atF)
QED

(* Lean: ConLeche.nestGrowGroup_datF  Verify_BridgeDecl.lean:229 *)
Theorem CL_nestGrowGroup_datF:
  !(mode:CL_CheckMode) (ctx:CL_NestCtx) (env:CL_Env) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (FF:num) (cs:CL_Name list) (grp:(CL_Name # CL_Expr) list).
    CL_nestGrowGroup_FueledM ctx (CL_fueledOpsM mode) env hi us ds cs grp FF =
      CL_nestGrowGroup_CheckM ctx (CL_fueledOps mode FF) env hi us ds cs grp
Proof
  Induct_on `cs` >>
  simp ([CL_nestGrowGroup_FueledM_def, CL_nestGrowGroup_CheckM_def,
         CL_nestInstType_datF] @ bridge_atF)
QED

(* Lean: ConLeche.nestGroupCtors_datF  Verify_BridgeDecl.lean:242 *)
Theorem CL_nestGroupCtors_datF:
  !(ctx:CL_NestCtx) (nPc:num) (FF:num) (cs:CL_Name list).
    CL_nestGroupCtors_FueledM ctx nPc cs FF = CL_nestGroupCtors_CheckM ctx nPc cs
Proof
  Induct_on `cs` >>
  simp ([CL_nestGroupCtors_FueledM_def, CL_nestGroupCtors_CheckM_def] @ bridge_atF)
QED

Theorem bridge_nestFields:
  !(rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
    !(prog:CL_NestHole list) (base:num) (err:CL_CheckError) (nF:num) (j:num) (cur:CL_Expr) (st:CL_NestState).
          CL_nestFields_FueledM rec prog base err nF j cur st FF =
            CL_nestFields_CheckM (\a b c d e. rec a b c d e FF) prog base err nF j cur st
Proof
  Induct_on `nF` >> rpt gen_tac
  >> Cases_on `cur`
  >> simp ([CL_nestFields_FueledM_def, CL_nestFields_CheckM_def] @ bridge_atF)
QED

(* Lean: ConLeche.nestFields_datF  Verify_BridgeDecl.lean:255 *)
Theorem CL_nestFields_datF:
  !(rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
    (!(rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
       (!(a:CL_NestHole list) (b:num) (c:num) (d:CL_Expr) (e:CL_NestState).
          rec a b c d e FF = rec' a b c d e) ==>
       (!(prog:CL_NestHole list) (base:num) (err:CL_CheckError) (nF:num) (j:num) (cur:CL_Expr) (st:CL_NestState).
          CL_nestFields_FueledM rec prog base err nF j cur st FF =
            CL_nestFields_CheckM rec' prog base err nF j cur st))
Proof
  rpt strip_tac
  >> `rec' = (\a b c d e. rec a b c d e FF)` by rw [FUN_EQ_THM]
  >> pop_assum SUBST_ALL_TAC
  >> simp [bridge_nestFields]
QED

Theorem bridge_nestCtors:
  !(mode:CL_CheckMode) (FF:num) (recC:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    !(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list) (cs:(CL_ConstantVal # num) list) (st:CL_NestState).
          CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env recC prog hi us ds names holes cs st FF =
            CL_nestCtors_CheckM ctx (CL_fueledOps mode FF) env (\x a b c d e. recC x a b c d e FF) prog hi us ds names holes cs st
Proof
  Induct_on `cs` >-
    simp ([CL_nestCtors_FueledM_def, CL_nestCtors_CheckM_def] @ bridge_atF)
  >> rpt strip_tac >> PairCases_on `h`
  >> simp ([CL_nestCtors_FueledM_def, CL_nestCtors_CheckM_def,
        CL_fueledOpsM_inferType_atF, CL_fueledOpsM_ensureSort_atF, bridge_nestFields] @ bridge_atF)
QED

(* Lean: ConLeche.nestCtors_datF  Verify_BridgeDecl.lean:271 *)
Theorem CL_nestCtors_datF:
  !(mode:CL_CheckMode) (FF:num) (recC:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_Expr) (a1:CL_NestHole list) (a2:num) (a3:num) (a4:CL_Expr) (a5:CL_NestState).
       CL_FueledM_ok (recC a0 a1 a2 a3 a4 a5)) ==>
    (!(recC':CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
       (!(x:CL_Expr) (a:CL_NestHole list) (b:num) (c:num) (d:CL_Expr) (e:CL_NestState).
          recC x a b c d e FF = recC' x a b c d e) ==>
       (!(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list) (cs:(CL_ConstantVal # num) list) (st:CL_NestState).
          CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env recC prog hi us ds names holes cs st FF =
            CL_nestCtors_CheckM ctx (CL_fueledOps mode FF) env recC' prog hi us ds names holes cs st))
Proof
  rpt strip_tac
  >> `recC' = (\x a b c d e. recC x a b c d e FF)` by rw [FUN_EQ_THM]
  >> pop_assum SUBST_ALL_TAC
  >> simp [bridge_nestCtors]
QED

Theorem bridge_nestFrame:
  !(mode:CL_CheckMode) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
    !(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (grp:(CL_Name # CL_Expr) list) (st:CL_NestState).
          CL_nestFrame_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds nPc grp st FF =
            CL_nestFrame_CheckM ctx (CL_fueledOps mode FF) env (\a b c d e. rec a b c d e FF) prog hi us ds nPc grp st
Proof
  rpt gen_tac >>
  simp ([CL_nestFrame_FueledM_def, CL_nestFrame_CheckM_def,
        CL_familyKeyChecks_datF, CL_nestGroupCtors_datF, bridge_nestCtors] @ bridge_atF)
QED

(* Lean: ConLeche.nestFrame_datF  Verify_BridgeDecl.lean:289 *)
Theorem CL_nestFrame_datF:
  !(mode:CL_CheckMode) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
    (!(rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
       (!(a:CL_NestHole list) (b:num) (c:num) (d:CL_Expr) (e:CL_NestState).
          rec a b c d e FF = rec' a b c d e) ==>
       (!(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (grp:(CL_Name # CL_Expr) list) (st:CL_NestState).
          CL_nestFrame_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds nPc grp st FF =
            CL_nestFrame_CheckM ctx (CL_fueledOps mode FF) env rec' prog hi us ds nPc grp st))
Proof
  rpt strip_tac
  >> `rec' = (\a b c d e. rec a b c d e FF)` by rw [FUN_EQ_THM]
  >> pop_assum SUBST_ALL_TAC
  >> simp [bridge_nestFrame]
QED

Theorem bridge_nestContNew:
  !(mode:CL_CheckMode) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
    !(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (cty:CL_Expr) (st:CL_NestState).
          CL_nestContNew_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st FF =
            CL_nestContNew_CheckM ctx (CL_fueledOps mode FF) env (\a b c d e. rec a b c d e FF) prog kb n us ds nPc cty st
Proof
  rpt gen_tac >>
  simp ([CL_nestContNew_FueledM_def, CL_nestContNew_CheckM_def,
        CL_nestGrowGroup_datF, bridge_nestFrame] @ bridge_atF)
QED

(* Lean: ConLeche.nestContNew_datF  Verify_BridgeDecl.lean:302 *)
Theorem CL_nestContNew_datF:
  !(mode:CL_CheckMode) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
    (!(rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
       (!(a:CL_NestHole list) (b:num) (c:num) (d:CL_Expr) (e:CL_NestState).
          rec a b c d e FF = rec' a b c d e) ==>
       (!(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (cty:CL_Expr) (st:CL_NestState).
          CL_nestContNew_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st FF =
            CL_nestContNew_CheckM ctx (CL_fueledOps mode FF) env rec' prog kb n us ds nPc cty st))
Proof
  rpt strip_tac
  >> `rec' = (\a b c d e. rec a b c d e FF)` by rw [FUN_EQ_THM]
  >> pop_assum SUBST_ALL_TAC
  >> simp [bridge_nestContNew]
QED

Theorem bridge_nestContKey:
  !(mode:CL_CheckMode) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
    !(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (cty:CL_Expr) (st:CL_NestState).
          CL_nestContKey_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st FF =
            CL_nestContKey_CheckM ctx (CL_fueledOps mode FF) env (\a b c d e. rec a b c d e FF) prog kb n us ds nPc cty st
Proof
  rpt gen_tac >>
  simp ([CL_nestContKey_FueledM_def, CL_nestContKey_CheckM_def,
        bridge_nestContNew] @ bridge_atF)
QED

(* Lean: ConLeche.nestContKey_datF  Verify_BridgeDecl.lean:310 *)
Theorem CL_nestContKey_datF:
  !(mode:CL_CheckMode) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
    (!(rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
       (!(a:CL_NestHole list) (b:num) (c:num) (d:CL_Expr) (e:CL_NestState).
          rec a b c d e FF = rec' a b c d e) ==>
       (!(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (cty:CL_Expr) (st:CL_NestState).
          CL_nestContKey_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st FF =
            CL_nestContKey_CheckM ctx (CL_fueledOps mode FF) env rec' prog kb n us ds nPc cty st))
Proof
  rpt strip_tac
  >> `rec' = (\a b c d e. rec a b c d e FF)` by rw [FUN_EQ_THM]
  >> pop_assum SUBST_ALL_TAC
  >> simp [bridge_nestContKey]
QED

Theorem bridge_nestCont:
  !(mode:CL_CheckMode) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
    !(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (args:CL_Expr list) (st:CL_NestState).
          CL_nestCont_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us args st FF =
            CL_nestCont_CheckM ctx (CL_fueledOps mode FF) env (\a b c d e. rec a b c d e FF) prog kb n us args st
Proof
  rpt gen_tac >>
  simp ([CL_nestCont_FueledM_def, CL_nestCont_CheckM_def,
        CL_nestInstType_datF, bridge_nestContKey] @ bridge_atF)
QED

(* Lean: ConLeche.nestCont_datF  Verify_BridgeDecl.lean:322 *)
Theorem CL_nestCont_datF:
  !(mode:CL_CheckMode) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
    (!(rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (FF:num).
       (!(a:CL_NestHole list) (b:num) (c:num) (d:CL_Expr) (e:CL_NestState).
          rec a b c d e FF = rec' a b c d e) ==>
       (!(ctx:CL_NestCtx) (env:CL_Env) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (args:CL_Expr list) (st:CL_NestState).
          CL_nestCont_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us args st FF =
            CL_nestCont_CheckM ctx (CL_fueledOps mode FF) env rec' prog kb n us args st))
Proof
  rpt strip_tac
  >> `rec' = (\a b c d e. rec a b c d e FF)` by rw [FUN_EQ_THM]
  >> pop_assum SUBST_ALL_TAC
  >> simp [bridge_nestCont]
QED

Theorem bridge_expr_case_apply:
  CL_Expr_CASE e b f s c a l p le li pr (fuel:num) =
  CL_Expr_CASE e (\n. b n fuel) (\n x. f n x fuel) (\u. s u fuel)
    (\n us. c n us fuel) (\x y. a x y fuel) (\x y. l x y fuel)
    (\x y. p x y fuel) (\x y z. le x y z fuel) (\v. li v fuel)
    (\n i x. pr n i x fuel)
Proof
  Cases_on `e` >> simp []
QED

Theorem bridge_option_case_apply:
  option_CASE x n s (fuel:num) = option_CASE x (n fuel) (\a. s a fuel)
Proof
  Cases_on `x` >> simp []
QED

(* Lean: ConLeche.nestPos_datF  Verify_BridgeDecl.lean:333 *)
Theorem CL_nestPos_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (FF:num) (fuel:num) (prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (st:CL_NestState).
    CL_nestPos_FueledM (CL_fueledOpsM mode) env ctx fuel prog dep kb e st FF =
      CL_nestPos_CheckM (CL_fueledOps mode FF) env ctx fuel prog dep kb e st
Proof
  Induct_on `fuel` >>
  simp ([CL_nestPos_FueledM_def, CL_nestPos_CheckM_def, CL_fueledOpsM_whnf_atF,
         bridge_nestCont, bridge_expr_case_apply, bridge_option_case_apply] @ bridge_atF)
  >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp []
QED

(* Lean: ConLeche.nestRoot_datF  Verify_BridgeDecl.lean:358 *)
Theorem CL_nestRoot_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (holes:CL_Expr list) (FF:num) (css:(CL_ConstantVal # num) list list) (st:CL_NestState).
    CL_nestRoot_FueledM (CL_fueledOpsM mode) env ctx holes css st FF =
      CL_nestRoot_CheckM (CL_fueledOps mode FF) env ctx holes css st
Proof
  Induct_on `css` >>
  simp ([CL_nestRoot_FueledM_def, CL_nestRoot_CheckM_def,
         bridge_nestCtors, CL_nestPos_datF] @ bridge_atF)
  >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp []
QED
