Theory CL3_Verify_Rules_DefEqStepInv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Verify_Rules_DefEqStepInv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.DefeqStuckExit  Verify_Rules_DefEqStepInv.lean:170 *)
Inductive CL_Rules_DefeqStuckExit:
[CL_Rules_DefeqStuckExit_fallback:]
  (!(a:CL_Expr) (b:CL_Expr).
     CL_stuckIrrelFueled mu eager env fuel d a b = CL_Except_ok T ==>
     CL_Rules_DefeqStuckExit mu eager env fuel d a b)
[CL_Rules_DefeqStuckExit_strLitL:]
  (!(s:CL_String) (x:CL_Expr).
     CL_strLitStored env /\
     CL_isDefEqCore mu eager env fuel d (CL_strLitToConstructor s)
       (CL_Expr_app (CL_Expr_const CL_stringOfListName []) x) =
       CL_Except_ok T ==>
     CL_Rules_DefeqStuckExit mu eager env fuel d (CL_Expr_lit (CL_Literal_strVal s))
       (CL_Expr_app (CL_Expr_const CL_stringOfListName []) x))
[CL_Rules_DefeqStuckExit_strLitR:]
  (!(s:CL_String) (x:CL_Expr).
     CL_strLitStored env /\
     CL_isDefEqCore mu eager env fuel d (CL_Expr_app (CL_Expr_const CL_stringOfListName []) x)
       (CL_strLitToConstructor s) =
       CL_Except_ok T ==>
     CL_Rules_DefeqStuckExit mu eager env fuel d (CL_Expr_app (CL_Expr_const CL_stringOfListName []) x)
       (CL_Expr_lit (CL_Literal_strVal s)))
[CL_Rules_DefeqStuckExit_fvar:]
  (!(i:num) (ty1:CL_Expr) (ty2:CL_Expr).
     CL_Rules_DefeqStuckExit mu eager env fuel d (CL_Expr_fvar i ty1) (CL_Expr_fvar i ty2))
[CL_Rules_DefeqStuckExit_const:]
  (!(n:CL_Name) (us:CL_Level list) (us':CL_Level list).
     CL_Level_isEquivList us us' = SOME T ==>
     CL_Rules_DefeqStuckExit mu eager env fuel d (CL_Expr_const n us) (CL_Expr_const n us'))
[CL_Rules_DefeqStuckExit_spine:]
  (!(a:CL_Expr) (b:CL_Expr).
     CL_isDefEqCore mu eager env fuel d (CL_Expr_getAppFn a) (CL_Expr_getAppFn b) = CL_Except_ok T /\
     CL_defEqListFueled mu eager env fuel d (CL_Expr_getAppArgs a) (CL_Expr_getAppArgs b) = CL_Except_ok T ==>
     CL_Rules_DefeqStuckExit mu eager env fuel d a b)
[CL_Rules_DefeqStuckExit_etaL:]
  (!(ty:CL_Expr) (bd:CL_Expr) (b:CL_Expr).
     CL_etaCertFueled mu eager env fuel d ty bd b = CL_Except_ok T ==>
     CL_Rules_DefeqStuckExit mu eager env fuel d (CL_Expr_lam ty bd) b)
[CL_Rules_DefeqStuckExit_etaR:]
  (!(ty:CL_Expr) (bd:CL_Expr) (a:CL_Expr).
     CL_etaCertFueled mu eager env fuel d ty bd a = CL_Except_ok T ==>
     CL_Rules_DefeqStuckExit mu eager env fuel d a (CL_Expr_lam ty bd))
End

Theorem stuck_lift_ok[local]:
  CL_liftFueled_CheckM what opt = CL_Except_ok r <=> opt = SOME r
Proof
  Cases_on ‘opt’ >> simp [CL_liftFueled_CheckM_def]
QED

(* Lean: ConLeche.Rules.defeqStuck_inv  Verify_Rules_DefEqStepInv.lean:217 *)
Theorem CL_Rules_defeqStuck_inv:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_defeqStuckFueled mu eager env fuel d a b = CL_Except_ok T ==>
    CL_Rules_DefeqStuckExit mu eager env fuel d a b
Proof
  rpt gen_tac >> Cases_on ‘a’ >> Cases_on ‘b’ >>
  simp [CL_defeqStuckFueled_def, CL_defeqStuck_CheckM_def,
        GSYM CL_stuckIrrelFueled_def, GSYM CL_defEqListFueled_def,
        GSYM CL_etaCertFueled_def, GSYM CL_isDefEqCore_def] >>
  TRY (irule CL_Rules_DefeqStuckExit_fallback >> NO_TAC) >>
  rpt strip_tac >>
  gvs [CL_Except_bind_ok, stuck_lift_ok, AllCaseEqs()] >>
  TRY (irule CL_Rules_DefeqStuckExit_fvar >> NO_TAC) >>
  TRY (irule CL_Rules_DefeqStuckExit_fallback >> first_assum ACCEPT_TAC) >>
  metis_tac [CL_Rules_DefeqStuckExit_rules]
QED
