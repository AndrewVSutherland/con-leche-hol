Theory CL3_Verify_EnvExt_Whnf_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level
  CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_ExprOps
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2
  CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4 CL3_Verify_EnvExt_Reads_5 CL3_Verify_EnvExt_Rel_1
  CL3_Verify_EnvExt_Rel_2 CL3_Verify_EnvExt_Rel_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.ResO  Verify_EnvExt_Whnf.lean:20 *)
Definition CL_Verify_ResO_def:
  (CL_Verify_ResO : CL_Env -> CL_Expr option -> bool) (env:CL_Env) (oo:CL_Expr option) <=>
    !(x:CL_Expr). oo = SOME x ==> CL_Verify_Res env x
End

(* Lean: ConLeche.Verify.resO_none  Verify_EnvExt_Whnf.lean:23 *)
Theorem CL_Verify_resO_none:
  !(env:CL_Env). CL_Verify_ResO env NONE
Proof
  simp [CL_Verify_ResO_def]
QED

(* Lean: ConLeche.Verify.natOpResult_cases  Verify_EnvExt_Whnf.lean:25 *)
Theorem CL_Verify_natOpResult_cases:
  !(c:CL_Name) (a:num) (b:num) (x:CL_Expr).
    CL_natOpResult c a b = SOME x ==>
    (?(n:num). x = CL_Expr_lit (CL_Literal_natVal n)) \/
    (c = CL_natBeqName \/ c = CL_natBleName) /\
    (x = CL_Expr_const CL_boolTrueName [] \/ x = CL_Expr_const CL_boolFalseName [])
Proof
  rw [CL_natOpResult_def] >>
  rpt (IF_CASES_TAC >> gvs []) >>
  gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Verify.nat_of_rawNatLit  Verify_EnvExt_Whnf.lean:56 *)
Theorem CL_Verify_nat_of_rawNatLit:
  !(env1:CL_Env) (w:CL_Expr) (n:num).
    CL_Verify_Res env1 w ==>
    CL_rawNatLitQ w = SOME n ==>
    IS_SOME (CL_Env_findQ env1 CL_natName) \/
    IS_SOME (CL_Env_findQ env1 CL_natZeroName) \/
    IS_SOME (CL_Env_findQ env1 CL_natSuccName)
Proof
  rpt gen_tac >> Cases_on `w` >>
  simp [CL_rawNatLitQ_def, CL_Verify_Res_def, CL_Expr_constsResolve_def] >-
   (rename1 `CL_rawNatLitQ (CL_Expr_const c us)` >> Cases_on `us` >>
    Cases_on `c = CL_natZeroName` >> gvs [CL_rawNatLitQ_def]) >>
  rename1 `CL_rawNatLitQ (CL_Expr_lit l)` >> Cases_on `l` >>
  simp [CL_rawNatLitQ_def, CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED

(* Lean: ConLeche.Verify.res_natOpResult  Verify_EnvExt_Whnf.lean:78 *)
Theorem CL_Verify_res_natOpResult:
  !(env1:CL_Env).
    CL_Verify_StoredFacts env1 ==>
    (!(c:CL_Name) (a:num) (b:num) (x:CL_Expr).
       IS_SOME (CL_Env_findQ env1 c) ==>
       IS_SOME (CL_Env_findQ env1 CL_natName) \/
       IS_SOME (CL_Env_findQ env1 CL_natZeroName) \/
       IS_SOME (CL_Env_findQ env1 CL_natSuccName) ==>
       CL_natOpResult c a b = SOME x ==>
       CL_Verify_Res env1 x)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  drule_then strip_assume_tac CL_Verify_natOpResult_cases >>
  gvs [CL_Verify_Res_def, CL_Expr_constsResolve_def, CL_Verify_StoredFacts_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Verify.andRescueSlots_ext  Verify_EnvExt_Whnf.lean:90 *)
Theorem CL_Verify_andRescueSlots_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    IS_SOME (CL_Env_findQ env1 CL_andName) ==>
    (!(ctor:CL_Name) (nP:num). CL_andRescueSlots env2 ctor nP <=> CL_andRescueSlots env1 ctor nP)
Proof
  rpt strip_tac >>
  `!j. CL_Env_findProjQ env2 CL_andName j = CL_Env_findProjQ env1 CL_andName j`
    by metis_tac [CL_Verify_EnvExt_findProj] >>
  simp [CL_andRescueSlots_def, CL_andRescueSlotsOf_def]
QED

(* Lean: ConLeche.Verify.projGuardRows_ext  Verify_EnvExt_Whnf.lean:118 *)
Theorem CL_Verify_projGuardRows_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(entry:CL_ProjEntry).
       IS_SOME (CL_Env_findQ env1 entry.ctor) ==>
       (!(us:CL_Level list).
          CL_projGuardRows (CL_Env_findQ env2) entry us = CL_projGuardRows (CL_Env_findQ env1) entry us))
Proof
  rpt strip_tac >>
  `CL_Env_findQ env2 entry.ctor = CL_Env_findQ env1 entry.ctor`
    by metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  simp [CL_projGuardRows_def]
QED

(* Lean: ConLeche.Verify.res_openPisAtFvars_body  Verify_EnvExt_Whnf.lean:124 *)
Theorem CL_Verify_res_openPisAtFvars_body:
  !(env1:CL_Env) (n:num) (e:CL_Expr) (i:num) (fvs:CL_Expr list) (b:CL_Expr).
    CL_Verify_Res env1 e ==> CL_openPisAtFvars n e i = SOME (fvs, b) ==> CL_Verify_Res env1 b
Proof
  gen_tac >> Induct_on `n` >> simp [CL_openPisAtFvars_def] >>
  gen_tac >> Cases_on `e` >>
  simp [CL_openPisAtFvars_def, CL_Verify_res_forall, AllCaseEqs()] >>
  rpt strip_tac >> gvs [] >> metis_tac [CL_Verify_res_open]
QED

(* Lean: ConLeche.Verify.res_projGuardRowsGo  Verify_EnvExt_Whnf.lean:143 *)
Theorem CL_Verify_res_projGuardRowsGo:
  !(env1:CL_Env) (k:num) (d:num) (r:CL_Expr) (rows:(num # CL_Expr) list).
    CL_Verify_Res env1 r ==>
    CL_projGuardRowsGo k d r = SOME rows ==>
    (!(row:num # CL_Expr). MEM row rows ==> CL_Verify_Res env1 (SND row))
Proof
  gen_tac >> Induct_on `k` >> rpt gen_tac >> Cases_on `r` >>
  simp [CL_projGuardRowsGo_def, CL_Verify_res_forall]
  >- (rpt strip_tac >> gvs []) >>
  IF_CASES_TAC >> simp [AllCaseEqs()] >> rpt strip_tac >> gvs [] >>
  metis_tac [CL_Verify_res_open]
QED

(* Lean: ConLeche.Verify.res_projGuardRows  Verify_EnvExt_Whnf.lean:177 *)
Theorem CL_Verify_res_projGuardRows:
  !(env1:CL_Env).
    CL_Verify_StoredFacts env1 ==>
    (!(entry:CL_ProjEntry) (us:CL_Level list) (rows:(num # CL_Expr) list).
       CL_projGuardRows (CL_Env_findQ env1) entry us = SOME rows ==>
       (!(row:num # CL_Expr). MEM row rows ==> CL_Verify_Res env1 (SND row)))
Proof
  simp [CL_projGuardRows_def, AllCaseEqs()] >> rpt strip_tac >> gvs [] >>
  metis_tac [CL_Verify_res_projGuardRowsGo, CL_Verify_res_openPisAtFvars_body,
             CL_Verify_res_inst, CL_Verify_StoredFacts_type]
QED

(* Lean: ConLeche.Verify.res_recFireComparands  Verify_EnvExt_Whnf.lean:192 *)
Theorem CL_Verify_res_recFireComparands:
  !(env1:CL_Env) (rl:CL_RecRule).
    (!(lvls:CL_Level list) (pins:CL_Expr list).
       rl.fire = CL_RecRuleFire_nested lvls pins ==> (!(p:CL_Expr). MEM p pins ==> CL_Verify_Res env1 p)) ==>
    (!(cnP:num) (rP:num) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list).
       (!(a:CL_Expr). MEM a args ==> CL_Verify_Res env1 a) ==>
       (!(a:CL_Expr).
          MEM a (SND (CL_recFireComparands rl cnP lps us cvjLps args rP)) ==> CL_Verify_Res env1 a))
Proof
  rpt strip_tac >> Cases_on `rl.fire` >>
  gvs [CL_recFireComparands_def, MEM_MAP] >>
  metis_tac [CL_Verify_res_take, CL_Verify_res_instSpine, CL_Verify_res_inst]
QED
