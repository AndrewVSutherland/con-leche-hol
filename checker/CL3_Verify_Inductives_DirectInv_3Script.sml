Theory CL3_Verify_Inductives_DirectInv_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Verify_EnvWF
  CLT_Kernel_Level CLT3_Kernel_Inductives_SumInstall CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SumCtorRun.envWF_cons  Verify_Inductives_DirectInv.lean:536 *)
Theorem CL_SumCtorRun_envWF_cons:
  !(mode:CL_CheckMode) (env0:CL_Env) (env1:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (cvTa:CL_ConstantVal) (cvCa:CL_ConstantVal) (nF:num) (FF:num) (sorts:CL_Level list).
    CL_SumCtorRun mode FF env0 env1 TT lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts ==>
    (!(env:CL_Env).
       CL_EnvWF env ==>
       CL_Expr_constsResolve env cvCa.type ==>
       CL_EnvWF
         <| consts := (CL_ConstantInfo_ctorInfo cvCa nP nF TT :: env.consts) ; tables := env.tables |>)
Proof
  rpt strip_tac >>
  drule CL_direct_sum_ctor_typeWF >> strip_tac >>
  drule CL_SumCtorRun_head >> strip_tac >>
  irule CL_envWF_cons_ctor >> metis_tac []
QED

(* Lean: ConLeche.consSumCtors_find?_none  Verify_Inductives_DirectInv.lean:547 *)
Theorem CL_consSumCtors_findQ_none:
  !(nP:num) (TT:CL_Name) (n:CL_Name) (ctorList:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_Env_findQ (CL_consSumCtors nP TT ctorList env) n = NONE ==> CL_Env_findQ env n = NONE
Proof
  ntac 3 gen_tac >> Induct_on `ctorList` >> simp [CL_consSumCtors_def] >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (drule_then mp_tac) >>
  simp [CL_Env_findQ_def, FIND_thm] >> rw []
QED

(* Lean: ConLeche.envWF_consSumCtors  Verify_Inductives_DirectInv.lean:561 *)
Theorem CL_envWF_consSumCtors:
  !(nP:num) (TT:CL_Name) (ctorList:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_ConstantVal # num).
       MEM c ctorList ==>
       ~CL_Expr_hasFvar (FST c).type /\
       CL_Expr_allLevelParamsDefined (FST c).levelParams (FST c).type /\
       CL_Expr_constsResolve env (FST c).type /\
       CL_Expr_looseBVarsBounded 0 (FST c).type /\
       CL_LitShapeAt (FST c) /\
       (?(us:CL_Level list). CL_Expr_getAppFn (CL_Expr_piResult (FST c).type) = CL_Expr_const TT us)) ==>
    CL_EnvWF (CL_consSumCtors nP TT ctorList env)
Proof
  ntac 2 gen_tac >> Induct_on `ctorList`
  >- simp [CL_consSumCtors_def] >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  simp [CL_consSumCtors_def] >> first_x_assum irule >> conj_tac
  >~ [`CL_EnvWF <| consts := _; tables := _ |> `]
  >- (rename1 `CL_EnvWF <| consts := CL_ConstantInfo_ctorInfo (FST hd) _ _ _ :: _;
                          tables := _ |>` >>
      irule CL_envWF_cons_ctor >>
      qpat_x_assum `!c. MEM c (_ :: _) ==> _` (qspec_then `hd` mp_tac) >>
      simp [] >> metis_tac []) >>
  gen_tac >> rename1 `MEM entry _ ==> _` >> disch_tac >>
  qpat_x_assum `!c. MEM c (_ :: _) ==> _` (qspec_then `entry` mp_tac) >>
  simp [] >> metis_tac [CL_Expr_constsResolve_mono]
QED

(* Lean: ConLeche.sumRules_getElem  Verify_Inductives_DirectInv.lean:582 *)
Theorem CL_sumRules_getElem:
  !(ctorList:(CL_ConstantVal # num) list) (rhss:CL_Expr list) (r:CL_RecRule).
    MEM r (CL_sumRules ctorList rhss) ==>
    (?(i:num) (rhs:CL_Expr) (ctor:CL_ConstantVal # num).
       oEL i rhss = SOME rhs /\ oEL i ctorList = SOME ctor /\ r.rhs = rhs /\ r.nfields = SND ctor)
Proof
  Induct_on `ctorList`
  >- simp [CL_sumRules_def] >>
  gen_tac >> Cases_on `rhss`
  >- simp [CL_sumRules_def] >>
  rw [CL_sumRules_def]
  >- (qexists_tac `0` >> simp [oEL_def]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac `SUC i` >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.sumRules_mem  Verify_Inductives_DirectInv.lean:597 *)
Theorem CL_sumRules_mem:
  !(ctorList:(CL_ConstantVal # num) list) (rhss:CL_Expr list) (r:CL_RecRule).
    MEM r (CL_sumRules ctorList rhss) ==>
    MEM r.rhs rhss /\ (!(lvls:CL_Level list) (pins:CL_Expr list). r.fire <> CL_RecRuleFire_nested lvls pins)
Proof
  Induct_on `ctorList`
  >- simp [CL_sumRules_def] >>
  gen_tac >> Cases_on `rhss` >>
  rw [CL_sumRules_def] >>
  simp [CL_RecRule_accessors, CL_RecRuleFire_distinct] >> metis_tac []
QED
