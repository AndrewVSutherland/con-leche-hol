Theory CL3_Verify_Inductives_BlockWF_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Verify_EnvWF CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT_Kernel_Level CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.envWF_consBlockRecsR  Verify_Inductives_BlockWF.lean:461 *)
Theorem CL_envWF_consBlockRecsR:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env).
    CL_EnvWF env ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==>
       ~CL_Expr_hasFvar (FST r).type /\
       CL_Expr_allLevelParamsDefined (FST r).levelParams (FST r).type /\
       CL_Expr_constsResolve env (FST r).type /\
       CL_Expr_looseBVarsBounded 0 (FST r).type /\
       (!(rhs:CL_Expr).
          MEM rhs (FST (SND r)) ==>
          ~CL_Expr_hasFvar rhs /\
          CL_Expr_allLevelParamsDefined (FST r).levelParams rhs /\
          CL_Expr_constsResolve
            (CL_consBlockRecsBare q 0
               (MAP
                  (\(r1:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                     (FST r1, FST (SND (SND r1))))
                  rs)
               env)
            rhs /\
          CL_Expr_looseBVarsBounded 0 rhs)) ==>
    (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL j rs = SOME r ==>
       (!(rl:CL_RecRule).
          MEM rl (SND (R j r)) ==>
          MEM rl.rhs (FST (SND r)) /\
          (!(lvls:CL_Level list) (pins:CL_Expr list).
             rl.fire = CL_RecRuleFire_nested lvls pins ==>
             CL_NestedRead (\(x:CL_Expr). CL_Expr_constsResolve env x) (FST r).levelParams (FST r).type
               (CL_BlockShape_majorIdxAt q j)
               (CL_BlockShape_rulePrefixAt q j)
               (LENGTH pins)
               lvls
               pins))) ==>
    (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL j rs = SOME r ==>
       (!(rl:CL_RecRule).
          MEM rl (SND (R j r)) ==>
          CL_BlockShape_rulePrefixAt q j <= CL_BlockShape_majorIdxAt q j /\
          IS_SOME (CL_Expr_stripLams (CL_BlockShape_rulePrefixAt q j + rl.nfields) rl.rhs))) ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_LitShapeAt (FST r)) ==>
    CL_EnvWF (CL_consBlockRecsR R q 0 rs env)
Proof
  let
    val mem_cases =
      disch_then (mp_tac o MATCH_MP CL_mem_consBlockRecsR) >>
      simp [] >> strip_tac >| [ALL_TAC,gvs []]
  in
    rpt gen_tac >> rpt disch_tac >>
    ‘!n. IS_SOME (CL_Env_findQ env n) ==>
         IS_SOME (CL_Env_findQ (CL_consBlockRecsR R q 0 rs env) n)’
      by simp [CL_findQ_consBlockRecsR_le] >>
    ‘!n. IS_SOME (CL_Env_findQ
         (CL_consBlockRecsBare q 0
           (MAP (\r. (FST r,FST (SND (SND r)))) rs) env) n) ==>
         IS_SOME (CL_Env_findQ (CL_consBlockRecsR R q 0 rs env) n)’
      by metis_tac [CL_findQ_consBlockRecsR_of_bare] >>
    fs [CL_EnvWF_def] >> rpt conj_tac
    >- (gen_tac >> mem_cases
        >- metis_tac [CL_ConstWF_mono]
        >> ‘MEM r rs’ by metis_tac [oEL_EQ_EL,EL_MEM] >>
        qpat_x_assum ‘!x. MEM x rs ==> ~CL_Expr_hasFvar _ /\ _’
          (qspec_then ‘r’ mp_tac) >> simp [] >> strip_tac >>
        simp [CL_ConstWF_def,CL_ConstantInfo_toConstantVal_def] >> conj_tac
        >- metis_tac [CL_Expr_constsResolve_of_find]
        >> gen_tac >> disch_tac >>
        qpat_x_assum ‘!j x. oEL j rs = SOME x ==> !rl. _ ==> MEM _ _ /\ _’
          (qspecl_then [‘j’,‘r’] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspec_then ‘r'’ mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        strip_tac >>
        qpat_x_assum ‘!rhs. MEM rhs (FST (SND r)) ==> _’
          (qspec_then ‘r'.rhs’ mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        strip_tac >> simp [] >> conj_tac
        >- metis_tac [CL_Expr_constsResolve_of_find]
        >> rpt strip_tac >>
        qpat_x_assum ‘!lvls pins. r'.fire = _ ==> _’
          (qspecl_then [‘lvls’,‘pins’] mp_tac) >>
        simp [CL_NestedRead_def] >> metis_tac [CL_Expr_constsResolve_of_find])
    >- (gen_tac >> mem_cases
        >- metis_tac []
        >> ‘MEM r rs’ by metis_tac [oEL_EQ_EL,EL_MEM] >>
        qpat_x_assum ‘!x. MEM x rs ==> CL_LitShapeAt (FST x)’
          (qspec_then ‘r’ mp_tac) >>
        simp [CL_LitShapeAt_def] >>
        disch_then (fn h => match_mp_tac h) >>
        simp [CL_ConstantInfo_toConstantVal_def])
    >- (simp [CL_consBlockRecsR_tables] >> metis_tac [CL_TableWF_mono])
    >- (gen_tac >> mem_cases >- metis_tac [] >> simp [CL_IndWF_def])
    >- (gen_tac >> mem_cases >- metis_tac [] >> simp [CL_CtorWF_def])
    >- (gen_tac >> mem_cases >- metis_tac [] >>
        simp [CL_RuleWF_def] >> metis_tac [ADD_COMM])
  end
QED
