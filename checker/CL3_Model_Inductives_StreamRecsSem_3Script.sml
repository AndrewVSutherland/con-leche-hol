Theory CL3_Model_Inductives_StreamRecsSem_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Term_Syntax CL_Semantics_Sat_1 CLT_Kernel_CoreDefs
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Model_Env_Laws CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CLT_Model_Env_EnvModel CLT_Kernel_Inductives_IotaEq CLT3_Kernel_CheckerBase CLT_Model_Currency
  CLT_Verify_Shift CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Verify_Denote_TeleOpen_1 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2 CL3_Model_IndStageKit_1
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_DeclCheck_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IndTele_1
  CL3_Model_IndPointKit_1 CL3_Model_CtxOkKit_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Model_Tiers_1
  CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_StreamRecsSem_1
  CL3_Model_Inductives_StreamRecsSem_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


(* Lean: ConLeche.Model.storedTy_sem  Model_Inductives_StreamRecsSem.lean:357 *)
Theorem CL_Model_storedTy_sem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (rec:CL_Name) (lps:CL_Name list) (n:num) (SS:CL_Expr) (G:CL_Expr).
          CL_recTyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env) rec lps n SS G =
            CL_Except_ok () ==>
          CL_Expr_looseBVarsBounded 0 G ==>
          (!(phi:CL_Name -> num). ?(TG:CL_Term_Term). CL_Verify_denote (FST mp) env phi 0 G = SOME TG) ==>
          (!(phi:CL_Name -> num) (TG:CL_Term_Term).
             CL_Verify_denote (FST mp) env phi 0 G = SOME TG ==>
             (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho TG)) ==>
          (!(phi:CL_Name -> num).
             ?(TS:CL_Term_Term) (TG:CL_Term_Term).
               CL_Verify_denote (FST mp) env phi 0 SS = SOME TS /\
               CL_Verify_denote (FST mp) env phi 0 G = SOME TG /\
               (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho TS) /\
               (!(rho:num -> 'V). CL_Model_TEqAt L n rho TS TG) /\
               (!(rP:num) (pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
                  rP < n ==>
                  CL_Expr_stripPis rP SS = SOME (pre, rest) ==>
                  CL_Expr_stripPis (n - rP) rest = SOME (idx, body) ==>
                  CL_motiveLevelQ pre (n - rP - 1) body = SOME u ==>
                  (!(rho:num -> 'V) (ws:CL_Term_Term list) (restS:CL_Term_Term).
                     LENGTH ws = n ==>
                     CL_Model_TeleFitPA L rho TS ws restS ==>
                     L.Mem (CL_Semantics_interp L rho restS) (CL_SetTheory_univ L (CL_Level_eval phi u)))))))
Proof
  rpt strip_tac >>
  qspecl_then [`CL_fueledOps CL_CheckMode_verified FF`, `CL_mkFEnv env`]
    mp_tac CL_recTyCheck_inv >>
  simp [CL_FEnv_ok_mkFEnv] >>
  disch_then (qspecl_then [`rec`, `lps`, `n`, `SS`, `G`] mp_tac) >>
  simp [CL_fueledOps_def, CL_mkFEnv_def, CL_FEnv_ofParts_def] >>
  strip_tac >>
  `CL_Model_ClaimsAt L env (FST mp) phi FF` by metis_tac [CL_Model_claimsAt_of] >>
  `CL_Expr_WScoped 0 SS` by metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
  `CL_Expr_fvarLeaves SS = []` by metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  `CL_Expr_LeavesBounded SS` by simp [CL_Expr_LeavesBounded_def] >>
  `CL_Model_CtxOk L env (FST mp) phi 0 [] SS` by metis_tac [CL_Model_CtxOk_nil] >>
  `?TS. CL_Verify_denote (FST mp) env phi 0 SS = SOME TS` by
    metis_tac [CL_Model_acceptedReads_of] >>
  `?TG. CL_Verify_denote (FST mp) env phi 0 G = SOME TG` by metis_tac [] >>
  `!rho. CL_Model_WellDenotedTy L rho TS` by
    (rpt gen_tac >> simp [CL_Model_WellDenotedTy_def] >>
     `CL_Semantics_WellDenoted L rho TS /\
      L.Mem (CL_Semantics_interp L rho TS) (CL_SetTheory_univ L (CL_Level_eval phi u))` by
       metis_tac [CL_Model_ClaimsAt_sortRow, CL_Semantics_Sat_nil] >>
     metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  `!rho. CL_Model_WellDenotedTy L rho TG` by metis_tac [] >>
  `?GS RS. CL_Model_PiTeleAV n TS GS RS /\
     CL_Model_Opened L env (FST mp) phi n SS sfvs srest GS RS` by
    metis_tac [CL_Model_opened_of, CL_Model_WellDenotedTy_def] >>
  `?GG RG. CL_Model_PiTeleAV n TG GG RG /\
     CL_Model_Opened L env (FST mp) phi n G gfvs grest GG RG` by
    metis_tac [CL_Model_opened_of, CL_Model_WellDenotedTy_def] >>
  `!i. i < n ==> ?a b. oEL i sfvs = SOME a /\ oEL i gfvs = SOME b /\
     CL_isDefEqCore CL_CheckMode_verified F env FF i (CL_Expr_fvarTypeD a)
       (CL_Expr_fvarTypeD b) = CL_Except_ok T` by
    (rpt strip_tac >>
     qspecl_then [`CL_fueledOps CL_CheckMode_verified FF`, `env`, `rec`, `sfvs`, `gfvs`, `n`, `0`]
       mp_tac CL_recDomsAt_inv >>
     simp [CL_fueledOps_def] >>
     disch_then (qspec_then `i` mp_tac) >> simp []) >>
  `!i. i <= n ==>
     (!rho. CL_Semantics_Sat L (DROP (n-i) GS) rho <=>
            CL_Semantics_Sat L (DROP (n-i) GG) rho) /\
     (i < n ==> !rho. CL_Semantics_Sat L (DROP (n-i) GS) rho ==>
        CL_Semantics_interp L rho (CL_List_getD GS (n-1-i) CL_Term_instInhabitedTerm) =
        CL_Semantics_interp L rho (CL_List_getD GG (n-1-i) CL_Term_instInhabitedTerm))` by
    (qspec_then `L` mp_tac CL_Model_paramFrames >> simp [] >>
     disch_then (qspecl_then [`env`, `phi`, `FST mp`] mp_tac) >> simp [] >>
     disch_then (qspec_then `FF` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`n`, `0`, `G`, `SS`, `gfvs`, `sfvs`, `grest`, `srest`, `GG`, `GS`, `RG`, `RS`] mp_tac) >>
     simp []) >>
  `!rho. CL_Semantics_Sat L GS rho <=> CL_Semantics_Sat L GG rho` by
    (qpat_x_assum `!i. i <= n ==> (!rho. CL_Semantics_Sat L (DROP (n-i) GS) rho <=> _) /\ _` (qspec_then `n` mp_tac) >> simp []) >>
  qpat_x_assum `CL_Model_Opened _ _ _ _ _ SS _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_Opened_def]) >>
  qpat_x_assum `CL_Model_Opened _ _ _ _ _ G _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_Opened_def]) >>
  `CL_Model_CtxOk L env (FST mp) phi n GS srest` by
    (qpat_x_assum `!i. i <= n ==> !x. _ ==> _ ==> CL_Model_CtxOk _ _ _ _ _ (DROP _ GS) _`
       (qspec_then `n` mp_tac) >> simp []) >>
  `CL_Model_CtxOk L env (FST mp) phi n GG grest` by
    (qpat_x_assum `!i. i <= n ==> !x. _ ==> _ ==> CL_Model_CtxOk _ _ _ _ _ (DROP _ GG) _`
       (qspec_then `n` mp_tac) >> simp []) >>
  sg `CL_Model_CtxOk L env (FST mp) phi n GG srest`
    >- (qspec_then `L` (fn th => first_assum (fn h => mp_tac (MP th h))) CL_Model_CtxOk_transfer >>
     disch_then (qspecl_then [`env`, `FST mp`] (fn th => first_assum (fn h => mp_tac (MP th h)))) >>
     disch_then (qspecl_then [`phi`, `n`, `GS`, `GG`, `srest`]
       (fn th => first_assum (fn h => mp_tac (MP th h)))) >>
     disch_then (fn th => first_assum (fn h => mp_tac (MP th h))) >>
     impl_tac >- simp [] >>
     disch_then irule >> rpt strip_tac >>
     `p < n` by fs [oEL_THM, AllCaseEqs()] >>
     `n - (n - 1 - p) = p + 1 /\ n - 1 - (n - 1 - p) = p /\
      n - 1 - p < n /\ n - 1 - p <= n` by decide_tac >>
     `CL_Semantics_Sat L GS rho` by simp [] >>
     `CL_Semantics_Sat L (DROP (p + 1) GS) (\j. rho (j + (p + 1)))` by
       (irule CL_Semantics_Sat_drop >> simp []) >>
     qpat_x_assum `!i. i <= n ==> (!rho. CL_Semantics_Sat L (DROP (n-i) GS) rho <=> _) /\ _` (qspec_then `n - 1 - p` mp_tac) >>
     disch_then (fn th => first_assum (fn h => mp_tac (CONJUNCT2 (MP th h)))) >>
     disch_then (fn th => first_assum (fn h => mp_tac (MP th h))) >>
     disch_then (qspec_then `\j. rho (j + (p + 1))` mp_tac) >>
     qpat_x_assum `n - (n - 1 - p) = p + 1` (fn h1 =>
     qpat_x_assum `n - 1 - (n - 1 - p) = p` (fn h2 =>
     qpat_x_assum `oEL p GS = SOME A1` (fn h3 =>
     qpat_x_assum `oEL p GG = SOME A2` (fn h4 =>
       PURE_REWRITE_TAC [h1, h2, h3, h4, CL_List_getD_def,
                         CL_Option_getD_def, option_case_def, ADD_ASSOC])))) >>
     CONV_TAC (DEPTH_CONV BETA_CONV) >>
     disch_then (fn th => first_assum (fn h => ACCEPT_TAC (MP th (PURE_REWRITE_RULE [ADD_ASSOC] h))))) >>
  `!rho. CL_Semantics_Sat L GS rho ==> CL_Model_WellDenotedTy L rho RS` by
    (qspec_then `L` mp_tac CL_Model_piTeleAV_residue_ty >> simp [] >>
     disch_then (qspecl_then [`n`, `TS`, `GS`, `RS`] mp_tac) >> simp [] >>
     disch_then (qspec_then `[]` mp_tac) >> simp []) >>
  `!rho. CL_Semantics_Sat L GG rho ==> CL_Model_WellDenotedTy L rho RG` by
    (qspec_then `L` mp_tac CL_Model_piTeleAV_residue_ty >> simp [] >>
     disch_then (qspecl_then [`n`, `TG`, `GG`, `RG`] mp_tac) >> simp [] >>
     disch_then (qspec_then `[]` mp_tac) >> simp []) >>
  `!rho. CL_Semantics_Sat L GG rho ==> CL_Semantics_interp L rho RS = CL_Semantics_interp L rho RG` by
    (qspec_then `L` mp_tac CL_Model_ClaimsAt_defEqRow >> simp [] >>
     disch_then (qspecl_then [`env`, `phi`, `FST mp`] mp_tac) >> simp [] >>
     disch_then (qspec_then `FF` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`n`, `srest`, `grest`, `GG`, `RS`, `RG`] mp_tac) >> simp [] >>
     metis_tac []) >>
  qexistsl_tac [`TS`, `TG`] >> simp [] >> conj_tac
  >- (qspec_then `L` mp_tac CL_Model_tEqAt_of_tele >> simp [] >>
      disch_then (qspecl_then [`n`, `TS`, `GS`, `RS`] mp_tac) >> simp [] >>
      disch_then (qspecl_then [`TG`, `GG`, `RG`] mp_tac) >> simp [] >>
      disch_then (qspec_then `[]` mp_tac) >> simp [CL_Semantics_Sat_nil] >>
      disch_then irule >> rpt strip_tac >>
      qpat_x_assum `!i. i <= n ==> (!rho. CL_Semantics_Sat L (DROP (n-i) GS) rho <=> _) /\ _` (qspec_then `i` mp_tac) >>
      impl_tac >- decide_tac >>
      disch_then (fn th =>
        qspec_then `sigma` mp_tac (CONJUNCT1 th) >>
        mp_tac (CONJUNCT2 th)) >>
      simp []) >>
  rpt strip_tac >>
  rename1 `CL_motiveLevelQ pre _ body = SOME w` >>
  `n - 1 + 1 = n /\ rP <= n - 1 /\ n - 1 - rP + 1 = n - rP /\
     n - 1 - rP = n - rP - 1` by decide_tac >>
  `CL_inferTypeCore CL_CheckMode_verified F env FF n srest = CL_Except_ok (CL_Expr_sort w) /\
   CL_ensureSortCore CL_CheckMode_verified F env FF n (CL_Expr_sort w) = CL_Except_ok w` by
    (qspecl_then [`env`, `FF`, `SS`, `st`, `n - 1`, `rP`, `sfvs`, `srest`, `pre`, `idx`, `rest`, `body`, `w`]
       mp_tac CL_Model_storedMotive_sort >> simp []) >>
  `restS = CL_Term_Term_instSeq ws (n - 1) RS` by metis_tac [CL_Model_teleFitPA_rest_eq] >>
  `!i. i < n ==>
       L.Mem (CL_Semantics_interp L rho (CL_List_getD ws i CL_Term_instInhabitedTerm))
         (CL_Semantics_interp L (CL_Model_chain L rho (TAKE i ws))
           (CL_List_getD GS (n - 1 - i) CL_Term_instInhabitedTerm))` by
    (qspec_then `L` mp_tac CL_Model_teleFitPA_to_chain >> simp [] >>
     disch_then (qspecl_then [`n`, `TS`, `GS`, `RS`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`ws`, `rho`, `restS`] mp_tac) >> simp []) >>
  `CL_Semantics_Sat L GS (CL_Model_chain L rho ws)` by
    (let fun use_h th = first_assum (fn h => mp_tac (MP th h)) in
       qspec_then `L` use_h CL_Model_sat_of_tower >>
       disch_then (qspecl_then [`n`, `TS`, `GS`, `RS`] use_h) >>
       disch_then (qspecl_then [`ws`, `rho`] use_h) >>
       disch_then (fn th => first_assum (fn h => ACCEPT_TAC (MP th h)))
     end) >>
  `CL_Semantics_interp L rho restS = CL_Semantics_interp L (CL_Model_chain L rho ws) RS` by
    (qspec_then `L` mp_tac CL_Model_interp_instSeq >> simp [] >>
     disch_then (qspecl_then [`ws`, `RS`, `rho`] mp_tac) >> simp []) >>
  pop_assum SUBST1_TAC >>
  `CL_Semantics_Sat L GG (CL_Model_chain L rho ws)` by
    (qpat_assum `!r. CL_Semantics_Sat L GS r <=> CL_Semantics_Sat L GG r`
       (qspec_then `CL_Model_chain L rho ws`
          (fn th => first_assum (fn h => ACCEPT_TAC (MP (fst (EQ_IMP_RULE th)) h))))) >>
  qspec_then `L` mp_tac CL_Model_ClaimsAt_sortRow >> simp [] >>
  disch_then (qspecl_then [`env`, `phi`, `FST mp`] mp_tac) >> simp [] >>
  disch_then (qspec_then `FF` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`n`, `srest`, `CL_Expr_sort w`, `w`, `GS`, `RS`] mp_tac) >> simp [] >>
  disch_then (qspec_then `CL_Model_chain L rho ws` mp_tac) >> simp [] >>
  qpat_assum `!r. CL_Semantics_Sat L GG r ==> CL_Semantics_interp L r RS = CL_Semantics_interp L r RG`
    (qspec_then `CL_Model_chain L rho ws` mp_tac) >>
  simp []
QED
