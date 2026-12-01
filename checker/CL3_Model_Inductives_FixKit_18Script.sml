Theory CL3_Model_Inductives_FixKit_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_ExprOps CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Kernel_Level CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CL_Semantics_Frame_1 CLT_Model_Currency CLT_Verify_Shift
  CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves CL3_Model_CtxOkKit_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_TypeChecker_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7
  CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10
  CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13
  CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16
  CL3_Model_Inductives_FixKit_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.teleBound_walk  Model_Inductives_FixKit.lean:1622 *)
Theorem CL_Model_teleBound_walk:
  !(env:CL_Env) (L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (w:num) (n:num) (d:num) (e:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr) (Delta:CL_Term_Term list) (tl:CL_Term_Term list).
          CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
          LENGTH tl = n ==>
          CL_Model_CtxOk L env (FST mp) psi d Delta e ==>
          CL_Expr_WScoped d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Expr_LeavesBounded e ==>
          (!(k:num) (a:CL_Expr).
             oEL k fvs = SOME a ==>
             CL_Verify_denote (FST mp) env psi (d + k) (CL_Expr_fvarTypeD a) =
               SOME (CL_List_getD tl k CL_Term_instInhabitedTerm)) ==>
          (!(k:num) (a:CL_Expr).
             oEL k fvs = SOME a ==>
             (?(FF:num) (t:CL_Expr) (u:CL_Level).
                CL_inferTypeCore CL_CheckMode_verified F env FF (d + k) (CL_Expr_fvarTypeD a) =
                  CL_Except_ok t /\
                CL_ensureSortCore CL_CheckMode_verified F env FF (d + k) t = CL_Except_ok u /\
                CL_Level_eval psi u <= w)) ==>
          (!(k:num).
             k < n ==>
             (!(rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (TAKE k tl) ++ Delta) rho ==>
                CL_Semantics_WellDenoted L rho (CL_List_getD tl k CL_Term_instInhabitedTerm) /\
                L.Mem (CL_Semantics_interp L rho (CL_List_getD tl k CL_Term_instInhabitedTerm))
                  (CL_SetTheory_univ L w)))))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> ntac 3 gen_tac >>
  Induct_on `n` >- simp [] >>
  rpt gen_tac >> rpt disch_tac >> gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  Cases_on `e` >> fs [Once CL_openPisAtFvars_def] >>
  rename1 `CL_Model_CtxOk L env (FST mp) psi d Delta (CL_Expr_forallE ty body)` >>
  Cases_on `CL_openPisAtFvars n (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) (d + 1)` >>
  gvs [] >>
  rename1 `CL_openPisAtFvars n (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) (d + 1) = SOME p` >>
  PairCases_on `p` >> gvs [] >>
  Cases_on `tl` >> gvs [] >>
  rename1 `CL_List_getD (t0::ts) k CL_Term_instInhabitedTerm` >>
  fs [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
  `CL_Expr_LeavesBounded ty /\ CL_Expr_LeavesBounded body` by
    (fs [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []) >>
  `CL_Model_CtxOk L env (FST mp) psi d Delta ty /\
   CL_Model_CtxOk L env (FST mp) psi d Delta body` by
    metis_tac [CL_Model_CtxOk_forallE_ty, CL_Model_CtxOk_forallE_body] >>
  `CL_Verify_denote (FST mp) env psi d ty = SOME t0` by
    (qpat_x_assum `!j a. oEL j _ = SOME a ==> CL_Verify_denote _ _ _ _ _ = _`
       (qspecl_then [`0`, `CL_Expr_fvar d ty`] mp_tac) >>
     simp [oEL_def, CL_Expr_fvarTypeD_def, CL_List_getD_def, CL_Option_getD_def]) >>
  `?FF t u.
     CL_inferTypeCore CL_CheckMode_verified F env FF d ty = CL_Except_ok t /\
     CL_ensureSortCore CL_CheckMode_verified F env FF d t = CL_Except_ok u /\
     CL_Level_eval psi u <= w` by
    (qpat_x_assum `!j a. oEL j _ = SOME a ==> ?FF t u. _`
       (qspecl_then [`0`, `CL_Expr_fvar d ty`] mp_tac) >>
     simp [oEL_def, CL_Expr_fvarTypeD_def]) >>
  `CL_Model_ClaimsAt L env (FST mp) psi FF` by metis_tac [CL_Model_claimsAt_of] >>
  `!r. CL_Semantics_Sat L Delta r ==>
       CL_Semantics_WellDenoted L r t0 /\
       L.Mem (CL_Semantics_interp L r t0) (CL_SetTheory_univ L (CL_Level_eval psi u))` by
    metis_tac [CL_Model_ClaimsAt_sortRow] >>
  Cases_on `k` >-
    (gvs [CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
     metis_tac [CL_SetTheory_univ_mono, CL_SetTheory_Subset_def]) >>
  `CL_Model_CtxOk L env (FST mp) psi (d + 1) (t0::Delta)
      (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    (irule CL_Model_CtxOk_open >> simp [] >>
     metis_tac [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_of_mem_univ]) >>
  `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) /\
   CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) /\
   CL_Expr_LeavesBounded (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    metis_tac [CL_Semantics_frame_open2] >>
  rename1 `CL_openPisAtFvars _ (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) (d + 1) = SOME (tail, out)` >>
  rename1 `CL_List_getD (t0::ts) (SUC kk) CL_Term_instInhabitedTerm` >>
  `!j a. oEL j tail = SOME a ==>
    CL_Verify_denote (FST mp) env psi (d + 1 + j) (CL_Expr_fvarTypeD a) =
      SOME (CL_List_getD ts j CL_Term_instInhabitedTerm)` by
    (rpt gen_tac >> disch_tac >>
     `d + SUC j = d + 1 + j` by decide_tac >>
     qpat_x_assum `!j a. oEL j (_::_) = SOME a ==> CL_Verify_denote _ _ _ _ _ = _`
       (qspecl_then [`SUC j`, `a`] mp_tac) >>
     simp [oEL_def, CL_List_getD_def]) >>
  `!j a. oEL j tail = SOME a ==>
    ?FF t u. CL_inferTypeCore CL_CheckMode_verified F env FF (d + 1 + j) (CL_Expr_fvarTypeD a) = CL_Except_ok t /\
             CL_ensureSortCore CL_CheckMode_verified F env FF (d + 1 + j) t = CL_Except_ok u /\
             CL_Level_eval psi u <= w` by
    (rpt gen_tac >> disch_tac >>
     `d + SUC j = d + 1 + j` by decide_tac >>
     qpat_x_assum `!j a. oEL j (_::_) = SOME a ==> ?FF t u. _`
       (qspecl_then [`SUC j`, `a`] mp_tac) >>
     simp [oEL_def]) >>
  qpat_x_assum `!d e fvs oo Delta tl. _`
    (qspecl_then [`d + 1`, `CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0`,
                  `tail`, `out`, `t0::Delta`, `ts`] mp_tac) >>
  simp [] >>
  disch_then (qspec_then `kk` mp_tac) >>
  simp [] >>
  disch_then (qspec_then `rho` mp_tac) >>
  qpat_x_assum `CL_Semantics_Sat L (REVERSE (TAKE (SUC kk) (t0::ts)) ++ Delta) rho`
    (assume_tac o REWRITE_RULE [TAKE_def, numTheory.NOT_SUC, SUC_SUB1, COND_CLAUSES,
                              REVERSE_DEF, GSYM APPEND_ASSOC, APPEND]) >>
  simp [CL_List_getD_def, oEL_def]
QED
