Theory CL3_Model_Env_CanonCrest_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_PropWhen CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs
  CLT_Kernel_CoreDefs CLT_Semantics_Interp CLT3_Kernel_Inductives_StructParts CLT_Semantics_Tower_TowerKit
  CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_SetTheory_Core CL_Verify_EnvWF_1 CLT_Model_Env_EnvModel
  CLT_Verify_Denote CL_Verify_Shift_1 CL_Semantics_Kit_1 CLT_Verify_Denote_VClosed
  CLT_Verify_Inductives_NestedRead CL_Verify_Denote_Shift_2 CLT_Verify_EnvWF CLT_Kernel_Level
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Reading_Levels_1 CL3_Model_Env_CanonCrest_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem canoncrest_stored_bound:
  CL_Model_EnvModel L env f /\ CL_Env_findQ env n = SOME ci ==>
  CL_Verify_ConstsBound env (CL_ConstantInfo_toConstantVal ci).type
Proof
  metis_tac [CL_Model_EnvModel_def, CL_Env_findQ_mem, CL_Verify_envWF_constsBound]
QED

Theorem canoncrest_stored_read:
  CL_Model_EnvModelM L env f ds /\ CL_Env_findQ env n = SOME ci ==>
  !psi. ?ta. CL_Verify_denote f env psi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ta
Proof
  rw [CL_Model_EnvModelM_def] >> metis_tac [CL_Env_findQ_mem]
QED

(* Lean: ConLeche.Model.EnvModelM.lfp_ok_transport  Model_Env_CanonCrest.lean:118 *)
Theorem CL_Model_EnvModelM_lfp_ok_transport:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (acval':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          (!(n:CL_Name) (ci:CL_ConstantInfo).
             CL_Env_findQ env n = SOME ci ==>
             (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
                ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
             CL_Env_findQ env' n = SOME ci) ==>
          (!(n:CL_Name) (ci:CL_ConstantInfo).
             CL_Env_findQ env n = SOME ci ==>
             (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
                ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
             acval' n = FST mp n) ==>
          (!(psi:CL_Name -> num) (d:num) (e:CL_Expr) (ta:CL_Term_Term).
             CL_Verify_ConstsBound env e ==>
             CL_Verify_denote (FST mp) env psi d e = SOME ta ==>
             CL_Verify_denote acval' env' psi d e = SOME ta) ==>
          (!(D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             CL_Model_LfpClause L acval' D /\
             CL_Model_LfpStored L env' D /\
             CL_Model_LfpReads L acval' env' D /\
             CL_Model_LfpCtorReads L acval' env' D /\
             CL_Model_LfpCaps L env' D)))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `!n cv caps. CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
     CL_Env_findQ env' n = SOME (CL_ConstantInfo_indInfo cv caps) /\ acval' n = FST mp n` by
    (rpt gen_tac >> disch_tac >> conj_tac >-
       (qpat_x_assum `!n ci. _ ==> _ ==> CL_Env_findQ env' n = SOME ci`
         (qspecl_then [`n`,`CL_ConstantInfo_indInfo cv caps`] mp_tac) >>
        simp [CL_ConstantInfo_distinct]) >>
     qpat_x_assum `!n ci. _ ==> _ ==> acval' n = _`
       (qspecl_then [`n`,`CL_ConstantInfo_indInfo cv caps`] mp_tac) >>
     simp [CL_ConstantInfo_distinct]) >>
  `!n cv nP nF iT. CL_Env_findQ env n = SOME (CL_ConstantInfo_ctorInfo cv nP nF iT) ==>
     CL_Env_findQ env' n = SOME (CL_ConstantInfo_ctorInfo cv nP nF iT) /\ acval' n = FST mp n` by
    (rpt gen_tac >> disch_tac >> conj_tac >-
       (qpat_x_assum `!n ci. _ ==> _ ==> CL_Env_findQ env' n = SOME ci`
         (qspecl_then [`n`,`CL_ConstantInfo_ctorInfo cv nP nF iT`] mp_tac) >>
        simp [CL_ConstantInfo_distinct]) >>
     qpat_x_assum `!n ci. _ ==> _ ==> acval' n = _`
       (qspecl_then [`n`,`CL_ConstantInfo_ctorInfo cv nP nF iT`] mp_tac) >>
     simp [CL_ConstantInfo_distinct]) >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _` (fn th =>
    assume_tac th >>
    (List.last (CONJUNCTS (REWRITE_RULE [CL_Model_EnvModelM_def] th))
      |> qspec_then `D` mp_tac)) >> simp [] >> strip_tac >> rpt conj_tac >|
  [`(!mm. mm < D.k ==>
          acval' (CL_Model_LfpDatum_member D mm) = FST mp (CL_Model_LfpDatum_member D mm)) /\
     (!c. c < D.N ==> !j. j < D.nctors c ==> acval' (D.ctorName c j) = FST mp (D.ctorName c j))` by
     (fs [CL_Model_LfpStored_def] >> metis_tac []) >>
   irule CL_Model_LfpClause_congr >> simp [] >> metis_tac [],
   fs [CL_Model_LfpStored_def] >> metis_tac [],
   fs [CL_Model_LfpReads_def] >> rpt strip_tac >>
   qpat_x_assum `!mm. mm < D.k ==> ?cv caps. _`
     (qspec_then `mm` mp_tac) >> simp [] >> strip_tac >>
   `CL_Verify_ConstsBound env cv.type` by
     metis_tac [canoncrest_stored_bound, CL_ConstantInfo_toConstantVal_def] >>
   qexistsl_tac [`cv`,`caps`] >> rpt conj_tac >> metis_tac [],
   fs [CL_Model_LfpCtorReads_def] >> rpt strip_tac >>
   qpat_x_assum `!c. c < D.k ==> !j. _` (qspec_then `c` mp_tac) >> simp [] >>
   disch_then (qspec_then `j` mp_tac) >> simp [] >> strip_tac >>
   qexistsl_tac [`cv`,`nPc`,`nF`,`iT`] >>
   `CL_Verify_ConstsBound env cv.type /\
    !psi. ?ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta` by
      metis_tac [canoncrest_stored_bound, canoncrest_stored_read, CL_ConstantInfo_toConstantVal_def] >>
   rpt conj_tac >|
   [metis_tac [],
    simp [],
    metis_tac [],
    rpt strip_tac >>
    qpat_x_assum `!psi. ?ta. _` (qspec_then `psi` strip_assume_tac) >>
    `CL_Verify_denote acval' env' psi 0 cv.type = SOME ta` by metis_tac [] >>
    fs [] >> metis_tac [],
    qexists_tac `A` >> simp [] >>
    `CL_Model_CanonOf cv.type A` by (rw [CL_Model_CanonOf_def] >> metis_tac []) >>
    `CL_Verify_ConstsBound env A` by metis_tac [CL_Model_canonOf_constsBound] >>
    rpt strip_tac >>
    qpat_x_assum `!psi. LENGTH _ = _ /\ _` (qspec_then `psi` strip_assume_tac) >>
    simp [] >> metis_tac []],
   fs [CL_Model_LfpCaps_def] >> metis_tac []]
QED

Theorem canoncrest_const_wf:
  CL_EnvWF env /\ CL_Env_findQ env n = SOME ci ==> CL_ConstWF env ci
Proof
  metis_tac [CL_EnvWF_def, CL_Env_findQ_mem]
QED

Theorem canoncrest_const_type_mem:
  CL_Model_EnvModelM L env f ds /\ CL_Env_findQ env n = SOME ci /\
  CL_Verify_denote f env psi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ta ==>
  L.Mem (CL_Semantics_interp L rho (f n psi)) (CL_Semantics_interp L rho ta)
Proof
  strip_tac >>
  qabbrev_tac `ty = (CL_ConstantInfo_toConstantVal ci).type` >>
  `MEM ci env.consts` by metis_tac [CL_Env_findQ_mem] >>
  `CL_ConstantInfo_name ci = n` by metis_tac [CL_Env_findQ_name] >>
  fs [CL_Model_EnvModelM_def, Abbr `ty`] >> metis_tac []
QED

(* Lean: ConLeche.Model.EnvModelM.lfpReads  Model_Env_CanonCrest.lean:177 *)
Theorem CL_Model_EnvModelM_lfpReads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum). MEM D (SND mp) ==> CL_Model_LfpReads L (FST mp) env D))
Proof
  rw [CL_Model_EnvModelM_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.EnvModelM.member_mem_tower  Model_Env_CanonCrest.lean:183 *)
Theorem CL_Model_EnvModelM_member_mem_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V) (sigma:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (FST mp (CL_Model_LfpDatum_member D mm) psi))
                  (CL_Semantics_interp L sigma
                     (CL_Semantics_mkPisAV (D.pars mm psi ++ D.ids mm psi) (CL_Term_Term_sort (D.w psi))))))))
Proof
  rpt strip_tac >>
  `CL_Model_LfpReads L (FST mp) env D` by metis_tac [CL_Model_EnvModelM_lfpReads] >>
  fs [CL_Model_LfpReads_def] >>
  first_x_assum (qspec_then `mm` mp_tac) >> simp [] >> strip_tac >>
  qpat_x_assum `!psi. ?ta. _` (qspec_then `psi` strip_assume_tac) >>
  `CL_ConstWF env (CL_ConstantInfo_indInfo cv caps)` by
    metis_tac [canoncrest_const_wf, CL_Model_EnvModel_def] >>
  fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Term_Term_bvarsBelow 0 ta` by
    metis_tac [CL_Verify_denote_bvarsBelow, CL_Model_EnvModel_def,
               CL_Expr_WScoped_of_not_hasFvar] >>
  `L.Mem (CL_Semantics_interp L rho (FST mp (CL_Model_LfpDatum_member D mm) psi))
     (CL_Semantics_interp L rho ta)` by
    (irule canoncrest_const_type_mem >> simp [CL_ConstantInfo_toConstantVal_def] >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  metis_tac [CL_Semantics_interp_closed]
QED

(* Lean: ConLeche.Model.EnvModelM.tower_congr  Model_Env_CanonCrest.lean:202 *)
Theorem CL_Model_EnvModelM_tower_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                   (!(q:CL_Name). MEM q cv.levelParams ==> psi1 q = psi2 q) ==>
                   (!(sigma:num -> 'V).
                      CL_Semantics_interp L sigma
                        (CL_Semantics_mkPisAV (D.pars mm psi1 ++ D.ids mm psi1)
                           (CL_Term_Term_sort (D.w psi1))) =
                        CL_Semantics_interp L sigma
                          (CL_Semantics_mkPisAV (D.pars mm psi2 ++ D.ids mm psi2)
                             (CL_Term_Term_sort (D.w psi2)))))))))
Proof
  rpt strip_tac >>
  `CL_Model_LfpReads L (FST mp) env D` by metis_tac [CL_Model_EnvModelM_lfpReads] >>
  fs [CL_Model_LfpReads_def] >>
  first_x_assum (qspec_then `mm` mp_tac) >> simp [] >> strip_tac >>
  qpat_x_assum `!psi. ?ta. _` (fn th =>
    qspec_then `psi1` strip_assume_tac th >> qspec_then `psi2` strip_assume_tac th) >>
  `CL_ConstWF env (CL_ConstantInfo_indInfo cv caps)` by
    metis_tac [canoncrest_const_wf, CL_Model_EnvModel_def] >>
  fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Verify_denote (FST mp) env psi1 0 cv.type =
   CL_Verify_denote (FST mp) env psi2 0 cv.type` by
    (irule CL_Model_denote_params_ext >> metis_tac []) >>
  fs [] >> metis_tac []
QED
