Theory CL3_Model_Cover_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_Name_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Install_1
  CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Cover_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CoverRel  Model_Cover.lean:343 *)
Definition CL_Model_CoverRel_def:
  CL_Model_CoverRel (L:'V CL_SetTheory_ops) (env:CL_Env) (env':CL_Env) mp mp' <=>
    (!(n:CL_Name) (ci:CL_ConstantInfo). CL_Env_findQ env n = SOME ci ==> CL_Env_findQ env' n = SOME ci) /\
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> mp' n = mp n) /\
    (!(psi:CL_Name -> num) (d:num) (e:CL_Expr) (ta:CL_Term_Term).
       CL_Verify_ConstsBound env e ==>
       CL_Verify_denote mp env psi d e = SOME ta ==>
       CL_Verify_denote mp' env' psi d e = SOME ta)
End

(* Lean: ConLeche.Model.CoverRel.refl  Model_Cover.lean:351 *)
Theorem CL_Model_CoverRel_refl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_CoverRel L env env (FST mp) (FST mp))
Proof
  simp [CL_Model_CoverRel_def]
QED

(* Lean: ConLeche.Model.CoverRel.trans  Model_Cover.lean:354 *)
Theorem CL_Model_CoverRel_trans:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env1:CL_Env) (env2:CL_Env) (env3:CL_Env) (m1:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env1 (FST m1) /\ CL_Model_EnvModelM L env1 (FST m1) (SND m1) ==>
       (!(m2:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env2 (FST m2) /\ CL_Model_EnvModelM L env2 (FST m2) (SND m2) ==>
          (!(m3:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             CL_Model_EnvModel L env3 (FST m3) /\ CL_Model_EnvModelM L env3 (FST m3) (SND m3) ==>
             CL_Model_CoverRel L env1 env2 (FST m1) (FST m2) ==>
             CL_Model_CoverRel L env2 env3 (FST m2) (FST m3) ==>
             CL_Model_CoverRel L env1 env3 (FST m1) (FST m3))))
Proof
  rpt strip_tac >>
  gvs [CL_Model_CoverRel_def] >>
  `!n. IS_SOME (CL_Env_findQ env1 n) ==> IS_SOME (CL_Env_findQ env2 n)` by
    metis_tac [IS_SOME_EXISTS] >>
  rpt strip_tac >> metis_tac [CL_Verify_ConstsBound_of_isSome]
QED

(* Lean: ConLeche.Model.CoverRel.addLfp  Model_Cover.lean:368 *)
Theorem CL_Model_CoverRel_addLfp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp') ==>
          CL_Model_CoverRel L env env' (FST mp) (FST mp') ==>
          (!(D:'V CL_Model_LfpDatum).
             CL_Model_LfpClause L (FST mp') D ==>
             CL_Model_LfpStored L env' D ==>
             CL_Model_LfpReads L (FST mp') env' D ==>
             CL_Model_LfpCtorReads L (FST mp') env' D ==>
             CL_Model_LfpCaps L env' D ==>
             CL_Model_CoverRel L env env' (FST mp) (FST (CL_Model_EnvModelM_addLfp L env' mp' D)))))
Proof
  simp [CL_Model_EnvModelM_addLfp_def]
QED

(* Lean: ConLeche.Model.LfpCover  Model_Cover.lean:373 *)
Definition CL_Model_LfpCover_def:
  CL_Model_LfpCover (L:'V CL_SetTheory_ops) (env:CL_Env) mp (ex:CL_Name list) <=>
    (!(n:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
       ~MEM n ex ==>
       n <> CL_quotName ==>
       (?(D:'V CL_Model_LfpDatum). MEM D mp /\ (?(mm:num). mm < D.k /\ CL_Model_LfpDatum_member D mm = n))) /\
    (!(D:'V CL_Model_LfpDatum). MEM D mp ==> ALL_DISTINCT D.names) /\
    (!(D:'V CL_Model_LfpDatum). MEM D mp ==> LENGTH D.names = D.k) /\
    (!(D:'V CL_Model_LfpDatum).
       MEM D mp ==>
       (!(mm:num).
          mm < D.k ==>
          (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
             caps.all = D.names))) /\
    (!(D:'V CL_Model_LfpDatum).
       MEM D mp ==> (!(mm:num). mm < D.k ==> ~MEM (CL_Model_LfpDatum_member D mm) ex)) /\
    (!(D:'V CL_Model_LfpDatum). MEM D mp ==> CL_Model_LfpOwn env D) /\
    (!(D:'V CL_Model_LfpDatum). MEM D mp ==> D.N = D.k)
End

(* Lean: ConLeche.Model.lfpCover_empty  Model_Cover.lean:391 *)
Theorem CL_Model_lfpCover_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> CL_Model_LfpCover L CL_Env_empty (SND (CL_Model_EnvModelM_empty L)) []
Proof
  simp [CL_Model_LfpCover_def, CL_Model_EnvModelM_empty_def,
        CL_Env_empty_def, CL_Env_findQ_def, FIND_thm]
QED

(* Lean: ConLeche.Model.LfpCover.member_find  Model_Cover.lean:402 *)
Theorem CL_Model_LfpCover_member_find:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps)))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
    (mp_tac o List.last o CONJUNCTS o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  disch_then (qspec_then `D` mp_tac) >> simp [CL_Model_LfpStored_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpCover.all_ne  Model_Cover.lean:408 *)
Theorem CL_Model_LfpCover_all_ne:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(mm:num).
                mm < D.k ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                   caps.all <> [])))))
Proof
  rpt strip_tac >> fs [CL_Model_LfpCover_def] >>
  `caps.all = D.names` by metis_tac [] >>
  `LENGTH D.names = D.k` by metis_tac [] >>
  `D.names = []` by metis_tac [] >>
  qpat_x_assum `D.names = []` (fn h =>
    qpat_x_assum `LENGTH D.names = D.k`
      (assume_tac o SYM o REWRITE_RULE [h,LENGTH])) >>
  fs [NOT_ZERO_LT_ZERO]
QED

(* Lean: ConLeche.Model.LfpCover.ext  Model_Cover.lean:420 *)
Theorem CL_Model_LfpCover_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp') ==>
          (!(ex:CL_Name list) (ex':CL_Name list).
             CL_Model_LfpCover L env (SND mp) ex ==>
             SND mp' = SND mp ==>
             (!(n:CL_Name) (ci:CL_ConstantInfo).
                CL_Env_findQ env n = SOME ci ==> CL_Env_findQ env' n = SOME ci) ==>
             (!(n:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env' n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                ~MEM n ex' ==>
                n <> CL_quotName ==>
                CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) /\ ~MEM n ex) ==>
             (!(n:CL_Name). MEM n ex' ==> MEM n ex \/ CL_Env_findQ env n = NONE) ==>
             (!(CC:CL_Name).
                IS_SOME (CL_Env_findQ env CC) ==>
                ~MEM CC ex ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv caps) ==> caps.all <> []) ==>
                CL_nestContainer (CL_Model_envCtx env') CC = CL_nestContainer (CL_Model_envCtx env) CC) ==>
             CL_Model_LfpCover L env' (SND mp') ex')))
Proof
  rpt strip_tac >> gvs [] >>
  `!D mm. MEM D (SND mp) /\ mm < D.k ==>
      ?cv caps. CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
        SOME (CL_ConstantInfo_indInfo cv caps)` by
    metis_tac [CL_Model_LfpCover_member_find] >>
  `!D mm cv caps. MEM D (SND mp) /\ mm < D.k /\
      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
        SOME (CL_ConstantInfo_indInfo cv caps) ==> caps.all <> []` by
    metis_tac [CL_Model_LfpCover_all_ne] >>
  qpat_x_assum `CL_Model_LfpCover _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_LfpCover_def]) >>
  PURE_REWRITE_TAC [CL_Model_LfpCover_def] >> rpt conj_tac >> rpt strip_tac
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- (`?cv0 caps0. CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
         SOME (CL_ConstantInfo_indInfo cv0 caps0)` by metis_tac [] >>
      `CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
         SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [SOME_11, CL_ConstantInfo_11] >>
      metis_tac [])
  >- (`?cv0 caps0. CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
         SOME (CL_ConstantInfo_indInfo cv0 caps0)` by metis_tac [] >>
      metis_tac [NOT_SOME_NONE])
  >- (`!c. c < D.k ==>
         CL_nestContainer (CL_Model_envCtx env') (CL_Model_LfpDatum_member D c) =
         CL_nestContainer (CL_Model_envCtx env) (CL_Model_LfpDatum_member D c)` by
        (rpt strip_tac >>
         `?cv0 caps0. CL_Env_findQ env (CL_Model_LfpDatum_member D c) =
            SOME (CL_ConstantInfo_indInfo cv0 caps0)` by metis_tac [] >>
         metis_tac [IS_SOME_DEF]) >>
      metis_tac [CL_Model_LfpOwn_mono])
  >- metis_tac []
QED

Theorem CL_Model_Cover_findQ_cons[local]:
  !env c n.
    CL_Env_findQ <| consts := c :: env.consts; tables := env.tables |> n =
    if CL_ConstantInfo_name c = n then SOME c else CL_Env_findQ env n
Proof
  simp [CL_Env_findQ_def, FIND_thm]
QED

Theorem CL_Model_Cover_ctorEntry_isSome[local]:
  !CC c. IS_SOME (CL_Model_ctorEntry CC c) ==>
    ?cv nPc nF iT. c = CL_ConstantInfo_ctorInfo cv nPc nF iT
Proof
  rpt gen_tac >> Cases_on `c` >> simp [CL_Model_ctorEntry_def]
QED

(* Lean: ConLeche.Model.LfpCover.cons  Model_Cover.lean:462 *)
Theorem CL_Model_LfpCover_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
          CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') (SND mp') ==>
          (!(ex:CL_Name list) (ex':CL_Name list).
             CL_Model_LfpCover L env (SND mp) ex ==>
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             SND mp' = SND mp ==>
             (!(n:CL_Name). MEM n ex ==> MEM n ex') ==>
             (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                c0 = CL_ConstantInfo_indInfo cv caps ==>
                CL_ConstantInfo_name c0 = CL_quotName \/ MEM (CL_ConstantInfo_name c0) ex') ==>
             (!(n:CL_Name). MEM n ex' ==> MEM n ex \/ n = CL_ConstantInfo_name c0) ==>
             (!(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
                c0 = CL_ConstantInfo_ctorInfo cv nPc nF iT ==>
                (!(CC:CL_Name).
                   IS_SOME (CL_Model_ctorEntry CC c0) ==>
                   MEM CC ex \/
                   (?(cv1:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv1 caps) /\ caps.all = []))) ==>
             CL_Model_LfpCover L <| consts := (c0 :: env.consts) ; tables := env.tables |> (SND mp') ex')))
Proof
  rpt strip_tac >>
  `!n cv caps.
     CL_Env_findQ <| consts := c0 :: env.consts; tables := env.tables |> n =
       SOME (CL_ConstantInfo_indInfo cv caps) ==>
     ~MEM n ex' ==> n <> CL_quotName ==>
     CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) /\ ~MEM n ex` by
    (simp [CL_Model_Cover_findQ_cons] >>
     rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []) >>
  `!n. MEM n ex' ==> MEM n ex \/ CL_Env_findQ env n = NONE` by metis_tac [] >>
  `!CC. IS_SOME (CL_Env_findQ env CC) ==> ~MEM CC ex ==>
    (!cv caps. CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv caps) ==>
               caps.all <> []) ==>
    CL_nestContainer (CL_Model_envCtx <| consts := c0 :: env.consts; tables := env.tables |>) CC =
    CL_nestContainer (CL_Model_envCtx env) CC` by
    (rpt strip_tac >> irule CL_Model_nestContainer_cons >> simp [] >>
     Cases_on `CL_Model_ctorEntry CC c0` >> simp [] >>
     `IS_SOME (CL_Model_ctorEntry CC c0)` by simp [] >>
     metis_tac [CL_Model_Cover_ctorEntry_isSome]) >>
  `!n ci. CL_Env_findQ env n = SOME ci ==>
     CL_Env_findQ <| consts := c0 :: env.consts; tables := env.tables |> n = SOME ci` by
    metis_tac [CL_Env_findQ_cons_of_fresh] >>
  qpat_x_assum `CL_SetTheory L` (fn hL =>
    mp_tac (Q.SPECL [`env`, `<| consts := c0 :: env.consts; tables := env.tables |>`, `mp`]
      (MATCH_MP CL_Model_LfpCover_ext hL))) >>
  impl_tac >- simp [] >>
  disch_then (qspec_then `mp'` mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`ex`, `ex'`] mp_tac) >>
  simp []
QED

Theorem CL_Model_Cover_member_EL[local]:
  !D:'V CL_Model_LfpDatum. !mm.
    mm < LENGTH D.names ==> CL_Model_LfpDatum_member D mm = EL mm D.names
Proof
  simp [CL_Model_LfpDatum_member_def, CL_List_getD_def,
        oEL_THM, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.LfpCover.addLfp  Model_Cover.lean:502 *)
Theorem CL_Model_LfpCover_addLfp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(D:'V CL_Model_LfpDatum).
             CL_Model_LfpClause L (FST mp) D ==>
             CL_Model_LfpStored L env D ==>
             CL_Model_LfpReads L (FST mp) env D ==>
             CL_Model_LfpCtorReads L (FST mp) env D ==>
             CL_Model_LfpCaps L env D ==>
             ALL_DISTINCT D.names ==>
             LENGTH D.names = D.k ==>
             (!(mm:num).
                mm < D.k ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                   caps.all = D.names)) ==>
             CL_Model_LfpOwn env D ==>
             D.N = D.k ==>
             CL_Model_LfpCover L env (SND (CL_Model_EnvModelM_addLfp L env mp D))
               (FILTER (\(x:CL_Name). ~MEM x D.names) ex))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_LfpCover _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_LfpCover_def]) >>
  PURE_REWRITE_TAC [CL_Model_EnvModelM_addLfp_def, CL_Model_LfpCover_def,
                    SND, MEM, MEM_FILTER] >>
  rpt conj_tac
  >- (rpt strip_tac >> Cases_on `MEM n D.names`
      >- (qpat_x_assum `MEM n D.names` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
          qexists_tac `D` >> simp [] >> metis_tac [CL_Model_Cover_member_EL]) >>
      metis_tac [])
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- (`!mm. mm < D.k ==> MEM (CL_Model_LfpDatum_member D mm) D.names` by
        (rpt strip_tac >> `mm < LENGTH D.names` by fs [] >>
         simp [CL_Model_Cover_member_EL, EL_MEM]) >>
      metis_tac [])
  >- metis_tac []
  >- metis_tac []
QED

(* Lean: ConLeche.Model.LfpCover.addLfp_to  Model_Cover.lean:550 *)
Theorem CL_Model_LfpCover_addLfp_to:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list) (ex'':CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(D:'V CL_Model_LfpDatum).
             CL_Model_LfpClause L (FST mp) D ==>
             CL_Model_LfpStored L env D ==>
             CL_Model_LfpReads L (FST mp) env D ==>
             CL_Model_LfpCtorReads L (FST mp) env D ==>
             CL_Model_LfpCaps L env D ==>
             ALL_DISTINCT D.names ==>
             LENGTH D.names = D.k ==>
             (!(mm:num).
                mm < D.k ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                   caps.all = D.names)) ==>
             CL_Model_LfpOwn env D ==>
             FILTER (\(x:CL_Name). ~MEM x D.names) ex = ex'' ==>
             D.N = D.k ==>
             CL_Model_LfpCover L env (SND (CL_Model_EnvModelM_addLfp L env mp D)) ex'')))
Proof
  rpt strip_tac >>
  qpat_x_assum `FILTER _ ex = ex''` (SUBST1_TAC o SYM) >>
  metis_tac [CL_Model_LfpCover_addLfp]
QED
