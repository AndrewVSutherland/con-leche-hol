Theory CL3_Model_Inductives_BlockStageRec_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr
  CLT3_Kernel_Inductives_BlockShape CLT_Verify_Denote CL3_Verify_Denote_EnvExtend_1
  CL3_Verify_Denote_EnvExtend_2 CL3_Verify_Denote_EnvExtend_3 CL3_Verify_Denote_EnvExtend_4
  CL3_Verify_Denote_EnvExtend_5 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Denote_AcvalCongr_1 CL3_Model_Inductives_BlockStageRec_1
  CL3_Model_Inductives_BlockStageRec_2 CL3_Model_Inductives_BlockStageRec_3
  CL3_Model_Inductives_BlockStageRec_4 CL3_Model_Inductives_BlockStageRec_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.guardOk_mono  Model_Inductives_BlockStageRec.lean:584 *)
Theorem CL_Model_guardOk_mono:
  !(envA:CL_Env) (envB:CL_Env) (n:CL_Name) (f:CL_ConstantInfo option -> bool).
    ~f NONE ==>
    (!(n1:CL_Name) (c:CL_ConstantInfo). CL_Env_findQ envA n1 = SOME c ==> CL_Env_findQ envB n1 = SOME c) ==>
    f (CL_Env_findQ envA n) ==>
    f (CL_Env_findQ envB n)
Proof
  rpt strip_tac >> Cases_on `CL_Env_findQ envA n` >> gvs[] >> metis_tac[]
QED

(* Lean: ConLeche.Model.natLitSupported_mono_of_keep  Model_Inductives_BlockStageRec.lean:594 *)
Theorem CL_Model_natLitSupported_mono_of_keep:
  !(envA:CL_Env) (envB:CL_Env).
    (!(n:CL_Name) (c:CL_ConstantInfo). CL_Env_findQ envA n = SOME c ==> CL_Env_findQ envB n = SOME c) ==>
    CL_natLitSupported envA ==>
    CL_natLitSupported envB
Proof
  rw[CL_natLitSupported_def] >>
  irule CL_Model_guardOk_mono >>
  simp[CL_natIndOk_def, CL_natZeroOk_def, CL_natSuccOk_def] >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.strLitSupported_mono_of_keep  Model_Inductives_BlockStageRec.lean:603 *)
Theorem CL_Model_strLitSupported_mono_of_keep:
  !(envA:CL_Env) (envB:CL_Env).
    (!(n:CL_Name) (c:CL_ConstantInfo). CL_Env_findQ envA n = SOME c ==> CL_Env_findQ envB n = SOME c) ==>
    CL_strLitSupported envA ==>
    CL_strLitSupported envB
Proof
  rw[CL_strLitSupported_def] >-
    metis_tac[CL_Model_natLitSupported_mono_of_keep] >>
  irule CL_Model_guardOk_mono >>
  simp[CL_stringTyOk_def, CL_stringOfListTyOk_def, CL_listTyOk_def,
       CL_listNilTyOk_def, CL_listConsTyOk_def, CL_charTyOk_def,
       CL_charOfNatTyOk_def] >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.denote_consBlockRecsR_mono  Model_Inductives_BlockStageRec.lean:618 *)
Theorem CL_Model_denote_consBlockRecsR_mono:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acvC:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
    (!(n:CL_Name).
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> n <> (FST r).name) ==>
       acv n = acvC n) ==>
    (!(psi:CL_Name -> num) (d:num) (e:CL_Expr).
       CL_Verify_ConstsBound envC e ==>
       (!(ea:CL_Term_Term).
          CL_Verify_denote acvC envC psi d e = SOME ea ==>
          CL_Verify_denote acv (CL_consBlockRecsR R q 0 rs envC) psi d e = SOME ea))
Proof
  rpt strip_tac >>
  qabbrev_tac `envR = CL_consBlockRecsR R q 0 rs envC` >>
  `!n c. CL_Env_findQ envC n = SOME c ==> CL_Env_findQ envR n = SOME c` by
    (qunabbrev_tac `envR` >> match_mp_tac CL_Model_findQ_consBlockRecsR_keep >> simp[]) >>
  `CL_Verify_FindPreserved envC envR` by
    fs[CL_Verify_FindPreserved_def] >>
  `CL_Verify_LitGuardsMono envC envR` by
    (simp[CL_Verify_LitGuardsMono_def] >> conj_tac >-
       (match_mp_tac (Q.SPECL [`envC`,`envR`] CL_Model_natLitSupported_mono_of_keep) >> simp[]) >>
     match_mp_tac (Q.SPECL [`envC`,`envR`] CL_Model_strLitSupported_mono_of_keep) >> simp[]) >>
  `envR.tables = envC.tables` by simp[Abbr`envR`, CL_consBlockRecsR_tables] >>
  `!sn i entry. CL_Env_findProjQ envC sn i = SOME entry ==>
                CL_Env_findProjQ envR sn i = SOME entry` by
    (qspecl_then [`envC`,`envR`] mp_tac CL_Verify_findProjQ_mono_of_tables >> simp[]) >>
  `!n. IS_SOME (CL_Env_findQ envC n) ==> acv n = acvC n` by
    (rpt strip_tac >> first_x_assum match_mp_tac >> rpt strip_tac >>
     gvs[IS_SOME_DEF]) >>
  `CL_Verify_denote acv envC psi d e = SOME ea` by
    (qspecl_then [`envC`,`psi`,`acv`,`acvC`] mp_tac CL_Verify_denote_acval_congr >>
     simp[] >> disch_then (qspecl_then [`d`,`e`] SUBST1_TAC) >> simp[]) >>
  qspecl_then [`envC`,`envR`,`acv`,`psi`] mp_tac CL_Verify_denote_envExtend_mono >>
  simp[] >> disch_then (qspecl_then [`d`,`e`] mp_tac) >> simp[]
QED
