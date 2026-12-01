Theory CL3_Model_Inductives_TargetCallCarrier_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Prelude CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT_Kernel_Env CLT_SetTheory_Derive_Pt CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Env CLT_Verify_Denote CLT_Kernel_Expr CL_Kernel_Name_1
  CLT_Verify_Level CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_BlockRecTyShapeRun_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4 CL3_Verify_Level_1
  CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5
  CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10
  CL3_Model_NatEqs_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.memberHoles_ty  Model_Inductives_TargetCallCarrier.lean:52 *)
Theorem CL_Model_memberHoles_ty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (pp:CL_BlockShape).
          CL_Model_BlockMembersRun L envC (FST mpC) d pp ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (hv:'V list).
             (!(t:num).
                t < LENGTH (CL_BlockShape_formers pp) ==>
                CL_List_getD hv t (CL_SetTheory_pt L) =
                  CL_Semantics_interp L rho (FST mpC (CL_Model_BlockData_memberName d t) psi)) ==>
             (!(t:num).
                t < LENGTH (CL_BlockShape_formers pp) ==>
                (?(TT:CL_Term_Term).
                   CL_Verify_denote (FST mpC) envC psi 0
                     (CL_List_getD (CL_BlockShape_formers pp) t CL_instInhabitedConstantVal).type =
                     SOME TT /\
                   L.Mem (CL_List_getD hv t (CL_SetTheory_pt L)) (CL_Semantics_interp L rho TT))))))
Proof
  rpt strip_tac >>
  `oEL t (CL_BlockShape_formers pp) = SOME (EL t (CL_BlockShape_formers pp))`
    by simp [oEL_THM] >>
  qmatch_asmsub_abbrev_tac `oEL t (CL_BlockShape_formers pp) = SOME cv` >>
  `CL_Model_BlockData_memberName d t = cv.name /\
   (?caps. CL_Model_FormerInEnv L envC (FST mpC) cv caps) /\
   CL_Model_FormerData L envC (FST mpC) cv
     (d.nP + CL_Model_BlockData_nIdxAt d t) d.resSort (d.ppsM t)` by
    (qpat_x_assum `CL_Model_BlockMembersRun _ _ _ _ _` mp_tac >>
     simp [CL_Model_BlockMembersRun_def] >> metis_tac []) >>
  `CL_List_getD (CL_BlockShape_formers pp) t CL_instInhabitedConstantVal = cv`
    by simp [CL_List_getD_def, CL_Option_getD_def] >>
  `?TT. CL_Verify_denote (FST mpC) envC psi 0 cv.type = SOME TT` by
    (fs [CL_Model_FormerData_def] >> metis_tac []) >>
  qexists_tac `TT` >> simp [] >>
  metis_tac [CL_Model_FormerInEnv_mem]
QED

Theorem memberHoles_findIdx_go:
  !xs (p:'a -> bool) i t.
    CL_List_findIdxQ_go p xs i = SOME t ==>
    ?j. t = i + j /\ j < LENGTH xs /\ p (EL j xs)
Proof
  Induct >- simp [CL_List_findIdxQ_go_def] >>
  simp [CL_List_findIdxQ_go_def] >> rpt gen_tac >> IF_CASES_TAC >> simp [] >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `SUC j` >> simp [EL] >> decide_tac
QED

(* Lean: ConLeche.Model.memberHoles_names  Model_Inductives_TargetCallCarrier.lean:71 *)
Theorem CL_Model_memberHoles_names:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (pp:CL_BlockShape).
          CL_Model_BlockNamesOk d (CL_BlockShape_formers pp) ==>
          CL_Model_BlockMembersRun L envC (FST mpC) d pp ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (hvC:num -> 'V).
             (!(t:num).
                t < LENGTH (CL_BlockShape_formers pp) ==>
                hvC t = CL_Semantics_interp L rho (FST mpC (CL_Model_BlockData_memberName d t) psi)) ==>
             (!(n:CL_Name) (t:num).
                CL_List_findIdxQ (\(x:CL_Name). x = n) (CL_BlockShape_memberNames pp) = SOME t ==>
                t < LENGTH (MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers pp)) /\
                (?(ci:CL_ConstantInfo).
                   CL_Env_findQ envC n = SOME ci /\
                   LENGTH (MAP CL_Level_param (CL_BlockShape_lps pp)) =
                     LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
                   (!(sigma:num -> 'V).
                      CL_Semantics_interp L sigma
                        (FST mpC n
                           (CL_Level_substFn psi (CL_ConstantInfo_toConstantVal ci).levelParams
                              (MAP CL_Level_param (CL_BlockShape_lps pp)))) =
                        hvC t))))))
Proof
  rpt (GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  `t < LENGTH pp.members /\ (EL t pp.members).cvT.name = n` by
    (qpat_x_assum `CL_List_findIdxQ _ _ = SOME t` mp_tac >>
     simp [CL_List_findIdxQ_def] >>
     disch_then (mp_tac o MATCH_MP memberHoles_findIdx_go) >>
     simp [CL_BlockShape_memberNames_def] >> strip_tac >> gvs [EL_MAP]) >>
  `t < LENGTH (CL_BlockShape_formers pp)` by
    fs [CL_Model_BlockMembersRun_def] >>
  conj_tac >- simp [] >>
  qabbrev_tac `cv = EL t (CL_BlockShape_formers pp)` >>
  `oEL t (CL_BlockShape_formers pp) = SOME cv` by simp [oEL_THM, Abbr `cv`] >>
  `oEL t pp.members = SOME (EL t pp.members)` by simp [oEL_THM] >>
  `CL_Model_BlockData_memberName d t = cv.name /\
   CL_Model_BlockData_memberName d t = n /\
   cv.levelParams = CL_BlockShape_lps pp /\
   (?caps. CL_Model_FormerInEnv L envC (FST mpC) cv caps)` by
    (qpat_x_assum `CL_Model_BlockMembersRun _ _ _ _ _` mp_tac >>
     simp [CL_Model_BlockMembersRun_def] >> metis_tac []) >>
  `?cvS capsS. CL_Env_findQ envC cv.name = SOME (CL_ConstantInfo_indInfo cvS capsS) /\
               cvS.levelParams = cv.levelParams` by
    (fs [CL_Model_FormerInEnv_def, CL_Model_FormerDeclared_def] >> metis_tac []) >>
  qexists_tac `CL_ConstantInfo_indInfo cvS capsS` >>
  `n = cv.name /\ cvS.levelParams = CL_BlockShape_lps pp` by metis_tac [] >>
  asm_simp_tac bool_ss [CL_ConstantInfo_toConstantVal_def, LENGTH_MAP,
                        CL_Level_substFn_param_self] >>
  metis_tac [CL_Model_acval_interp_closed]
QED
