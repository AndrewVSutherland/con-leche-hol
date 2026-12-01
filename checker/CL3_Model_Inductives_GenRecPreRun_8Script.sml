Theory CL3_Model_Inductives_GenRecPreRun_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_GenRec CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT_Term_Syntax CLT_Kernel_Level CLT_Kernel_Name
  CLT_Semantics_Interp CLT3_Kernel_Inductives_FieldTele CLT_Kernel_Basis_Names CLT_Kernel_ExprOps
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_ExprOps CLT_Verify_Level
  CLT_Model_Currency CL_Verify_Level_1 CLT_Verify_Denote CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2
  CL3_Model_Inductives_GenRecStage_1 CL3_Model_Inductives_GenRecStage_2 CL3_Model_Inductives_GenRecStage_3
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetOutRows_2 CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_TargetClass_1
  CL3_Model_Inductives_TargetClass_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_TargetOutIdx_1
  CL3_Model_Inductives_TargetOutIdx_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2 CL3_Model_Inductives_GenRecPreRun_1
  CL3_Model_Inductives_GenRecPreRun_2 CL3_Model_Inductives_GenRecPreRun_3 CL3_Model_Inductives_GenRecPreRun_4
  CL3_Model_Inductives_GenRecPreRun_5 CL3_Model_Inductives_GenRecPreRun_6 CL3_Model_Inductives_GenRecPreRun_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val gen_run_spec = Q.SPECL
  [`CL_CheckMode_verified`,`FF`,`CL_mkFEnv env1`,`env1`,
   `CL_mkFEnv envC`,`p`,`nb`,`pos`,`block`,`out`,`R`];
val gen_pre_spec = Q.SPECL [`FF`,`env1`,`envC`,`p`,`nb`,`pos`,`block`,`out`,`R`];

Theorem genRun_oEL_mem[local]:
  !xs n x. oEL n xs = SOME x ==> MEM x xs
Proof
  simp [oEL_EQ_EL,MEM_EL] >> metis_tac []
QED

(* Lean: ConLeche.Model.genRun_cls_lt  Model_Inductives_GenRecPreRun.lean:636 *)
Theorem CL_Model_genRun_cls_lt:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    !(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
      CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
      (!(c:num). c < LENGTH (CL_tgtRs out) ==> CL_Model_genClsOf (FST (SND R)) c < LENGTH (FST (SND (SND (SND (SND (SND (SND (SND R)))))))))
Proof
  rpt strip_tac >>
  first_assum (mp_tac o MATCH_MP (gen_pre_spec CL_Model_genRun_at)) >>
  disch_then (qspec_then `c` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  drule (gen_run_spec CL_GenRecRun_keys_length) >> strip_tac >>
  mp_tac (gen_run_spec CL_GenRecRun_majors) >>
  simp [CL_FEnv_ok_mkFEnv] >> strip_tac >>
  qpat_x_assum `CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_GenRecRun_def]) >>
  drule CL_classesNfs_run >> strip_tac >>
  first_assum (mp_tac o MATCH_MP CL_classRead_recCls_motive) >>
  disch_then (qspec_then `cls` mp_tac) >>
  impl_tac >-
    (qpat_assum `oEL c (FST (SND R)).recCls = SOME cls`
      (ACCEPT_TAC o MATCH_MP genRun_oEL_mem)) >>
  strip_tac >> drule CL_Model_motiveSlot_lt_classesR >>
  fs [CL_ClassRead_classes_def]
QED

(* CL_Model_TgtOutCls_outsideInst (TargetOutRows_2) is stated in a theory that does not have
   TargetClass_2 among its ancestors, so its CL_Model_TgtOutCls is a free variable (the theorem
   holds for every value of it).  We use it only at the real constant. *)
val oi = let
  val th = CL_Model_TgtOutCls_outsideInst
  val c = prim_mk_const {Name = "CL_Model_TgtOutCls", Thy = "CL3_Model_Inductives_TargetClass_2"}
  val fv = filter (fn v => fst (dest_var v) = "CL_Model_TgtOutCls") (free_vars (concl th))
in INST (map (fn v => v |-> inst (match_type (type_of c) (type_of v)) c) fv) th end;

(* Lean: ConLeche.Model.genRun_outW  Model_Inductives_GenRecPreRun.lean:648 *)
Theorem CL_Model_genRun_outW:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
       !(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
         CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
         (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
            CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
            (!(c:num).
               c < LENGTH (CL_tgtRs out) ==>
               (CL_Model_tgtMajor out c).member = NONE ==>
               (!(D:'V CL_Model_LfpDatum) (mm:num) (cvI:CL_ConstantVal).
                  CL_Model_TgtOutCls L envC (SND mpC) (CL_Model_tgtMajor out c) D mm cvI ==>
                  (!(psi:CL_Name -> num) (rho':num -> 'V) (vs:'V list).
                     CL_Semantics_SpineFit L rho' (D.pars mm (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) ++ D.ids mm (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls)) vs ==>
                     D.w (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) = CL_Level_eval psi p.resSort /\
                     EXISTS (\(x:CL_TargetMajor). IS_NONE x.member) (FST (SND (SND (SND (SND (SND R)))))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  first_assum (mp_tac o MATCH_MP (gen_pre_spec CL_Model_genRun_at)) >>
  disch_then (qspec_then `c` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  first_assum (mp_tac o MATCH_MP (gen_pre_spec CL_Model_genRun_cls_lt)) >>
  disch_then (qspec_then `c` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  first_assum (mp_tac o MATCH_MP (gen_pre_spec CL_Model_genRun_class)) >>
  disch_then (qspec_then `cls` mp_tac) >> impl_tac >- gvs [] >> strip_tac >>
  qpat_x_assum `CL_Model_tgtMajor out c = _` mp_tac >>
  asm_simp_tac std_ss [CL_List_getD_def, CL_Option_getD_def] >> strip_tac >>
  qpat_x_assum `CL_Model_tgtMajor out c = _` (fn th => fs [th]) >>
  conj_tac >~ [`EXISTS _ _`]
  >- (simp [EXISTS_MEM] >> qexists_tac `M0` >> simp [] >>
      metis_tac [genRun_oEL_mem]) >>
  qpat_x_assum `CL_ClassMajorRun _ _ _ _ _ _ _ _`
    (assume_tac o REWRITE_RULE [CL_ClassMajorRun_def]) >>
  drule CL_targetMajorOf_run >> strip_tac >>
  drule_all CL_TargetMajorRun_outside_facts >> strip_tac >>
  `CL_Model_TgtOutCls L envC (SND mpC) M0 D mm cvI` by fs [CL_Model_TgtOutCls_def] >>
  qspec_then `L` mp_tac oi >> asm_simp_tac std_ss [] >>
  disch_then (qspecl_then [`envC`,`mpC`] mp_tac) >> asm_simp_tac std_ss [] >>
  disch_then drule >> disch_then drule >> strip_tac >>
  qpat_x_assum `(M0.nIdx,sI) = _` (strip_assume_tac o SIMP_RULE std_ss [PAIR_EQ]) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qpat_assum `CL_Model_FormerRead _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_FormerRead_def]) >>
  qpat_x_assum `!psi. ?ab u. _`
    (qspec_then `CL_Level_substFn psi cvI.levelParams M0.lvls` strip_assume_tac) >>
  qspec_then `L` mp_tac CL_Model_FormerRead_sort_eq >> asm_simp_tac std_ss [] >>
  disch_then (qspecl_then [`envC`,`mpC`] mp_tac) >> asm_simp_tac std_ss [] >>
  disch_then drule >> disch_then drule >> disch_then drule >> strip_tac >>
  drule_all CL_Model_instPis_sort_of_read >> strip_tac >>
  drule CL_Level_isEquiv_sound >> disch_then (qspec_then `psi` assume_tac) >>
  gvs []
QED
