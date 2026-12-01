Theory CL3_Verify_Cached_GenRecC_29
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Cached_IndRec CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC
  CLT3_Kernel_Inductives_GenRec CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17
  CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_CheckerBase_1
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14
  CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17
  CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20
  CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23
  CL3_Verify_Cached_GenRecC_24 CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26
  CL3_Verify_Cached_GenRecC_27 CL3_Verify_Cached_GenRecC_28
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The bridge and cached spec introduce identical FueledM copies. *)
Theorem genRecCheck_fueled_copies[local]:
  CL3_Verify_Cached_GenRecC_28$CL_genRecCheck_FueledM =
  CL3_Verify_BridgeDecl_10$CL_genRecCheck_FueledM
Proof
  REWRITE_TAC [FUN_EQ_THM,
    CL3_Verify_Cached_GenRecC_28Theory.CL_genRecCheck_FueledM_def,
    CL3_Verify_BridgeDecl_10Theory.CL_genRecCheck_CheckM_def]
QED

(* Lean: ConLeche.Cached.genRecCheckS_run  Verify_Cached_GenRecC.lean:1044 *)
Theorem CL_Cached_genRecCheckS_run:
  !(env2:CL_Env).
    CL_EnvWF env2 ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list).
       (!(M:CL_TargetMajor). MEM M Ms0 ==> CL_Cached_ClassMajScoped p.nP M) ==>
       (!(block:CL_ConstantInfo list).
          (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_Expr_WScoped 0 cv.type) ==>
          (!(s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env2 s0 ==>
             (!(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (s':CL_Cached_CState).
                CL_Cached_genRecCheckC CL_CheckMode_verified (CL_mkFEnv env2) p nestedBit params tbl rd Ms0
                  block
                  s0 =
                  CL_Except_ok (out, s') ==>
                CL_Cached_CSOKF s' /\
                (?(FF:num).
                   CL_genRecCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env2) p
                     nestedBit
                     params
                     tbl
                     rd
                     Ms0
                     block =
                     CL_Except_ok out)))))
Proof
  rpt strip_tac
  >> `CL_Triple_CheckCM
        (CL_Cached_genRecCheckC CL_CheckMode_verified (CL_mkFEnv env2) p nestedBit params tbl rd Ms0 block)
        (\s. s = s0)
        (\v st. CL_Cached_CSOKF st /\ CL_Cached_Runs
          (CL_genRecCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env2)
            p nestedBit params tbl rd Ms0 block) v)`
     by (irule CL_Cached_genRecCheckS_spec >> simp [CL_Cached_ListAll_def, CL_Cached_TyClosed_def])
  >> qpat_x_assum `CL_Triple_CheckCM _ _ _` (mp_tac o REWRITE_RULE [CL_Triple_CheckCM_run])
  >> disch_then (qspecl_then [`out`,`s'`] mp_tac)
  >> simp [CL_Cached_Runs_def]
  >> strip_tac >> qexists_tac `FF`
  >> qspecl_then [`CL_CheckMode_verified`,`CL_mkFEnv env2`] mp_tac
       CL3_Verify_BridgeDecl_10Theory.CL_genRecCheck_datF
  >> simp [CL_FEnv_ok_mkFEnv]
  >> disch_then (qspecl_then [`p`,`nestedBit`,`params`,`tbl`,`rd`,`Ms0`,`block`,`FF`] assume_tac)
  >> pop_assum (assume_tac o REWRITE_RULE [GSYM genRecCheck_fueled_copies])
  >> fs []
QED

Theorem genRecCheck_classFeR_ok[local]:
  CL_FEnv_ok fe ==> CL_FEnv_ok (CL_classFeR p Ms cvGs cls fe)
Proof
  simp [CL_classFeR_def]
  >> `!xs m fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p m xs fe)` suffices_by simp []
  >> Induct >> simp [CL_consBlockRecsBareF_def]
  >> PairCases >> rw [CL_consBlockRecsBareF_def]
  >> first_x_assum irule >> simp [CL_FEnv_ok_push]
QED

(* Lean: ConLeche.Cached.genRecCheck_outShape  Verify_Cached_GenRecC.lean:1063 *)
Theorem CL_Cached_genRecCheck_outShape:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(env:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
       fe = CL_mkFEnv env ==>
       CL_genRecCheck_CheckM (CL_fueledOps mode FF) fe p nestedBit params tbl rd Ms0 block =
         CL_Except_ok out ==>
       (!(oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). MEM oo out ==> CL_LitShapeAt (FST oo)))
Proof
  rpt strip_tac
  >> qpat_x_assum `fe = CL_mkFEnv env` SUBST_ALL_TAC
  >> drule_all CL_genRecCheck_run
  >> simp [CL_GenStageRun_def]
  >> rpt strip_tac
  >> drule_all CL_classRecTysOk_run >> strip_tac
  >> `CL_FEnv_ok (CL_classFeR p (FST (SND x)) (SND (SND (SND (SND (SND x))))) rd.recCls (CL_mkFEnv env))`
     by simp [genRecCheck_classFeR_ok, CL_FEnv_ok_mkFEnv]
  >> drule_all CL_classRecsRulesOk_run >> strip_tac
  >> qpat_x_assum `MEM oo out` mp_tac >> simp [MEM_EL]
  >> disch_then (qx_choose_then `i` strip_assume_tac)
  >> `i < LENGTH p.recs` by fs [arithmeticTheory.MIN_LT]
  >> `oEL i p.recs = SOME (EL i p.recs)` by simp [oEL_EQ_EL]
  >> qpat_x_assum `!i rc. oEL i p.recs = SOME rc ==> _`
       (drule_then strip_assume_tac)
  >> `oEL i out = SOME oo` by simp [oEL_EQ_EL]
  >> qpat_x_assum `!i cvG c. oEL i _ = SOME cvG ==> _`
       (qspecl_then [`i`,`cvG`,`c`] mp_tac)
  >> (impl_tac >- first_assum ACCEPT_TAC)
  >> (impl_tac >- first_assum ACCEPT_TAC)
  >> disch_then (qx_choose_then `rhss` strip_assume_tac)
  >> `FST oo = cvG` by
       (qpat_x_assum `oEL i out = SOME (cvG,_)` (fn th =>
          qpat_x_assum `oEL i out = SOME oo` (fn ho =>
            mp_tac (AP_TERM (Term `FST : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) -> CL_ConstantVal`)
              (REWRITE_RULE [optionTheory.SOME_11] (TRANS (SYM ho) th)))))
        >> simp [])
  >> ASM_REWRITE_TAC []
  >> qpat_x_assum `CL_ClassRecTyRun _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_ClassRecTyRun_def])
  >> irule CL_classConstOk_litShapeAt
  >> metis_tac []
QED
