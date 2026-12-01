Theory CL3_Model_Inductives_PosDerivMono_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CLT_SetTheory_Core CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_Env CLT_Rules_Rel CLT_Kernel_Level
  CL_Kernel_Name_1 CLT_Model_Rules_Inputs CLT_Term_Syntax CLT3_Kernel_Inductives_FieldTele CLT_Kernel_ExprOps
  CLT_Model_Env_EnvModel CLT_Model_Rules_Motive CLT_Verify_Level CLT_SetTheory_Derive_LfpFam CLT_Verify_Shift
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Verify_InferLeaves CLT_Semantics_Interp CLT_Term_Subst
  CLT_Semantics_Sat CL_Verify_Shift_2 CL_Verify_Denote_Lemmas_1 CLT_Model_Currency
  CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3
  CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3
  CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5 CL3_Verify_Inductives_PosDerivInv_6
  CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
  CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13
  CL3_Model_Inductives_ContWalk_14 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_CheckerBase_1 CL3_Model_CtxOkP_1
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3
  CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_ContLeaf_6
  CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2
  CL3_Model_Inductives_ContFrame_3 CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2
  CL3_Model_Inductives_PosDerivMono_3 CL3_Model_Inductives_PosDerivMono_4 CL3_Model_Inductives_PosDerivMono_5
  CL3_Model_Inductives_PosDerivMono_6 CL3_Model_Inductives_PosDerivMono_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.frame_lps_nodup  Model_Inductives_PosDerivMono.lean:255 *)
Theorem CL_Model_frame_lps_nodup:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(mm:num).
                mm < D.k ==>
                (!(lps:CL_Name list).
                   (!(mm':num).
                      mm' < D.k ==>
                      (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                         CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
                           SOME (CL_ConstantInfo_indInfo cv caps) /\
                         cv.levelParams = lps)) ==>
                   (!(nPc:num) (grp:(CL_Name # CL_Expr) list).
                      MEM (CL_Model_LfpDatum_member D mm) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
                      (!(ctors:(CL_ConstantVal # num) list).
                         CL_groupCtors ctx nPc (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors ==>
                         (!(x:CL_ConstantVal # num). MEM x ctors ==> CL_Name_nodup (FST x).levelParams) ==>
                         (?(nP':num) (L1:(CL_ConstantVal # num) list).
                            CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (nP', L1) /\
                            L1 <> []) \/
                         ALL_DISTINCT lps ==>
                         ALL_DISTINCT lps)))))))
Proof
  rpt strip_tac >> TRY (first_assum ACCEPT_TAC) >>
  fs[CL_Model_ContCover_def] >>
  qpat_x_assum `!D. MEM D _ ==> _` drule >>
  simp[CL_Model_ContBlockOk_def] >> strip_tac >>
  drule CL_groupCtors_spec >> strip_tac >>
  qpat_x_assum `!c. MEM c (MAP _ grp) ==> _` (qspec_then `CL_Model_LfpDatum_member D mm` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!c. c < D.k ==> ?nP' L. _ /\ _ /\ _` (qspec_then `mm` mp_tac) >> simp[] >> strip_tac >>
  gvs[] >>
  Cases_on `L1` >> gvs[] >>
  first_x_assum (qspec_then `0` mp_tac) >> simp[] >> strip_tac >>
  `CL_Name_nodup (FST h).levelParams` by metis_tac[] >>
  drule CL_nodup_of_nameNodup >>
  `(FST h).levelParams = lps` suffices_by simp[] >>
  `0 < D.nctors mm` by decide_tac >>
  drule_then (drule_then (drule_then drule)) CL_Model_ctor_lps >>
  disch_then (qspecl_then [`lps`,`mm`,`0`] mp_tac) >> simp[]
QED

(* proof helper: specialise a theorem step by step, discharging each antecedent
   that is literally an assumption (or a reflexivity / linear arithmetic fact) *)
fun pdm8_prove_ant asl t =
  if is_conj t then
    CONJ (pdm8_prove_ant asl (fst (dest_conj t))) (pdm8_prove_ant asl (snd (dest_conj t)))
  else
    case List.find (fn a => aconv a t) asl of
      SOME a => ASSUME a
    | NONE => if is_eq t andalso aconv (lhs t) (rhs t) then REFL (lhs t) else DECIDE t;
fun pdm8_adv asl th =
  case total dest_imp_only (concl th) of
    SOME (a, _) =>
      (case total (pdm8_prove_ant asl) a of
         SOME ath => pdm8_adv asl (MP th ath)
       | NONE => th)
  | NONE => th;
fun pdm8_use th qss (ttac : thm_tactic) : tactic =
  fn (g as (asl, _)) =>
    case qss of
      [] => ttac (pdm8_adv asl th) g
    | qs :: rest => qspecl_then qs (fn th' => pdm8_use th' rest ttac) (pdm8_adv asl th) g;
val pdm8_intro : tactic =
  rpt (gen_tac ORELSE
       disch_then (fn th => if is_conj (concl th) then strip_assume_tac th else assume_tac th));

Theorem pdm8_head_mem[local]:
  !grp (n:CL_Name) (d:CL_Name # CL_Expr).
    grp <> [] /\ n = FST (CL_List_headD grp d) ==> MEM n (MAP (\x. FST x) grp)
Proof
  Cases >> simp[CL_List_headD_def]
QED

Theorem pdm8_nl[local]:
  !(x:(num # 'a list) option) n P.
    (?L'. x = SOME (n, L') /\ L' <> []) \/ P ==> (?nP' L1. x = SOME (nP', L1) /\ L1 <> []) \/ P
Proof
  metis_tac[]
QED

Theorem pdm8_mem_eraseDups_loop[local]:
  !l bs x. MEM x (CL_List_eraseDups_loop l bs) <=> MEM x l \/ MEM x bs
Proof
  Induct >> rw[CL_List_eraseDups_loop_def] >> metis_tac[]
QED

(* Lean: ConLeche.Model.frame_grpOk  Model_Inductives_PosDerivMono.lean:289 *)
Theorem CL_Model_frame_grpOk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx) (FF:num).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(hi:num) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
             grp <> [] ==>
             ALL_DISTINCT (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
             (!(p:CL_Name # CL_Expr).
                MEM p grp ==>
                (?(nI:num).
                   CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env hi
                     (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) =
                     CL_Except_ok (nI, SND p))) ==>
             MAP (\(x:CL_Name # CL_Expr). FST x) grp =
               FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ::
                 CL_nestFrameMates ctx
                   (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) ==>
             (!(p:CL_Name # CL_Expr).
                MEM p grp ==>
                CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) env ctx.findQ hi (FST p) us
                  ds =
                  CL_Except_ok ()) ==>
             (!(D:'V CL_Model_LfpDatum).
                MEM D (SND mp) ==>
                (!(mm:num).
                   mm < D.k ==>
                   CL_Model_LfpDatum_member D mm =
                     FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ==>
                   (!(lps:CL_Name list).
                      (!(mm':num).
                         mm' < D.k ==>
                         (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                            CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
                              SOME (CL_ConstantInfo_indInfo cv caps) /\
                            cv.levelParams = lps)) ==>
                      CL_Model_GrpOk env ctx D hi us ds grp))))))
Proof
  rpt strip_tac >>
  `CL_Model_ContBlockOk env ctx D /\ !n. ctx.findQ n = CL_Env_findQ env n` by fs[CL_Model_ContCover_def] >>
  `LENGTH D.names = D.k` by (drule_then (drule_then (drule_then drule)) CL_Model_lfp_namesLen >> simp[]) >>
  `!i. i < D.k ==> MEM (CL_Model_LfpDatum_member D i) D.names` by
     (rw[CL_Model_LfpDatum_member_def, CL_List_getD_def, oEL_THM, CL_Option_getD_def, MEM_EL] >> metis_tac[]) >>
  `!c. MEM c D.names ==> ?i. i < D.k /\ c = CL_Model_LfpDatum_member D i` by
     (rw[MEM_EL] >> qexists_tac `n` >> gvs[CL_Model_LfpDatum_member_def, CL_List_getD_def, oEL_THM, CL_Option_getD_def]) >>
  Cases_on `grp` >> fs[CL_List_headD_def] >>
  `?cv0 caps0. CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv0 caps0)` by metis_tac[] >>
  `CL_nestBlockOf ctx (FST h) = D.names` by
    (fs[CL_Model_ContBlockOk_def] >> qpat_x_assum `_ = FST h` (SUBST_ALL_TAC o SYM) >>
     simp[CL_nestBlockOf_def] >> res_tac) >>
  `!c. (c = FST h \/ MEM c (MAP (\x. FST x) t)) <=> MEM c D.names` by
    (gen_tac >> qpat_x_assum `MAP _ t = _` SUBST_ALL_TAC >>
     simp[CL_nestFrameMates_def, MEM_FILTER, CL_List_eraseDups_def, pdm8_mem_eraseDups_loop] >>
     metis_tac[]) >>
  simp[CL_Model_GrpOk_def, CL_Model_GrpWf_def] >>
  conj_tac >- metis_tac[] >>
  gen_tac >> disch_tac >>
  `MEM (FST p) D.names` by
     (qpat_x_assum `!c. _ <=> MEM c D.names` (fn th => REWRITE_TAC [GSYM th]) >> simp[MEM_MAP] >> metis_tac[]) >>
  `?i. i < D.k /\ FST p = CL_Model_LfpDatum_member D i` by metis_tac[] >>
  conj_tac >- metis_tac[] >>
  `?cv caps. CL_Env_findQ env (CL_Model_LfpDatum_member D i) = SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac[] >>
  `?nI. CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env hi
                     (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) = CL_Except_ok (nI, SND p)` by metis_tac[] >>
  `CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) env ctx.findQ hi (FST p) us ds = CL_Except_ok ()` by metis_tac[] >>
  `ctx.findQ (FST p) = SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac[] >>
  `(<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey).cname = CL_Model_LfpDatum_member D i` by simp[] >>
  pdm8_use CL_Model_ContCover_instRun
    [[`L`],[`env`,`mp`],[`ctx`],[`FF`,`i`,`D`,`cv`,`caps`],
     [`hi`,`<| cname := FST p ; lvls := us ; ds := ds |>`],[`nI`,`SND p`]] strip_assume_tac >>
  pdm8_use CL_Model_familyKeyCheck_run
    [[`env`,`ctx.findQ`,`FF`,`hi`,`FST p`,`cv`,`caps`],[`us`,`ds`]] strip_assume_tac >>
  `ty' = ty` by gvs[] >>
  qexistsl_tac [`i`,`cv`,`caps`,`nI`,`ty`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gvs[] >> metis_tac[]
QED

(* Lean: ConLeche.Model.frame_mono  Model_Inductives_PosDerivMono.lean:352 *)
Theorem CL_Model_frame_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(ctx:CL_NestCtx) (FF:num) (prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list) (ctors:(CL_ConstantVal # num) list).
          grp <> [] ==>
          ALL_DISTINCT (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
          (!(p:CL_Name # CL_Expr).
             MEM p grp ==>
             (?(nI:num).
                CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env
                  (CL_NestCtx_hiAt ctx (LENGTH prog))
                  (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) =
                  CL_Except_ok (nI, SND p))) ==>
          MAP (\(x:CL_Name # CL_Expr). FST x) grp =
            FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ::
              CL_nestFrameMates ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) ==>
          CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors ==>
          (!(p:CL_Name # CL_Expr).
             MEM p grp ==>
             CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) env ctx.findQ
               (CL_NestCtx_hiAt ctx (LENGTH prog))
               (FST p)
               us
               ds =
               CL_Except_ok ()) ==>
          (!(ts:CL_PosTree list).
             CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
               (CL_PosJ_ctors (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
                  (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
                  us
                  ds
                  (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
                  (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
                  ctors)
               ts ==>
             CL_Model_MonoJ L env mp phi ctx FF
               (CL_PosJ_ctors (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
                  (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
                  us
                  ds
                  (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
                  (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
                  ctors) ==>
             CL_Model_FrameMono L env mp phi ctx prog us ds grp)))
Proof
  pdm8_intro >>
  REWRITE_TAC[CL_Model_FrameMono_def] >>
  pdm8_intro >>
  qpat_assum `CL_Model_ContCover _ _ _ _` (strip_assume_tac o REWRITE_RULE[CL_Model_ContCover_def]) >>
  qpat_x_assum `!D. MEM D _ ==> CL_Model_ContBlockOk _ _ _` drule >>
  REWRITE_TAC[CL_Model_ContBlockOk_def] >> strip_tac >>
  pdm8_use CL_Model_lfp_namesLen [[`L`],[`env`,`mp`],[`D`]] assume_tac >>
  pdm8_use CL_Model_frame_grpOk
    [[`L`],[`env`,`mp`],[`ctx`,`FF`],[`CL_NestCtx_hiAt ctx (LENGTH prog)`,`us`,`ds`,`grp`],[`D`],[`mm`],[`lps`]]
    assume_tac >>
  `MEM (CL_Model_LfpDatum_member D mm) (MAP (\x. FST x) grp)` by metis_tac[pdm8_head_mem] >>
  drule CL_Model_posD_ctors_nodup >> simp_tac (srw_ss()) [] >> strip_tac >>
  pdm8_use CL_Model_frame_lps_nodup
    [[`L`],[`env`,`mp`],[`ctx`],[`D`],[`mm`],[`lps`],[`LENGTH ds`,`grp`],[`ctors`]] assume_tac >>
  qpat_assum `CL_Model_GrpOk _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[CL_Model_GrpOk_def]) >>
  `CL_NestCtx_hiAt ctx (LENGTH (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)) =
   CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp` by simp[CL_grpNews_def, CL_NestCtx_hiAt_def] >>
  qpat_x_assum `CL_Model_MonoJ _ _ _ _ _ _ _` (fn th =>
    pdm8_use (REWRITE_RULE[CL_Model_MonoJ_def] th) [] assume_tac) >>
  pdm8_use CL_Model_frameIter
    [[`L`],[`env`,`phi`,`mp`],[`D`],[`ctx`],[`lps`],[`us`],[`CL_NestCtx_hiAt ctx (LENGTH prog)`,`ds`],[`dsa`],
     [`grp`],[`FF`],[`prog`],[`Deltah`,`R0`],[`ctors`]] strip_assume_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.contNew_mono  Model_Inductives_PosDerivMono.lean:394 *)
Theorem CL_Model_contNew_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(prog:CL_NestHole list) (dep:num).
             CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
             (!(D:'V CL_Model_LfpDatum).
                MEM D (SND mp) ==>
                (!(mm:num).
                   mm < D.k ==>
                   (!(lps:CL_Name list).
                      (!(mm':num).
                         mm' < D.k ==>
                         (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                            CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
                              SOME (CL_ConstantInfo_indInfo cv caps) /\
                            cv.levelParams = lps)) ==>
                      (!(us:CL_Level list).
                         LENGTH us = LENGTH lps ==>
                         (!(ds:CL_Expr list) (is:CL_Expr list).
                            (!(x:CL_Expr).
                               MEM x ds ==>
                               CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x /\
                               CL_Expr_looseBVarsBounded 0 x) ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                            (!(psi:CL_Name -> num). LENGTH (D.params psi) = LENGTH ds) ==>
                            (?(L':(CL_ConstantVal # num) list).
                               CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (LENGTH ds, L') /\
                               L' <> []) \/
                            ALL_DISTINCT lps ==>
                            (!(wa:CL_Term_Term).
                               CL_Verify_denote (FST mp) env phi dep
                                 (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us)
                                    (ds ++ is)) =
                                 SOME wa ==>
                               (!(Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
                                  CL_Model_CtxOkP L env (FST mp) phi dep Deltaa
                                    (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us)
                                       (ds ++ is)) ==>
                                  CL_Model_Rules_GradedTy L Deltaa wa ==>
                                  CL_Model_HoleRel L env (FST mp) phi ctx prog dep Deltaa R ==>
                                  (!(isa:CL_Term_Term list).
                                     CL_Verify_DenoteSpine (FST mp) env phi dep is isa ==>
                                     (!(v:CL_Term_Term). MEM v isa ==> CL_Semantics_ConstOn L R v)) ==>
                                  (!(nI:num) (cty:CL_Expr).
                                     CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env
                                       (CL_NestCtx_hiAt ctx (LENGTH prog))
                                       (<| cname := CL_Model_LfpDatum_member D mm ; lvls := us ; ds := ds |> : CL_NestKey) =
                                       CL_Except_ok (nI, cty) ==>
                                     LENGTH is = nI ==>
                                     (!(grp:(CL_Name # CL_Expr) list).
                                        CL_Model_LfpDatum_member D mm =
                                          FST
                                            (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ==>
                                        CL_Model_FrameMono L env mp phi ctx prog us ds grp ==>
                                        CL_Semantics_MonoOn L R wa))))))))))))
Proof
  pdm8_intro >>
  qpat_assum `!mm'. mm' < D.k ==> _` (qspec_then `mm` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `cv.levelParams = lps` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `LENGTH is = nI` (SUBST_ALL_TAC o SYM) >>
  drule CL_Verify_denote_mkAppN_inv >> strip_tac >>
  drule CL_Model_DenoteSpine_split >> strip_tac >>
  `!x. MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x` by metis_tac[] >>
  pdm8_use CL_Model_DenoteSpine_unlift
    [[`L`],[`env`,`FST mp`],[`phi`,`CL_NestCtx_hiAt ctx (LENGTH prog)`,`dep`],[`ds`,`vs1`]]
    (qx_choose_then `dsa` strip_assume_tac) >>
  pdm8_use CL_Model_HoleRel_drop
    [[`L`],[`env`,`FST mp`],[`phi`,`ctx`,`prog`,`dep`,`Deltaa`,`R`],[`CL_NestCtx_hiAt ctx (LENGTH prog)`]]
    assume_tac >>
  `LENGTH Deltaa = dep` by
    (qpat_assum `CL_Model_CtxOkP _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[CL_Model_CtxOkP_def]) >>
     first_assum ACCEPT_TAC) >>
  `LENGTH (DROP (dep - CL_NestCtx_hiAt ctx (LENGTH prog)) Deltaa) = CL_NestCtx_hiAt ctx (LENGTH prog)` by
    (REWRITE_TAC[LENGTH_DROP] >> decide_tac) >>
  `!x. MEM x ds ==>
       CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx (LENGTH prog))
         (DROP (dep - CL_NestCtx_hiAt ctx (LENGTH prog)) Deltaa) x` by
    (rpt strip_tac >>
     pdm8_use CL_Model_CtxOkP_drop
       [[`L`],[`env`,`FST mp`],
        [`phi`,`dep`,`CL_NestCtx_hiAt ctx (LENGTH prog)`,`Deltaa`,
         `CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is)`,`x`]] irule >>
     rpt strip_tac
     >- (irule CL_Model_leaves_mkAppN_arg >> qexists_tac `x` >> simp[])
     >- metis_tac[CL_Expr_fvarLeaves_lt_of_wscoped]) >>
  `LENGTH (D.params (CL_Level_substFn phi cv.levelParams us)) = LENGTH ds` by first_assum MATCH_ACCEPT_TAC >>
  `LENGTH ds = LENGTH (D.params (CL_Level_substFn phi cv.levelParams us))` by (first_assum (ACCEPT_TAC o SYM)) >>
  qpat_x_assum `_ \/ ALL_DISTINCT _` (fn th => assume_tac (MATCH_MP pdm8_nl th)) >>
  qpat_x_assum `CL_Model_FrameMono _ _ _ _ _ _ _ _ _` (fn th =>
    pdm8_use (REWRITE_RULE[CL_Model_FrameMono_def] th)
      [[`D`],[`mm`],[`cv.levelParams`],[`dsa`],
       [`DROP (dep - CL_NestCtx_hiAt ctx (LENGTH prog)) Deltaa`,
        `CL_Semantics_FrameRel_drop R (dep - CL_NestCtx_hiAt ctx (LENGTH prog))`]] strip_assume_tac) >>
  `CL_Model_InGrp D grp mm` by
    (REWRITE_TAC[CL_Model_InGrp_def] >> metis_tac[pdm8_head_mem, CL_Model_GrpOk_def]) >>
  pdm8_use CL_Model_ContCover_idsLen
    [[`L`],[`env`,`phi`,`mp`],[`ctx`],[`FF`,`D`],[`mm`],[`cv`,`caps`],
     [`CL_NestCtx_hiAt ctx (LENGTH prog)`,`us`,`ds`,`LENGTH is`,`cty`],[`dsa`]] assume_tac >>
  `LENGTH is = LENGTH (D.ids mm (CL_Level_substFn phi cv.levelParams us))` by (first_assum (ACCEPT_TAC o SYM)) >>
  `!rho rho'. R rho rho' ==> CL_Semantics_Sat L Deltaa rho /\ CL_Semantics_Sat L Deltaa rho'` by
    (qpat_assum `CL_Model_HoleRel _ _ _ _ _ _ dep Deltaa R`
       (strip_assume_tac o REWRITE_RULE[CL_Model_HoleRel_def]) >>
     first_assum ACCEPT_TAC) >>
  pdm8_use CL_Model_monoOn_of_famLe
    [[`L`],[`env`,`phi`,`mp`],[`D`],[`mm`],[`cv`,`caps`],[`us`,`dep`,`CL_NestCtx_hiAt ctx (LENGTH prog)`],
     [`ds`,`is`,`wa`],[`dsa`],[`Deltaa`,`R`]] irule >>
  rpt strip_tac >>
  qpat_x_assum `!rho rho'. CL_Semantics_FrameRel_drop R _ rho rho' ==> _ ==> _ ==>
                  !c. CL_Model_InGrp _ _ c ==> CL_SetTheory_FamLe _ _ _ _` irule >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  REWRITE_TAC[CL_Semantics_FrameRel_drop_def] >>
  qexistsl_tac [`rho`,`rho'`] >> simp[FUN_EQ_THM, CL_Model_dropV_def]
QED
