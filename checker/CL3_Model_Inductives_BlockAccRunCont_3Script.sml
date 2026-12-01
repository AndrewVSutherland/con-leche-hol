Theory CL3_Model_Inductives_BlockAccRunCont_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_ExprOps
  CLT_Model_Env_EnvModel CLT_Model_Rules_Inputs CLT_Semantics_Interp CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Tg CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CLT_SetTheory_Derive_Empty CLT3_Kernel_CheckerBase
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_TypeChecker_1 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2
  CL3_Model_Env_LfpAcc_3 CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6
  CL3_Model_Env_LfpAcc_7 CL3_Model_Env_LfpAcc_8 CL3_Model_Inductives_BlockPosRun_1
  CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4
  CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6 CL3_Model_Inductives_BlockPosRun_7
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Model_Inductives_PosDerivAcc_1 CL3_Model_Inductives_PosDerivAcc_2 CL3_Model_Inductives_PosDerivAcc_3
  CL3_Semantics_Inductives_TeleAcc_1 CL3_Semantics_Inductives_TeleAcc_2 CL3_Semantics_Inductives_TeleAcc_3
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Capstone_1
  CL3_Verify_Inductives_PosDerivFun_1 CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Inductives_PosDerivInv_1
  CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4
  CL3_Verify_Inductives_PosDerivInv_5 CL3_Verify_Inductives_PosDerivInv_6 CL3_Verify_Inductives_PosDerivInv_7
  CL3_Verify_Inductives_PosDerivInv_8 CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2
  CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Model_Inductives_LfpCover_1
  CL3_Model_Inductives_BlockAccRunCont_1 CL3_Model_Inductives_BlockAccRunCont_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Specialize explicit arguments through the intervening hypotheses. *)
fun cl3_specialize [] ttac th = ttac th
  | cl3_specialize (q :: qs) ttac th =
      if boolSyntax.is_forall (concl th) then Q.SPEC_THEN q (cl3_specialize qs ttac) th
      else let val (h, _) = boolSyntax.dest_imp (concl th)
           in cl3_specialize (q :: qs) (ttac o DISCH h) (UNDISCH th) end;
fun cl3_mp qs = cl3_specialize qs mp_tac;

Theorem CL_toLfp_aux[local]:
  !(d:'V CL_Model_BlockData).
    (CL_Model_BlockData_toLfp d).k = d.k /\
    (CL_Model_BlockData_toLfp d).N = CL_Model_BlockData_N d /\
    (CL_Model_BlockData_toLfp d).w = CL_Model_BlockData_w d /\
    (CL_Model_BlockData_toLfp d).fields = CL_Model_BlockData_absF d /\
    (CL_Model_BlockData_toLfp d).resIdx = CL_Model_BlockData_absE d /\
    (!c. (CL_Model_BlockData_toLfp d).nctors c = LENGTH (d.ctorsM c))
Proof
  simp[CL_Model_BlockData_toLfp_def]
QED

(* Lean: ConLeche.Model.blockAccTuple_of_run  Model_Inductives_BlockAccRunCont.lean:238 *)
Theorem CL_Model_blockAccTuple_of_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (p1:CL_BlockShape) (isRec:bool) (p:CL_BlockShape).
          CL_Model_BlockNamesOk d (CL_BlockShape_formers p) ==>
          CL_Model_BlockHoleCtxFacts L env (FST mp) d lps (CL_BlockShape_formers p) p1 isRec ==>
          (!(kinds:CL_NestFieldKind list list list) (nfs:CL_Expr list list) (nodes:CL_NestState).
             CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) env (CL_Env_findQ env) p kinds nfs
               nodes ==>
             CL_BlockShape_memberNames p = d.memberNames ==>
             CL_BlockShape_lps p = lps ==>
             MAP (\(x:CL_MemberShape). x.cvT) p.members = CL_BlockShape_formers p ==>
             p.nP = d.nP ==>
             CL_BlockShape_nIdxs p = d.nIdxs ==>
             d.k = LENGTH d.memberNames ==>
             d.nInst = 0 ==>
             LENGTH (CL_BlockShape_memberCtors p) = d.k ==>
             (!(c:num). c < d.k ==> oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)) ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type) ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                d.nfFF c j = CL_List_getD (CL_List_getD nfs c []) j CL_instInhabitedExpr) ==>
             (!(psi:CL_Name -> num) (rhop:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                (!(fvsP:CL_Expr list).
                   CL_Model_ContOk L env mp psi (CL_Model_BlockData_w d psi)
                     (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))) ==>
                (!(c:num).
                   c < CL_Model_BlockData_N d ==>
                   (!(j:num).
                      j < LENGTH (d.ctorsM c) ==>
                      (!(X:num -> 'V).
                         CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
                           (CL_Model_BlockData_toLfp d).N
                           (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                           X ==>
                         CL_Semantics_FieldsOkB L (CL_Model_BlockData_w d psi)
                           (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                           (CL_Model_BlockData_absF d psi c j)))) ==>
                (?(A:'V).
                   ((CL_Model_BlockData_toLfp d).w psi <> 0 ==>
                    L.Mem A (CL_SetTheory_tg L ((CL_Model_BlockData_toLfp d).w psi))) /\
                   CL_Model_LfpDatum_FitAcc L (CL_Model_BlockData_toLfp d) psi rhop A)))))
Proof
  rpt (gen_tac ORELSE DISCH_TAC) >>
  sg `CL_Model_EnvModel L env (FST mp)` >- fs[] >>
  sg `CL_EnvWF env` >- fs[CL_Model_EnvModel_def] >>
  sg `!c cs. oEL c (CL_BlockShape_memberCtors p) = SOME cs ==> c < d.k /\ cs = d.ctorsM c` >-
   (rpt gen_tac >> strip_tac >>
    sg `c < d.k` >-
     (qpat_assum `LENGTH (CL_BlockShape_memberCtors p) = d.k` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
      pop_assum mp_tac >> simp[oEL_EQ_EL]) >>
    conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `!c. c < d.k ==> oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)` (qspec_then `c` mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> gvs[]) >>
  sg `!cv. MEM cv (CL_BlockShape_formers p) ==> ~CL_Expr_hasFvar cv.type` >-
   (qspec_then `L` mp_tac CL_Model_formers_closed >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`env`,`FST mp`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`CL_BlockShape_formers p`,`\c. CL_blockCapsAt p1 c isRec`,`\c cv. T`] mp_tac) >>
    impl_tac >- (qpat_x_assum `CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _` mp_tac >>
                 simp[CL_Model_BlockHoleCtxFacts_def]) >>
    simp[]) >>
  sg `!c cs. oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
        (!j ctor. oEL j cs = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type)` >-
   (rpt gen_tac >> strip_tac >>
    first_assum (drule_then strip_assume_tac) >> gvs[] >>
    rpt strip_tac >>
    qpat_assum `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> _ /\ _` (qspecl_then [`c`,`j`,`ctor`] mp_tac) >>
    simp[]) >>
  sg `!c cs. oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
        (!ctor. MEM ctor cs ==> (FST ctor).levelParams = CL_BlockShape_lps p)` >-
   (mp_tac (Q.SPEC `L` CL_Model_BlockHoleCtxFacts_ctorLps) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`env`,`FST mp`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`d`,`lps`,`CL_BlockShape_formers p`,`p1`,`isRec`] mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `p` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `CL_BlockShape_memberCtors p` mp_tac) >>
    rpt (impl_tac >- first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  mp_tac (Q.SPEC `env` CL_Model_checkBlockPositivity_derivM) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`FF`,`p`,`kinds`,`nfs`,`nodes`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`cvTa0`,`fvsP`,`rest`,`holes`] strip_assume_tac) >>
   sg `CL_Model_Rules_RulesInputs L env (FST mp) psi` >-
    (mp_tac (Q.SPEC `L` CL_Model_Rules_RulesInputs_ofSem) >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`env`,`mp`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `psi` ACCEPT_TAC)) >>
   sg `!c j. ?ord Af.
     c < CL_Model_BlockData_N d ==> j < LENGTH (d.ctorsM c) ==>
       (CL_Semantics_TeleAccP L (CL_Model_BlockData_w d psi) Af 0
         (CL_Model_LfpDatum_MemberQ (CL_Model_BlockData_toLfp d) psi)
         (CL_Model_LfpDatum_accRel L (CL_Model_BlockData_toLfp d) psi rhop)
         (CL_Model_BlockData_absF d psi c j) /\
       (!(l:num) (tau:num -> 'V) (tau':num -> 'V).
          CL_Semantics_TAgr d.k ord l tau tau' ==> Af l tau = Af l tau') /\
       (!(i:num) (G:CL_Term_Term).
          oEL i (CL_Model_BlockData_absF d psi c j) = SOME G ==>
          ord i ==>
          (!(tau:num -> 'V) (tau':num -> 'V).
             CL_Semantics_TAgr d.k ord i tau tau' ==>
             CL_Semantics_interp L tau G = CL_Semantics_interp L tau' G)) /\
       (!(X:num -> 'V) (X':num -> 'V).
          CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
            (CL_Model_BlockData_toLfp d).N
            (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
            X ==>
          CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
            (CL_Model_BlockData_toLfp d).N
            (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
            X' ==>
          (!(fs:'V list).
             CL_Semantics_SpineFit L
               (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
               (CL_Model_BlockData_absF d psi c j)
               fs ==>
             CL_Semantics_SpineFit L
               (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X')
               (CL_Model_BlockData_absF d psi c j)
               fs ==>
             (!(e:CL_Term_Term).
                MEM e (CL_Model_BlockData_absE d psi c j) ==>
                CL_Semantics_interp L
                  (CL_Semantics_consList fs
                     (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X))
                  e =
                CL_Semantics_interp L
                  (CL_Semantics_consList fs
                     (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X'))
                  e))))` >-
    (rpt gen_tac >>
     REVERSE (Cases_on `c < CL_Model_BlockData_N d /\ j < LENGTH (d.ctorsM c)`)
     >- (qexistsl_tac [`\x. T`, `\l t. ARB`] >> rpt strip_tac >> fs[]) >>
     pop_assum strip_assume_tac >>
     qpat_assum `c < CL_Model_BlockData_N d` (fn th => REWRITE_TAC[th]) >>
     qpat_assum `j < LENGTH _` (fn th => REWRITE_TAC[th]) >>
     `c < d.k` by fs[CL_Model_BlockData_N_def] >>
     `oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))` by simp[oEL_EQ_EL] >>
     qpat_assum `!c cs. oEL c (CL_BlockShape_memberCtors p) = SOME cs ==> !j ctor. _`
       (qspecl_then [`c`,`d.ctorsM c`] mp_tac) >> impl_tac >- simp[] >>
     disch_then (qspecl_then [`j`,`EL j (d.ctorsM c)`] mp_tac) >> impl_tac >- simp[] >>
     disch_then (qx_choosel_then [`crest`,`ks`,`ts`]
       (EVERY o map assume_tac o CONJUNCTS)) >>
     qpat_x_assum `?ty u. _ = CL_Except_ok ty /\ _ = CL_Except_ok u`
       (qx_choosel_then [`ty`,`u`] strip_assume_tac) >>
     qpat_assum `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> ~_ /\ _`
       (qspecl_then [`c`,`j`,`EL j (d.ctorsM c)`] mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     qpat_assum `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> d.nfFF c j = _`
       (qspecl_then [`c`,`j`,`EL j (d.ctorsM c)`] mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     cl3_mp [`L`,`env`,`mp`,`psi`,`FF`,`d`,`lps`,`CL_BlockShape_formers p`,`p1`,`isRec`,`p`,
             `cvTa0`,`fvsP`,`rest`,`holes`,`c`,`j`,`EL j (d.ctorsM c)`,`crest`,
             `CL_List_getD (CL_List_getD nfs c []) j CL_instInhabitedExpr`,`ks`,`ts`,`ty`,`u`,`rhop`]
       CL_Model_blockCtorAcc_of_walk >>
     rpt (impl_tac >- (FIRST [FIRST_ASSUM ACCEPT_TAC, fs[CL_fueledOps_def] >> NO_TAC,
                              strip_tac >> first_assum (qspec_then `fvsP` ACCEPT_TAC)])) >>
     disch_then (qx_choosel_then [`ord`,`Af`] strip_assume_tac) >>
     qexistsl_tac [`ord`,`Af`] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
   pop_assum (qx_choosel_then [`ords`,`bounds`] assume_tac o SIMP_RULE std_ss [SKOLEM_THM]) >>
   cl3_mp [`L`,`CL_Model_BlockData_toLfp d`,`psi`,`rhop`,`ords`,`bounds`] CL_Model_LfpDatum_fitAcc_holeOp >>
   PURE_REWRITE_TAC [CL_toLfp_aux, CL_Semantics_SmallAt_def] >>
   impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
   impl_tac >- simp[CL_Model_BlockData_N_def] >>
   rpt (impl_tac >- (rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
     qpat_assum `!c j. c < CL_Model_BlockData_N d ==> _` (qspecl_then [`c`,`j`] mp_tac) >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     disch_then (fn th => FIRST (map ACCEPT_TAC (CONJUNCTS th)) ORELSE
                            (strip_assume_tac th >> fs[CL_toLfp_aux] >> NO_TAC)))) >>
   TRY (disch_then ACCEPT_TAC ORELSE simp[])
QED

(* Lean: ConLeche.Model.blockAcc_of_run  Model_Inductives_BlockAccRunCont.lean:310 *)
Theorem CL_Model_blockAcc_of_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (p1:CL_BlockShape) (isRec:bool) (p:CL_BlockShape) (posKs:CL_NestFieldKind list list list # (CL_Expr list list # CL_NestState)).
          CL_Model_BlockNamesOk d (CL_BlockShape_formers p) ==>
          CL_Model_BlockHoleCtxFacts L env (FST mp) d lps (CL_BlockShape_formers p) p1 isRec ==>
          CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) env (CL_Env_findQ env) p (FST posKs)
            (FST (SND posKs))
            (SND (SND posKs)) ==>
          CL_BlockShape_memberNames p = d.memberNames ==>
          CL_BlockShape_lps p = lps ==>
          MAP (\(x:CL_MemberShape). x.cvT) p.members = CL_BlockShape_formers p ==>
          p.nP = d.nP ==>
          CL_BlockShape_nIdxs p = d.nIdxs ==>
          p.resSort = d.resSort ==>
          d.k = LENGTH d.memberNames ==>
          d.nInst = 0 ==>
          LENGTH (CL_BlockShape_memberCtors p) = d.k ==>
          (!(c:num). c < d.k ==> oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)) ==>
          (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
             oEL j (d.ctorsM c) = SOME ctor ==>
             ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type) ==>
          (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
             oEL j (d.ctorsM c) = SOME ctor ==>
             d.nfFF c j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
          (?(mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L env (FST mk) /\ CL_Model_EnvModelM L env (FST mk) (SND mk)) /\
             FST mk = FST mp /\
             CL_Model_LfpCover L env (SND mk) (CL_BlockShape_memberNames p)) ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             (!(c:num).
                c < CL_Model_BlockData_N d ==>
                (!(j:num).
                   j < LENGTH (d.ctorsM c) ==>
                   (!(X:num -> 'V).
                      CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
                        (CL_Model_BlockData_toLfp d).N
                        (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                        X ==>
                      CL_Semantics_FieldsOkB L (CL_Model_BlockData_w d psi)
                        (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                        (CL_Model_BlockData_absF d psi c j)))) ==>
             (?(A:'V).
                ((CL_Model_BlockData_toLfp d).w psi <> 0 ==>
                 L.Mem A (CL_SetTheory_tg L ((CL_Model_BlockData_toLfp d).w psi))) /\
                CL_Model_LfpDatum_FitAcc L (CL_Model_BlockData_toLfp d) psi rhop A))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `?mk. _` (Q.X_CHOOSE_THEN `mk` strip_assume_tac) >>
  sg `!fvsP. CL_Model_ContOk L env mk psi (CL_Model_BlockData_w d psi)
             (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))`
  >| [
    (Q.X_GEN_TAC `fvsP` >> PURE_REWRITE_TAC [CL_Model_ContOk_def] >> conj_tac
     >| [(cl3_mp [`L`, `env`, `mk`, `CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)`]
          CL_Model_contCover_of >>
      impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
      impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      impl_tac >- (simp_tac (srw_ss()) [CL_BlockShape_nestCtx_def] >> FIRST_ASSUM ACCEPT_TAC) >>
      impl_tac >- simp [CL_BlockShape_nestCtx_def] >>
      disch_then ACCEPT_TAC),
         (cl3_mp [`d`, `p`, `fvsP`, `CL_Env_findQ env`, `psi`] CL_Model_nestCtx_sort_eval >>
          impl_tac >- FIRST_ASSUM ACCEPT_TAC >> disch_then ACCEPT_TAC)]),
    (cl3_mp [`L`, `env`, `mk`, `FF`, `d`, `lps`, `p1`, `isRec`, `p`,
             `FST posKs`, `FST (SND posKs)`, `SND (SND posKs)`, `psi`, `rhop`]
       CL_Model_blockAccTuple_of_run >> fs [] >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >> disch_then ACCEPT_TAC)]
QED
