Theory CL3_Model_Inductives_TargetCallFrame_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT3_Kernel_Error CLT_Model_Rules_Inputs CLT_Term_Syntax CLT_SetTheory_Derive_Pt
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CL_Verify_Denote_IndFrame_1 CLT3_Kernel_Env
  CLT_SetTheory_Derive_LfpTuple CLT_Model_Rules_Motive CLT_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1
  CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall CLT_Semantics_Sat CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Shift CL_Verify_Subst_1 CLT_Verify_Denote
  CLT_Verify_InferLeaves CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_CtxOkP_1 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Capstone_1 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_BlockPosRun_1
  CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4
  CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6 CL3_Model_Inductives_BlockPosRun_7
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Inductives_TargetCallFrame_1
  CL3_Model_Inductives_TargetCallFrame_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blk_ctorFit  Model_Inductives_TargetCallFrame.lean:311 *)
Theorem CL_Model_blk_ctorFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mk) /\ CL_Model_EnvModelM L env (FST mk) (SND mk) ==>
       (!(psi:CL_Name -> num) (FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockHoleCtxFacts L env (FST mk) d lps formers p1 isRec ==>
          (!(p:CL_BlockShape).
             CL_BlockShape_memberNames p = d.memberNames ==>
             MAP (\(x:CL_MemberShape). x.cvT) p.members = formers ==>
             CL_BlockShape_lps p = lps ==>
             p.nP = d.nP ==>
             d.k = LENGTH d.memberNames ==>
             (!(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
                CL_List_headQ formers = SOME cvTa0 ==>
                CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) ==>
                CL_nestHoles (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) = SOME holes ==>
                (!(m:num) (j:num) (ctor:CL_ConstantVal # num).
                   oEL j (d.ctorsM m) = SOME ctor ==>
                   ~CL_Expr_hasFvar (FST ctor).type ==>
                   CL_Expr_looseBVarsBounded 0 (FST ctor).type ==>
                   (!(crest:CL_Expr).
                      CL_nestCrest (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).names
                        (MAP CL_Level_param (CL_BlockShape_lps p))
                        fvsP
                        holes
                        (FST ctor).type =
                        SOME crest ==>
                      (!(ty:CL_Expr).
                         CL_inferTypeCore CL_CheckMode_verified F env FF
                           (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                           crest =
                           CL_Except_ok ty ==>
                         (!(sv:CL_Level).
                            CL_ensureSortCore CL_CheckMode_verified F env FF
                              (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                              ty =
                              CL_Except_ok sv ==>
                            (!(ks:CL_NestFieldKind list) (tyN:CL_Expr) (ts:CL_PosTree list).
                               CL_MemberCtorD (CL_fueledOps CL_CheckMode_verified FF) env
                                 (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                                 (SND ctor)
                                 crest
                                 ks
                                 tyN
                                 ts ==>
                               (?(nds:CL_Expr list) (cur:CL_Expr).
                                  CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env
                                    (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                                    (CL_PosJ_tele []
                                       (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                                       (SND ctor)
                                       0
                                       crest
                                       ks
                                       nds
                                       cur)
                                    ts /\
                                  tyN =
                                    CL_closeTelescope nds
                                      (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                                      cur /\
                                  (!(i:num) (q:CL_Expr).
                                     oEL i nds = SOME q ==>
                                     CL_Expr_looseBVarsBounded 0 q /\
                                     CL_Expr_WScoped
                                       (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0 +
                                          i)
                                       q) /\
                                  LENGTH nds = SND ctor /\
                                  CL_Expr_looseBVarsBounded 0 crest /\
                                  CL_Expr_looseBVarsBounded 0 cur /\
                                  (!(rhop:num -> 'V).
                                     CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                                     (!(Y:num -> 'V).
                                        CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
                                          (CL_Model_BlockData_toLfp d).N
                                          (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                                          Y ==>
                                        (!(t:'V) (fs:'V list).
                                           CL_Model_LfpDatum_HFits L (CL_Model_BlockData_toLfp d) psi rhop Y
                                             t
                                             m
                                             j
                                             fs ==>
                                           CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                             (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop
                                                Y) /\
                                           LENGTH fs = SND ctor /\
                                           (!(i:num) (nd:CL_Expr).
                                              oEL i nds = SOME nd ==>
                                              (?(nda:CL_Term_Term).
                                                 CL_Verify_denote (FST mk) env psi
                                                   (CL_NestCtx_hiAt
                                                      (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                                                      0 +
                                                      i)
                                                   nd =
                                                   SOME nda /\
                                                 L.Mem (CL_List_getD fs i (CL_SetTheory_pt L))
                                                   (CL_Semantics_interp L
                                                      (CL_Semantics_consList (TAKE i fs)
                                                         (CL_Model_LfpDatum_frame L
                                                            (CL_Model_BlockData_toLfp d)
                                                            psi
                                                            rhop
                                                            Y))
                                                      nda)))))) /\
                                  (!(sigma:num -> 'V).
                                     CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_holeCtx d psi)) sigma ==>
                                     (!(fs:'V list).
                                        CL_Semantics_SpineFit L sigma
                                          ((CL_Model_BlockData_toLfp d).fields psi m j)
                                          fs ==>
                                        LENGTH fs = SND ctor /\
                                        (!(i:num) (nd:CL_Expr).
                                           oEL i nds = SOME nd ==>
                                           (?(nda:CL_Term_Term).
                                              CL_Verify_denote (FST mk) env psi
                                                (CL_NestCtx_hiAt
                                                   (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                                                   0 +
                                                   i)
                                                nd =
                                                SOME nda /\
                                              L.Mem (CL_List_getD fs i (CL_SetTheory_pt L))
                                                (CL_Semantics_interp L
                                                   (CL_Semantics_consList (TAKE i fs) sigma)
                                                   nda)))))))))))))))
Proof
  let
    fun feed th [] ttac = ttac th
      | feed th (xs::rest) ttac =
          qspecl_then xs (fn rule => first_assum (fn a => feed (MP rule a) rest ttac)) th
    val hiPos = [`CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)`, `FF`, `[]`,
                 `CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0`,
                 `SND ctor`,`crest`,`ks`,`nds`,`cur`,`ts`]
    val delta = `REVERSE (CL_Model_BlockData_holeCtx d psi)`
    val body = `CL_Term_Term_mkAppN (CL_Term_Term_bvar (SND ctor + (d.k - 1 - m)))
                 (CL_Model_BlockData_absE d psi m j)`
    val ca = `CL_Semantics_mkPisAV abD (CL_Term_Term_mkAppN
                 (CL_Term_Term_bvar (SND ctor + (d.k - 1 - m))) (CL_Model_BlockData_absE d psi m j))`
  in
    rpt strip_tac >>
    qspec_then `L` mp_tac CL_Model_Rules_RulesInputs_ofSem >> simp [] >>
    disch_then (mp_tac o Q.SPECL [`env`,`mk`]) >> simp [] >>
    disch_then (qspec_then `psi` assume_tac) >>
    `!i x. oEL i fvsP = SOME x ==> ?t. x = CL_Expr_fvar i t` by
      (drule CL_openPisAtFvars_index >> simp []) >>
    `LENGTH fvsP = p.nP` by (drule CL_Verify_openPisAtFvars_length >> simp []) >>
    `!i x. oEL i holes = SOME x ==> ?t. x = CL_Expr_fvar (p.nP + i) t` by
      (rpt strip_tac >>
       `i < LENGTH holes` by fs [oEL_EQ_EL] >>
       drule CL_nestHoles_getElemQ >> disch_then (qspec_then `i` mp_tac) >>
       impl_tac >- (drule CL_nestHoles_length >> simp []) >>
       simp [CL_BlockShape_nestCtx_def] >> strip_tac >> qexists_tac `ty'` >> fs []) >>
    `(CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).names = CL_BlockShape_memberNames p /\
     (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).lps = CL_BlockShape_lps p /\
     (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).nP = p.nP /\
     (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).params = fvsP` by
      simp [CL_BlockShape_nestCtx_def] >>
    pop_assum strip_assume_tac >>
    qspecl_then [`CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)`, `holes`,
                `(FST ctor).type`, `crest`] mp_tac CL_Model_canonCrest_of_walk >>
    simp [] >>
    impl_tac >-
      (rpt strip_tac >>
       qpat_assum `!i x. oEL i holes = SOME x ==> ?ta. x = CL_Expr_fvar (p.nP + i) ta`
         (qspecl_then [`t`,`x`] (fn rule => first_assum (strip_assume_tac o MP rule))) >>
       qexists_tac `t'` >> fs []) >>
    impl_tac >- (qpat_x_assum `CL_nestCrest _ _ _ _ _ = SOME crest` mp_tac >> simp []) >>
    strip_tac >>
    qpat_x_assum `CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [CL_Model_BlockHoleCtxFacts_def]) >>
    qpat_assum `!c j ctor. _ ==> _ /\ CL_Model_BlockAbsRead _ _ _ _ _ _ _ _`
      (qspecl_then [`m`,`j`,`ctor`] (fn rule =>
        first_assum (strip_assume_tac o REWRITE_RULE [CL_Model_BlockAbsRead_def] o CONJUNCT2 o MP rule))) >>
    first_assum (fn th =>
      if is_forall (concl th) andalso is_exists (snd (dest_forall (concl th))) then
        qspec_then `psi` strip_assume_tac th
      else NO_TAC) >>
    qpat_assum `CL_Expr_ErasedEq crest _` (fn eq =>
      qpat_assum `CL_Verify_denote (FST mk) env psi (d.nP + d.k) _ =
                    SOME (CL_Semantics_mkPisAV abD _)` (fn read =>
        let val a = rand (concl eq)
            val (den, b) = dest_comb (lhs (concl read))
            val depth = rand den
        in
          `^a = ^b` by fs [] >>
          pop_assum (fn ab =>
            qspecl_then [`FST mk`,`env`,`psi`] (fn erasure =>
              assume_tac (TRANS (SPEC depth (MATCH_MP erasure (REWRITE_RULE [ab] eq))) read))
              CL_Verify_denote_erasedEq)
        end)) >>
    `!t. t < d.k ==> !rho. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
          CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho` by
      (rpt strip_tac >> res_tac) >>
    feed CL_Model_blockWalkCtx
      [[`L`], [`env`,`FST mk`], [`psi`], [`FF`,`d`,`formers`,`p1`,`isRec`], [], [],
       [`p`], [], [], [], [`cvTa0`,`fvsP`,`rest`,`holes`], [], [], [`ctor`], [], [`crest`],
       [`ty`], [`sv`], [`tyN`,`ks`,`ts`], [ca]] strip_assume_tac >>
    qpat_assum `CL_Semantics_mkPisAV abD _ = CL_Semantics_mkPisAV _ _`
      (fn eq =>
        let val (lhs,rhs) = dest_eq (concl eq)
            val aa = rand (rator lhs)
            val bb = rand lhs
            val cc = rand (rator rhs)
            val dd = rand rhs
        in
          `LENGTH ^aa = LENGTH ^cc` by simp [] >>
          pop_assum (fn len =>
            strip_assume_tac (MP (MP (SPECL [aa,cc,bb,dd] CL_Model_mkPisAV_inj) len) eq))
        end) >>
    `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
    qpat_assum `CL_MemberCtorD _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [CL_MemberCtorD_def]) >>
    qpat_assum `CL_PosD _ _ _ (CL_PosJ_tele _ _ _ _ _ _ nds cur) _`
      (assume_tac o CONJUNCT1 o CONJUNCT2 o SIMP_RULE (srw_ss ()) [] o MATCH_MP CL_posD_tele_open) >>
    qpat_assum `CL_NestCtx_hiAt _ 0 = d.nP + d.k` (fn eq =>
      qpat_assum `CL_Model_Rules_Frame (d.nP + d.k) crest` (fn f =>
        assume_tac (REWRITE_RULE [GSYM eq] f) >>
        strip_assume_tac (REWRITE_RULE [CL_Model_Rules_Frame_def, GSYM eq] f)) >>
      qpat_assum `CL_Model_CtxOkP L env (FST mk) psi (d.nP + d.k) _ crest`
        (assume_tac o REWRITE_RULE [GSYM eq]) >>
      qpat_assum `CL_Verify_denote (FST mk) env psi (d.nP + d.k) crest = SOME _`
        (assume_tac o REWRITE_RULE [GSYM eq])) >>
    feed CL_Model_posD_tele_closed [[`env`],hiPos] (fn th =>
      feed (SIMP_RULE bool_ss [LENGTH,LESS_EQ_REFL] th) [[],[]] strip_assume_tac) >>
    qexistsl_tac [`nds`,`cur`] >>
    ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
    conj_tac >-
      qpat_assum `!i q. oEL i nds = SOME q ==> CL_Expr_looseBVarsBounded 0 q /\ CL_Expr_WScoped _ q`
        (fn th => ACCEPT_TAC th ORELSE ACCEPT_TAC (ONCE_REWRITE_RULE [ADD_COMM] th)) >>
    ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
    `!sigma fs. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_holeCtx d psi)) sigma ==>
      CL_Semantics_SpineFit L sigma ((CL_Model_BlockData_toLfp d).fields psi m j) fs ==>
      LENGTH fs = SND ctor /\ !i nd. oEL i nds = SOME nd ==>
        ?nda. CL_Verify_denote (FST mk) env psi
          (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0 + i) nd = SOME nda /\
          L.Mem (CL_List_getD fs i (CL_SetTheory_pt L))
            (CL_Semantics_interp L (CL_Semantics_consList (TAKE i fs) sigma) nda)` by
    (rpt gen_tac >> strip_tac >> strip_tac >>
     qpat_assum `CL_Semantics_SpineFit L sigma ((CL_Model_BlockData_toLfp d).fields psi m j) fs`
       (fn hasFit =>
         feed CL_Semantics_FieldsEqOn_spineFit_iff
           [[`L`],[delta,`abD`,`CL_Model_BlockData_absF d psi m j`],[`sigma`]]
           (qspec_then `fs` (fn iff =>
             assume_tac (EQ_MP (SYM iff) (SIMP_RULE (srw_ss ()) [CL_Model_BlockData_toLfp_def] hasFit))))) >>
     `!i q. oEL i nds = SOME q ==> CL_Expr_looseBVarsBounded 0 q` by
       (rpt strip_tac >> qpat_assum `!i q. oEL i nds = SOME q ==> CL_Expr_looseBVarsBounded 0 q /\ CL_Expr_WScoped _ q`
         (qspecl_then [`i`,`q`] (fn th => first_assum (ACCEPT_TAC o CONJUNCT1 o MP th)))) >>
     feed CL_Model_posD_tele_fieldMem
       [[`L`],[`env`,`FST mk`],[`psi`],hiPos,[],[],[],[delta,ca],[],[]]
       (qspecl_then [`abD`,body] (fn th =>
          feed (MP th (REFL (fst (dest_eq (fst (dest_imp (concl th)))))))
            [[],[`sigma`],[`fs`]] (fn r =>
              ACCEPT_TAC (CONJ (CONJUNCT1 r) (CONJUNCT2 (CONJUNCT2 r))))))) >>
    qpat_assum `!sigma fs. CL_Semantics_Sat L _ sigma ==>
    CL_Semantics_SpineFit L sigma _ fs ==> LENGTH fs = SND ctor /\ _ sigma fs`
    (fn raw =>
      let val fit = ONCE_REWRITE_RULE [ADD_COMM] raw in
        conj_tac
        >- (gen_tac >> disch_tac >> gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
            feed CL_SetTheory_InTupleSpace_toU
              [[`L`], [`(CL_Model_BlockData_toLfp d).w psi`, `(CL_Model_BlockData_toLfp d).N`,
                      `CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop`, `Y`]] assume_tac >>
            qpat_assum `!rhop. CL_Semantics_Sat L _ rhop ==> !X. CL_SetTheory_InTupleSpaceU L _ _ (_ rhop) X ==> _ rhop X`
              (fn sat => feed sat [[`rhop`],[`Y`]] assume_tac) >>
            qpat_assum `CL_Model_LfpDatum_HFits _ _ _ _ _ _ _ _ _`
              (assume_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [CL_Model_LfpDatum_HFits_def]) >>
            conj_tac >- first_assum ACCEPT_TAC >>
            feed fit [[`CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop Y`,`fs`],[]] ACCEPT_TAC)
        >- (gen_tac >> disch_tac >> gen_tac >> disch_tac >> feed fit [[`sigma`,`fs`],[]] ACCEPT_TAC)
      end)
  end
QED
