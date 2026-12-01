Theory CL3_Model_Inductives_BlockAccRunCont_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_ExprOps
  CLT_Model_Env_EnvModel CLT_Model_Rules_Inputs CLT_Semantics_Interp CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Tg CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL_Semantics_Tower_TowerKit_1 CL_Verify_Denote_IndFrame_1
  CL_Model_OpenedCtx_1 CLT_Semantics_Tower_TowerKit CL_Verify_Denote_IndFrame_2 CL_Kernel_ExprOps_1
  CLT_SetTheory_Derive_Empty CLT_Model_Rules_Motive CLT_Verify_Shift CL_Verify_Subst_1 CLT_Verify_Denote
  CLT_Verify_InferLeaves CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_TypeChecker_1 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_LfpAcc_1
  CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3 CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5
  CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7 CL3_Model_Env_LfpAcc_8 CL3_Model_Inductives_BlockPosRun_1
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
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3 CL3_Model_Inductives_NestPosAcc_1
  CL3_Model_Inductives_NestPosAcc_2 CL3_Model_Inductives_NestPosOut_1 CL3_Model_Inductives_PosDerivShape_1
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Model_CtxOkP_1 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Inductives_BlockAccRun_1 CL3_Model_Inductives_BlockAccRun_2
  CL3_Model_Inductives_BlockAccRun_3 CL3_Semantics_NoBVar_1 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2
  CL3_Semantics_Inductives_HoleAcc_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val memberCtorD_acc' =
  let val th = CL_Model_memberCtorD_acc
      val c = prim_mk_const {Thy = "CL3_Model_Inductives_PosDerivAcc_1", Name = "CL_Model_ContOk"}
  in case List.find (fn v => fst (dest_var v) = "CL_Model_ContOk") (free_vars (concl th)) of
       SOME v => INST [v |-> inst (match_type (type_of c) (type_of v)) c] th
     | NONE => th
  end;

(* Lean: ConLeche.Model.blockCtorAcc_of_walk  Model_Inductives_BlockAccRunCont.lean:42 *)
Theorem CL_Model_blockCtorAcc_of_walk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num).
          CL_Model_Rules_RulesInputs L env (FST mp) psi ==>
          (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool).
             CL_Model_BlockNamesOk d formers ==>
             CL_Model_BlockHoleCtxFacts L env (FST mp) d lps formers p1 isRec ==>
             (!(p:CL_BlockShape).
                CL_BlockShape_memberNames p = d.memberNames ==>
                CL_BlockShape_lps p = lps ==>
                MAP (\(x:CL_MemberShape). x.cvT) p.members = formers ==>
                p.nP = d.nP ==>
                CL_BlockShape_nIdxs p = d.nIdxs ==>
                d.k = LENGTH d.memberNames ==>
                (!(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
                   CL_List_headQ formers = SOME cvTa0 ==>
                   CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) ==>
                   CL_nestHoles (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) = SOME holes ==>
                   (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                      oEL j (d.ctorsM c) = SOME ctor ==>
                      ~CL_Expr_hasFvar (FST ctor).type ==>
                      CL_Expr_looseBVarsBounded 0 (FST ctor).type ==>
                      (!(crest:CL_Expr).
                         CL_nestCrest (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).names
                           (MAP CL_Level_param (CL_BlockShape_lps p))
                           fvsP
                           holes
                           (FST ctor).type =
                           SOME crest ==>
                         (!(tyN:CL_Expr) (ksD:CL_NestFieldKind list) (ts:CL_PosTree list).
                            CL_MemberCtorD (CL_fueledOps CL_CheckMode_verified FF) env
                              (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                              (SND ctor)
                              crest
                              ksD
                              tyN
                              ts ==>
                            ((?(k:CL_NestFieldKind). MEM k ksD /\ ~CL_NestFieldKind_flat k) ==>
                             CL_Model_ContOk L env mp psi (CL_Model_BlockData_w d psi)
                               (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))) ==>
                            (!(ty:CL_Expr).
                               CL_inferTypeCore CL_CheckMode_verified F env FF
                                 (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                                 crest =
                                 CL_Except_ok ty ==>
                               (!(u:CL_Level).
                                  CL_ensureSortCore CL_CheckMode_verified F env FF
                                    (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                                    ty =
                                    CL_Except_ok u ==>
                                  d.nfFF c j = tyN ==>
                                  (!(rhop:num -> 'V).
                                     CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                                     (!(X:num -> 'V).
                                        CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
                                          (CL_Model_BlockData_toLfp d).N
                                          (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                                          X ==>
                                        CL_Semantics_FieldsOkB L (CL_Model_BlockData_w d psi)
                                          (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                                          (CL_Model_BlockData_absF d psi c j)) ==>
                                     (?(ord:num -> bool) (Af:num -> (num -> 'V) -> 'V).
                                        CL_Semantics_TeleAccP L (CL_Model_BlockData_w d psi) Af 0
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
                                                (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi
                                                   rhop
                                                   X)
                                                (CL_Model_BlockData_absF d psi c j)
                                                fs ==>
                                              CL_Semantics_SpineFit L
                                                (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi
                                                   rhop
                                                   X')
                                                (CL_Model_BlockData_absF d psi c j)
                                                fs ==>
                                              (!(e:CL_Term_Term).
                                                 MEM e (CL_Model_BlockData_absE d psi c j) ==>
                                                 CL_Semantics_interp L
                                                   (CL_Semantics_consList fs
                                                      (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d)
                                                         psi
                                                         rhop
                                                         X))
                                                   e =
                                                   CL_Semantics_interp L
                                                     (CL_Semantics_consList fs
                                                        (CL_Model_LfpDatum_frame L
                                                           (CL_Model_BlockData_toLfp d)
                                                           psi
                                                           rhop
                                                           X'))
                                                     e)))))))))))))))
Proof
  let
fun walk solve done args th =
      if boolSyntax.is_imp (concl th) then
        mp_tac th >> impl_tac >- solve >> disch_then (walk solve done args)
      else case args of
        [] => done th
      | q::qs => Q.SPEC_THEN q (walk solve done qs) th
fun solve ts = FIRST (map (fn t => t >> NO_TAC) ts)
val use_h = walk (solve [simp [], fs [CL_NestCtx_hiAt_def], fs [Abbr‘D’, Abbr‘R’]]) strip_assume_tac

fun is_atom t = numSyntax.is_less t orelse numSyntax.is_leq t orelse numSyntax.is_greater t orelse numSyntax.is_geq t orelse
   (is_eq t andalso type_of (lhs t) = numSyntax.num)
fun is_arith t = is_atom t orelse
   (is_neg t andalso is_arith (dest_neg t)) orelse
   (is_conj t andalso is_arith (fst (dest_conj t)) andalso is_arith (snd (dest_conj t))) orelse
   (is_disj t andalso is_arith (fst (dest_disj t)) andalso is_arith (snd (dest_disj t))) orelse
   (is_imp t andalso not (is_neg t) andalso is_arith (fst (dest_imp t)) andalso is_arith (snd (dest_imp t)))
val ARITH_A0 : tactic = fn (asl, g) =>
  (MAP_EVERY (mp_tac o ASSUME) (filter is_arith asl) >> rpt (pop_assum kall_tac) >> decide_tac) (asl, g)
val ARITH_A : tactic = fn (asl, g) =>
  (if is_arith g then ARITH_A0 else (CCONTR_TAC >> ARITH_A0)) (asl, g)
val b2T =
  Cases_on ‘i < l’ >| [
    Cases_on ‘ord (l - 1 - i)’ >- metis_tac [] >>
    (ARITH_A ORELSE (
    ‘~CL_structUsedLater tyN 0 (l - 1 - i)’ by (first_x_assum irule >> fs [Abbr‘ord’] >> ARITH_A) >>
    ‘l + (LENGTH d.memberNames + d.nP) − 1 − i = d.nP + LENGTH d.memberNames + (l - 1 - i) /\
     l + (LENGTH d.memberNames + d.nP) − i = d.nP + LENGTH d.memberNames + (l - 1 - i) + 1’ by ARITH_A >>
    qpat_x_assum ‘_ = _ + (l - 1 - i) + 1’ (fn e2 => qpat_x_assum ‘_ = _ + (l - 1 - i)’ (fn e1 =>
      qpat_x_assum ‘CL_Expr_nestOcc [] _ _ nd’ (mp_tac o PURE_REWRITE_RULE [e1, e2]))) >>
    qspecl_then [‘ctx’, ‘SND ctor’, ‘l - 1 - i’, ‘l’, ‘tyN’, ‘xsRest’, ‘xs’, ‘x’] mp_tac CL_Model_u4_nestOcc >>
    impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
    impl_tac >- ARITH_A >> impl_tac >- ARITH_A >> impl_tac >- simp [] >>
    qpat_x_assum ‘CL_Expr_ErasedEq _ nd’ (fn h => PURE_REWRITE_TAC [MATCH_MP CL_Model_erasedEq_nestOcc h]) >>
    qpat_x_assum ‘CL_NestCtx_hiAt ctx 0 = d.nP + LENGTH d.memberNames’ (fn h => PURE_REWRITE_TAC [h]) >>
    metis_tac [])),
    first_x_assum (qspec_then ‘i’ strip_assume_tac) >>
    qpat_x_assum ‘_ + _ <= i ==> _’ irule >> ARITH_A]
val b3ag =
   simp [CL_Semantics_AgreeOff_def] >> qx_gen_tac ‘q’ >> strip_tac >>
   qpat_x_assum ‘CL_Semantics_TAgr _ _ _ _ _’ (strip_assume_tac o REWRITE_RULE [CL_Semantics_TAgr_def]) >>
   first_x_assum (qspec_then ‘q’ strip_assume_tac) >>
   Cases_on ‘q < i’
   >- (qpat_x_assum ‘q < i ==> _’ irule >> simp [] >>
       qpat_x_assum ‘!jj. _’ (qspec_then ‘i - 1 - q’ mp_tac) >>
       disch_then strip_assume_tac >> fs [CL_Model_LfpDatum_fieldSlot_def] >> ARITH_A) >>
   qpat_x_assum ‘_ + _ <= q ==> _’ irule >>
   qpat_x_assum ‘~CL_Model_holeP _ _ _ _’ (assume_tac o REWRITE_RULE [CL_Model_holeP_def]) >>
   ARITH_A
  in
(rpt (gen_tac ORELSE strip_tac)) >>
(use_h [‘L’, ‘env’, ‘FST mp’, ‘psi’, ‘FF’, ‘d’, ‘lps’, ‘formers’, ‘p1’, ‘isRec’,
         ‘p’, ‘cvTa0’, ‘fvsP’, ‘rest’, ‘holes’, ‘c’, ‘j’, ‘ctor’, ‘crest’, ‘ty’, ‘u’,
         ‘tyN’, ‘ksD’, ‘ts’] CL_Model_blockCtorHoleCtx) >>
(qabbrev_tac ‘ctx = CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)’) >>
(‘LENGTH ctx.names = d.k /\ ctx.nP = d.nP /\ ctx.nIdxs = d.nIdxs’ by
      fs [Abbr‘ctx’, CL_BlockShape_nestCtx_def]) >>
(‘!t. t < d.k ==> LENGTH ((CL_Model_BlockData_toLfp d).ids t psi) = CL_List_getD ctx.nIdxs t 0’ by
      (fs [CL_Model_BlockNamesOk_def] >> rpt strip_tac >>
       qpat_x_assum ‘CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _’ mp_tac >>
       simp [CL_Model_BlockHoleCtxFacts_def] >>
       disch_then (qspec_then ‘t’ (qspec_then ‘EL t formers’ mp_tac) o CONJUNCT1) >>
       simp [oEL_EQ_EL, CL_Model_FormerData_def, CL_Model_BlockData_nIdxAt_def,
             CL_Model_BlockData_toLfp_def, CL_Model_BlockData_IdsM_def, LENGTH_DROP])) >>
(qabbrev_tac ‘Delta = REVERSE (CL_Model_BlockData_holeCtx d psi)’) >>
(qabbrev_tac ‘D = CL_Model_BlockData_toLfp d’) >>
(qabbrev_tac ‘R = CL_Model_LfpDatum_accRel L D psi rhop’) >>
(‘!X. CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
        CL_Semantics_Sat L Delta (CL_Model_LfpDatum_frame L D psi rhop X)’ by
      (rpt strip_tac >> first_x_assum irule >> simp [] >>
       irule CL_SetTheory_InTupleSpace_toU >> simp [])) >>
(use_h [‘L’, ‘env’, ‘FST mp’, ‘d’, ‘psi’, ‘rhop’, ‘ctx’, ‘Delta’]
      CL_Model_holeRelA_accRel) >>
(‘!rho rho0. R rho rho0 ==> CL_Semantics_FieldsOkB L (CL_Model_BlockData_w d psi) rho abN’ by
      (simp [Abbr‘R’, CL_Model_LfpDatum_accRel_def] >> metis_tac [])) >>
(qpat_x_assum ‘CL_MemberCtorD _ _ _ _ _ _ _ _’
      (strip_assume_tac o REWRITE_RULE [CL_MemberCtorD_def])) >>
(qabbrev_tac ‘B = CL_Term_Term_mkAppN (CL_Term_Term_bvar (SND ctor + (d.k - 1 - c)))
                     (CL_Model_BlockData_absE d psi c j)’) >>
(qspec_then ‘L’ mp_tac memberCtorD_acc' >> simp [] >>
   disch_then (qspecl_then [‘env’, ‘psi’, ‘mp’] mp_tac) >> simp [] >>
   disch_then (qspecl_then [‘CL_Model_BlockData_w d psi’, ‘ctx’, ‘FF’, ‘SND ctor’, ‘crest’, ‘cur’, ‘ksD’, ‘nds’, ‘ts’] mp_tac) >> simp [] >>
   ‘LENGTH d.memberNames + d.nP = d.nP + d.k’ by simp [] >> pop_assum (fn h => REWRITE_TAC [h]) >>
   impl_tac >- simp [] >>
   disch_then (qspecl_then [‘Delta’, ‘CL_Semantics_mkPisAV abD B’, ‘R’] mp_tac) >>
   impl_tac >- (rpt conj_tac >> fs [] >> fs [Abbr ‘R’, Abbr ‘D’] >> rfs []) >>
   impl_tac >- simp [] >> impl_tac >- simp [] >>
   impl_tac >- (qpat_x_assum ‘CL_Model_HoleRelA _ _ _ _ _ _ _ _ _ _’ mp_tac >> simp [Abbr ‘R’, Abbr ‘D’]) >>
   strip_tac) >>
(‘CL_Model_HoleRelA L env (FST mp) psi (CL_Model_BlockData_w d psi) ctx [] (CL_NestCtx_hiAt ctx 0) Delta R’ by simp [Abbr ‘R’, Abbr ‘D’]) >>
(‘!rho rho0. R rho rho0 ==> CL_Semantics_Sat L Delta rho /\ CL_Semantics_Sat L Delta rho0’ by
      fs [CL_Model_HoleRelA_def]) >>
(‘!rho rho0. R rho rho0 ==> CL_Model_BlockData_w d psi <> 0 ==>
                 CL_Semantics_FieldsBound L (CL_Model_BlockData_w d psi) rho abN’ by
      (rpt strip_tac >> irule CL_Semantics_FieldsOkB_toBound >> simp [] >> metis_tac [])) >>
(use_h [‘d’, ‘psi’, ‘ctx’] CL_Model_holeQ_top_iff) >>
(qspec_then ‘L’ mp_tac CL_Model_teleAccP_of_piAccThen >> simp [] >>
   disch_then (qspecl_then [‘CL_Model_BlockData_w d psi’, ‘ctx’, ‘[]’, ‘CL_Model_ResultIdxConst L’,
       ‘abD’, ‘abN’, ‘B’, ‘CL_NestCtx_hiAt ctx 0’, ‘0’, ‘nds’, ‘Delta’, ‘R’,
       ‘CL_Model_LfpDatum_MemberQ D psi’] mp_tac) >>
   rpt (impl_tac >- FIRST [first_assum ACCEPT_TAC, simp [] >> NO_TAC, fs [Abbr ‘D’] >> NO_TAC,
         qpat_x_assum ‘CL_Model_PiAccThen _ _ _ _ _ _ _ _ _ _’ mp_tac >> simp [] >> NO_TAC]) >> strip_tac) >>
(‘CL_EnvWF env’ by fs [CL_Model_EnvModel_def] >>
   ‘CL_Expr_looseBVarsBounded 0 crest /\ CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) tyN’ by
     (qpat_x_assum ‘CL_Model_Rules_Frame _ tyN’ mp_tac >> qpat_x_assum ‘CL_Model_Rules_Frame _ crest’ mp_tac >>
      simp [CL_Model_Rules_Frame_def])) >>
(use_h [‘env’, ‘ctx’, ‘FF’, ‘SND ctor’, ‘crest’, ‘tyN’, ‘cur’, ‘ksD’, ‘nds’, ‘ts’]
      CL_Model_memberCtorD_open) >>
(rename1 ‘CL_openPisAtFvars (SND ctor) tyN (CL_NestCtx_hiAt ctx 0) = SOME (xs,xsRest)’) >>
(‘!i. i < SND ctor ==> CL_List_getD ksD i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary ==>
          ~CL_structUsedLater tyN 0 i’ by
      (rpt strip_tac >> qpat_x_assum ‘~EXISTS _ (COUNT_LIST _)’ mp_tac >>
       PURE_REWRITE_TAC [EXISTS_MEM, MEM_COUNT_LIST] >> BETA_TAC >> metis_tac [])) >>
(qspecl_then [‘FST mp’, ‘env’, ‘psi’, ‘SND ctor’, ‘d.nP + d.k’, ‘tyN’, ‘xs’, ‘xsRest’,
         ‘CL_Semantics_mkPisAV abN B’] mp_tac CL_Model_denote_openPis >>
   impl_tac >- (qpat_x_assum ‘CL_openPisAtFvars (SND ctor) tyN _ = _’ mp_tac >> simp []) >>
   impl_tac >- simp [] >> strip_tac) >>
(‘pps = abN’ by
      (qpat_x_assum ‘CL_Semantics_stripPisAV _ _ = _’ mp_tac >>
       qpat_x_assum ‘LENGTH abN = SND ctor’ (fn h => SUBST1_TAC (SYM h) >> assume_tac h) >>
       simp [CL_Model_stripPisAV_mkPisAV])) >>
(qpat_x_assum ‘pps = abN’ SUBST_ALL_TAC) >>
(‘LENGTH xs = SND ctor’ by metis_tac [CL_Verify_openPisAtFvars_length]) >>
(qabbrev_tac ‘ord = \i. CL_List_getD ksD i CL_NestFieldKind_ordinary = CL_NestFieldKind_ordinary’) >>
(qexistsl_tac [‘ord’, ‘\l tau. if l < SND ctor then Af l tau else CL_SetTheory_empty L’]) >>
(simp [] >> rpt conj_tac) >|
[(qpat_x_assum ‘abN = CL_Model_BlockData_absF _ _ _ _’ (fn h => SUBST1_TAC (SYM h) >> assume_tac h) >>
   qspec_then ‘L’ mp_tac CL_Model_TeleAccP_congr >> simp [] >> disch_then irule >>
   qexists_tac ‘Af’ >> simp [FUN_EQ_THM] >>
fs []),
(map_every qx_gen_tac [‘l’, ‘tau’, ‘tau'’] >> strip_tac >> Cases_on ‘l < SND ctor’ >> simp [] >>
‘?x. oEL l xs = SOME x’ by metis_tac [oEL_EQ_EL] >>
qpat_x_assum ‘!i x. oEL i xs = SOME x ==> ?k nd. _’ (qspecl_then [‘l’, ‘x’] mp_tac) >> simp [] >> strip_tac >>
qpat_x_assum ‘!i nd. _ ==> _ ==> CL_Semantics_InvOn _ _’ (qspecl_then [‘l’, ‘nd’] mp_tac) >>
   simp [CL_Semantics_InvOn_def] >> disch_then (qspecl_then [‘tau’, ‘tau'’] mp_tac) >> disch_then irule >>
‘CL_NestCtx_hiAt ctx 0 = d.nP + LENGTH d.memberNames’ by fs [] >>
   qpat_x_assum ‘CL_Semantics_TAgr _ _ _ _ _’ (strip_assume_tac o REWRITE_RULE [CL_Semantics_TAgr_def]) >>
   PURE_REWRITE_TAC [CL_Model_MentP_def, CL_Model_MentNH_def, CL_Model_holeP_def] >> qx_gen_tac ‘i’ >> strip_tac >> b2T),
(qpat_x_assum ‘abN = CL_Model_BlockData_absF _ _ _ _’ (fn h => REWRITE_TAC [SYM h] >> assume_tac h) >>
   map_every qx_gen_tac [‘i’, ‘G’] >> rpt strip_tac >>
   ‘i < SND ctor’ by (qpat_x_assum ‘oEL i abN = SOME G’ mp_tac >> simp [oEL_EQ_EL] >> strip_tac >> fs []) >>
   ‘?x. oEL i xs = SOME x’ by simp [oEL_EQ_EL] >>
   qpat_x_assum ‘!i x. oEL i xs = SOME x ==> ?k nd. _’ (qspecl_then [‘i’, ‘x’] mp_tac) >> simp [] >> strip_tac >>
   qpat_x_assum ‘!i x. oEL i xs = SOME x ==> ?p. oEL i abN = SOME p /\ _’ (qspecl_then [‘i’, ‘x’] mp_tac) >>
   simp [] >> strip_tac >>
   ‘k = CL_NestFieldKind_ordinary’ by
     (qpat_x_assum ‘ord i’ mp_tac >> simp [Abbr‘ord’, CL_List_getD_def, CL_Option_getD_def]) >>
   ‘CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0 + i) (CL_Expr_fvarTypeD x)’ by
     (qspecl_then [‘SND ctor’, ‘tyN’, ‘CL_NestCtx_hiAt ctx 0’, ‘xs’, ‘xsRest’] mp_tac CL_openPisAtFvars_typeWScoped >>
      simp []) >>
   ‘~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) (CL_Expr_fvarTypeD x)’ by
     (qpat_x_assum ‘CL_Expr_ErasedEq _ nd’ (fn h => simp [MATCH_MP CL_Model_erasedEq_nestOcc h])) >>
   ‘CL_NestCtx_hiAt ctx 0 = d.nP + d.k’ by fs [] >>
   ‘CL_Semantics_NoBVar (CL_Model_holeP (CL_NestCtx_hiAt ctx 0 + i) ctx.nP (CL_NestCtx_hiAt ctx 0)) G’ by
     (qspec_then ‘L’ mp_tac CL_Model_denote_noBVar_of_nestOcc >> simp [] >>
      disch_then (qspecl_then [‘env’, ‘FST mp’] mp_tac) >> simp [] >>
      disch_then (qspecl_then [‘psi’, ‘ctx.names’, ‘ctx.nP’, ‘CL_NestCtx_hiAt ctx 0’,
         ‘CL_NestCtx_hiAt ctx 0 + i’, ‘CL_Expr_fvarTypeD x’, ‘G’] mp_tac) >>
      simp []) >>
‘CL_Semantics_NoBVar (\q. ?jj. jj < i /\ ~ord jj /\ CL_Model_LfpDatum_fieldSlot jj i q) G’ by
  (qspecl_then [‘G’, ‘\jj q. jj < i /\ ~ord jj /\ CL_Model_LfpDatum_fieldSlot jj i q’] (irule o BETA_RULE) CL_Model_noBVar_exists' >>
   qx_gen_tac ‘jj’ >>
   Cases_on ‘jj < i /\ ~ord jj’
   >- (‘~CL_structUsedLater tyN 0 jj’ by (first_x_assum irule >> fs [Abbr‘ord’] >> ARITH_A) >>
       irule CL_Semantics_NoBVar_mono >> qexists_tac ‘CL_Model_LfpDatum_fieldSlot jj i’ >> simp [] >>
       qspec_then ‘L’ mp_tac CL_Model_u4_fieldSlot >> simp [] >>
       disch_then (qspecl_then [‘env’, ‘FST mp’] mp_tac) >> simp [] >>
       disch_then (qspecl_then [‘psi’, ‘ctx’, ‘SND ctor’, ‘jj’, ‘i’, ‘tyN’, ‘xsRest’, ‘xs’, ‘x’, ‘G’] mp_tac) >>
       simp [] >> disch_then irule >> ARITH_A) >>
   irule CL_Semantics_NoBVar_mono >>
   qexists_tac ‘CL_Model_holeP (CL_NestCtx_hiAt ctx 0 + i) ctx.nP (CL_NestCtx_hiAt ctx 0)’ >>
   simp [] >> rpt strip_tac >> fs []) >>
qspec_then ‘L’ mp_tac CL_Semantics_interp_congr_noBVar >> simp [] >> disch_then irule >>
   qexists_tac ‘\q. CL_Model_holeP (CL_NestCtx_hiAt ctx 0 + i) ctx.nP (CL_NestCtx_hiAt ctx 0) q \/
                   ?jj. jj < i /\ ~ord jj /\ CL_Model_LfpDatum_fieldSlot jj i q’ >>
   rpt conj_tac >|
[(qspecl_then [‘CL_Model_holeP (CL_NestCtx_hiAt ctx 0 + i) ctx.nP (CL_NestCtx_hiAt ctx 0)’,
   ‘\q. ?jj. jj < i /\ ~ord jj /\ CL_Model_LfpDatum_fieldSlot jj i q’, ‘G’] (mp_tac o BETA_RULE) CL_Model_noBVar_or >> simp []),
 b3ag]),
(qpat_x_assum ‘abN = CL_Model_BlockData_absF _ _ _ _’ (fn h => REWRITE_TAC [SYM h] >> assume_tac h) >>
   rpt strip_tac >>
   qpat_x_assum ‘CL_Model_ResultIdxConst _ _ B’ mp_tac >> simp [Abbr ‘B’] >> strip_tac >>
   qspec_then ‘L’ mp_tac CL_Model_resC_of_resultIdxConst >> simp [] >>
disch_then (qspecl_then [‘R’, ‘CL_Model_BlockData_absF d psi c j’, ‘SND ctor + (LENGTH d.memberNames − (c + 1))’, ‘CL_Model_BlockData_absE d psi c j’] mp_tac) >>
   impl_tac >- simp [] >>
   disch_then (qspecl_then [‘CL_Model_LfpDatum_frame L D psi rhop X’, ‘CL_Model_LfpDatum_frame L D psi rhop X'’] mp_tac) >>
   impl_tac >- (simp [Abbr ‘R’, CL_Model_LfpDatum_accRel_def] >> qexistsl_tac [‘X’, ‘X'’] >> simp []) >>
   disch_then (qspec_then ‘fs’ mp_tac) >> fs [] >>
disch_then irule >> rpt conj_tac >>
qpat_x_assum ‘abN = _’ (fn h => RULE_ASSUM_TAC (REWRITE_RULE [h])) >> fs [])]
  end
QED

