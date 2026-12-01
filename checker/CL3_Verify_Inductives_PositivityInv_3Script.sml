Theory CL3_Verify_Inductives_PositivityInv_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_CheckerBase CLT_Kernel_Level CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_UniformOcc_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_InstLevels_1
  CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkBlockPositivity_m2  Verify_Inductives_PositivityInv.lean:265 *)
Theorem CL_checkBlockPositivity_m2:
  !(ops:CL_CheckerOps_CheckM) (env1:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape) (kinds:CL_NestFieldKind list list list) (nfs:CL_Expr list list) (pos:CL_NestState).
    CL_PositivityRun ops env1 findQ p kinds nfs pos ==>
    (?(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
       CL_List_headQ (CL_BlockShape_formers p) = SOME cvTa0 /\
       CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) /\
       CL_nestHoles (CL_BlockShape_nestCtx p fvsP findQ) = SOME holes /\
       (!(c:num) (cs:(CL_ConstantVal # num) list).
          oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
          (!(j:num) (ctor:CL_ConstantVal # num).
             oEL j cs = SOME ctor ==>
             (?(A:CL_Expr).
                CL_nestRootCanon (CL_BlockShape_nestCtx p fvsP findQ) (FST ctor) = SOME A /\
                ~CL_Expr_nestOcc (CL_BlockShape_nestCtx p fvsP findQ).names 0 0 A))))
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac CL_checkBlockPositivity_inv >>
  qexistsl_tac [‘cvTa0’, ‘fvsP’, ‘rest’, ‘holes’] >> simp [] >>
  rpt strip_tac >>
  drule_then assume_tac CL_nestUniform_inv >>
  irule CL_nestRootCanon_nestOcc_zero >>
  metis_tac [oEL_EQ_EL, MEM_EL]
QED

(* Lean: ConLeche.checkBlockPositivity_inv_gen  Verify_Inductives_PositivityInv.lean:285 *)
Theorem CL_checkBlockPositivity_inv_gen:
  !(ops:CL_CheckerOps_CheckM) (env1:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape) (kinds:CL_NestFieldKind list list list) (nfs:CL_Expr list list) (pos:CL_NestState).
    CL_PositivityRun ops env1 findQ p kinds nfs pos ==>
    (!(c:num) (cs:(CL_ConstantVal # num) list).
       oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
       (!(ctor:CL_ConstantVal # num). MEM ctor cs ==> (FST ctor).levelParams = CL_BlockShape_lps p)) ==>
    (?(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
       CL_List_headQ (CL_BlockShape_formers p) = SOME cvTa0 /\
       CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) /\
       CL_nestHoles (CL_BlockShape_nestCtx p fvsP findQ) = SOME holes /\
       (!(c:num) (cs:(CL_ConstantVal # num) list).
          oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
          (!(j:num) (ctor:CL_ConstantVal # num).
             oEL j cs = SOME ctor ==>
             (?(crest:CL_Expr) (tyN:CL_Expr).
                CL_nestCrest (CL_BlockShape_nestCtx p fvsP findQ).names
                  (MAP CL_Level_param (CL_BlockShape_lps p))
                  fvsP
                  holes
                  (FST ctor).type =
                  SOME crest /\
                CL_List_getD (CL_List_getD nfs c []) j CL_instInhabitedExpr = tyN /\
                (?(ty:CL_Expr) (u:CL_Level).
                   ops.inferType env1 (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP findQ) 0) crest =
                     CL_Except_ok ty /\
                   ops.ensureSort env1 (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP findQ) 0) ty =
                     CL_Except_ok u) /\
                CL_Expr_allLevelParamsDefined (CL_BlockShape_lps p) tyN /\
                (?(xq:CL_Expr list # CL_Expr).
                   CL_openPisAtFvars (SND ctor) tyN (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP findQ) 0) =
                     SOME xq /\
                   CL_checkStructFieldSortsI_CheckM ops env1
                     (CL_Level_isEquiv p.resSort CL_Level_zero = SOME T)
                     F
                     p.resSort
                     (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP findQ) 0)
                     (FST xq)
                     []
                     (SND ctor) =
                     CL_Except_ok ()) /\
                (?(A:CL_Expr).
                   CL_nestCanonCrest (CL_BlockShape_nestCtx p fvsP findQ).names
                     (MAP CL_Level_param (CL_BlockShape_lps p))
                     p.nP
                     (FST ctor).type =
                     SOME A /\
                   ~CL_Expr_nestOcc (CL_BlockShape_nestCtx p fvsP findQ).names 0 0 A)))))
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule_then strip_assume_tac CL_checkBlockPositivity_inv >>
  qexistsl_tac [‘cvTa0’, ‘fvsP’, ‘rest’, ‘holes’] >> simp [] >>
  rpt strip_tac >>
  drule_then strip_assume_tac CL_nestRoot_inv >>
  first_x_assum (qspecl_then [‘c’, ‘cs’] mp_tac) >> simp [] >> strip_tac >>
  drule_then strip_assume_tac CL_nestCtors_typed >>
  first_x_assum (qspecl_then [‘j’, ‘ctor’] mp_tac) >> simp [] >> strip_tac >>
  ‘MEM ctor cs’ by metis_tac [oEL_EQ_EL, MEM_EL] >>
  ‘(FST ctor).levelParams = CL_BlockShape_lps p’ by metis_tac [] >>
  ‘oEL j os = SOME (EL j os)’ by metis_tac [oEL_EQ_EL] >>
  drule_then (qspecl_then [‘c’, ‘cs’, ‘os’] mp_tac) CL_checkAbsCtorSortsAll_inv >>
  simp [] >> strip_tac >>
  drule_then (qspecl_then [‘j’, ‘ctor’, ‘EL j os’] mp_tac) CL_checkAbsCtorSorts_inv >>
  simp [] >> strip_tac >>
  ‘?A. CL_nestRootCanon (CL_BlockShape_nestCtx p fvsP findQ) (FST ctor) = SOME A /\
       ~CL_Expr_nestOcc (CL_BlockShape_nestCtx p fvsP findQ).names 0 0 A’ by
    (irule CL_nestRootCanon_nestOcc_zero >>
     drule_then irule CL_nestUniform_inv >> metis_tac [oEL_EQ_EL, MEM_EL]) >>
  mp_tac (Q.ISPECL [‘outs : (CL_NestFieldKind list # CL_Expr) list list’,
                     ‘SND : CL_NestFieldKind list # CL_Expr -> CL_Expr’,
                     ‘c:num’, ‘j:num’, ‘os : (CL_NestFieldKind list # CL_Expr) list’,
                     ‘EL j (os : (CL_NestFieldKind list # CL_Expr) list)’] CL_outs_getD) >>
  simp [] >> disch_then (qspec_then ‘CL_instInhabitedExpr’ assume_tac) >>
  qexists_tac ‘crest’ >>
  gs [ETA_AX, CL_nestRootCanon_def, CL_BlockShape_nestCtx_def,
      CL_Expr_instantiateLevelParams_self] >>
  rpt conj_tac >> metis_tac []
QED
