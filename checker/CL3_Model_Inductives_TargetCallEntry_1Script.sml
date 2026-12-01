Theory CL3_Model_Inductives_TargetCallEntry_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Shift CLT3_Kernel_Error CLT3_Kernel_Name CL_Verify_Shift_1
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CL_Kernel_ExprOps_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_TargetNodeRb_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.replaceFVars_congr_below  Model_Inductives_TargetCallEntry.lean:42 *)
Theorem CL_Model_replaceFVars_congr_below:
  !(f:num -> CL_Expr option) (g:num -> CL_Expr option) (d:num).
    (!(v:num). v < d ==> f v = g v) ==>
    (!(X:CL_Expr). CL_Expr_fvarsBelow d X ==> CL_Expr_replaceFVars f X = CL_Expr_replaceFVars g X)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_replaceFVars_def]
QED

Theorem entry_replace_append:
  !ctx X anc x.
    CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH anc)) x ==>
    CL_Expr_replaceFVars (CL_nestHoleImg ctx (X ++ anc)) x =
    CL_Expr_replaceFVars (CL_nestHoleImg ctx anc) x
Proof
  rpt strip_tac >>
  irule CL_Model_replaceFVars_congr_below >>
  qexists_tac `CL_NestCtx_hiAt ctx (LENGTH anc)` >>
  simp [CL_Model_nestHoleImg_append, CL_Expr_WScoped_fvarsBelow]
QED

(* Lean: ConLeche.Model.entryDs_readback  Model_Inductives_TargetCallEntry.lean:62 *)
Theorem CL_Model_entryDs_readback:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (u:CL_PosTree).
    CL_PosNodeOk ops env ctx u ==>
    (!(X:CL_NestHole list).
       MAP (\(x:CL_Expr). CL_Expr_replaceFVars (CL_nestHoleImg ctx (X ++ CL_PosTree_anc u)) x)
         (CL_PosTree_key u).ds =
         MAP (CL_Model_nodeRb ctx (CL_PosTree_occ u)) (CL_PosTree_key u).ds)
Proof
  simp [CL_PosNodeOk_def] >>
  rpt gen_tac >> strip_tac >> gen_tac >>
  irule MAP_CONG >> simp [CL_Model_nodeRb_def] >>
  rpt strip_tac >> gvs [] >>
  TRY (irule entry_replace_append >> metis_tac []) >>
  `CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH ([]:CL_NestHole list))) x` by
    simp [] >>
  mp_tac (Q.SPECL [`ctx`, `X`, `[]`, `x`] entry_replace_append) >>
  mp_tac (Q.SPECL [`ctx`, `CL_PosTree_occ u`, `[]`, `x`] entry_replace_append) >>
  simp []
QED

(* Lean: ConLeche.Model.tele_field  Model_Inductives_TargetCallEntry.lean:90 *)
Theorem CL_Model_tele_field:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (prog:CL_NestHole list) (base:num) (nF:num) (crest:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (cur:CL_Expr) (ts:CL_PosTree list).
    CL_PosD ops env ctx (CL_PosJ_tele prog base nF 0 crest ks nds cur) ts ==>
    CL_Expr_looseBVarsBounded 0 crest ==>
    (!(i:num).
       i < nF ==>
       (?(e:CL_Expr) (k:CL_NestFieldKind) (nd:CL_Expr) (tsi:CL_PosTree list).
          oEL i nds = SOME nd /\
          CL_PosD ops env ctx (CL_PosJ_field prog (base + i) 0 e k nd) tsi /\
          CL_Expr_looseBVarsBounded 0 e /\
          (!(t:CL_PosTree). MEM t tsi ==> MEM t ts)))
Proof
  rpt gen_tac >> strip_tac >>
  drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) CL_posD_tele_open >>
  rpt strip_tac >>
  drule_then assume_tac CL_Verify_openPisAtFvars_length >>
  `oEL i xs = SOME (EL i xs)` by simp [oEL_THM] >>
  qpat_x_assum `!i x. _` (qspecl_then [`i`, `EL i xs`] mp_tac) >>
  simp [] >> strip_tac >>
  drule_all_then strip_assume_tac CL_Verify_openPisAtFvars_bounded >>
  qexistsl_tac [`CL_Expr_fvarTypeD (EL i xs)`, `k`, `nd`, `ts'`] >>
  simp [] >> first_x_assum irule >> metis_tac [MEM_EL]
QED
