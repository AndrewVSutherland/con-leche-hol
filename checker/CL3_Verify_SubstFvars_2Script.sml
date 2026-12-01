Theory CL3_Verify_SubstFvars_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Level CL_Kernel_Name_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
  CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4 CL3_Verify_SubstFvars_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem canon_hole_inst_local[local]:
  !names lps us n.
    MAP (CL_Level_subst lps us) (MAP CL_Level_param lps) = us ==>
    !e. ~CL_Expr_nestOcc names 0 0
           (CL_Expr_replaceApps (CL_nestCanonSub names (MAP CL_Level_param lps) n) 0 n e) ==>
      case CL_Expr_appHoleQ (CL_nestCanonSub names (MAP CL_Level_param lps) n) 0 n e of
        NONE => CL_Expr_appHoleQ (CL_nestCanonSub names us n) 0 n
                  (CL_Expr_instantiateLevelParams lps us e) = NONE
      | SOME h => CL_Expr_appHoleQ (CL_nestCanonSub names us n) 0 n
                    (CL_Expr_instantiateLevelParams lps us e) = SOME h /\
                  CL_Expr_instantiateLevelParams lps us h = h
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_phAppQ 0 e n` >>
  simp [CL_Expr_appHoleQ_def, CL_Expr_phAppQ_instantiateLevelParams] >>
  PairCases_on `x` >>
  Cases_on `MEM x0 names` >> Cases_on `x1 = MAP CL_Level_param lps` >>
  gvs [CL_Expr_appHoleQ_def, CL_Expr_phAppQ_instantiateLevelParams,
       CL_Expr_nestCanonSub_eq, CL_Expr_instantiateLevelParams_def, CL_Level_subst_def] >>
  `CL_Expr_appHoleQ (CL_nestCanonSub names (MAP CL_Level_param lps) n) 0 n e = NONE`
    by simp [CL_Expr_appHoleQ_def, CL_Expr_nestCanonSub_eq] >>
  mp_tac (Q.SPECL [`CL_nestCanonSub names (MAP CL_Level_param lps) n`,
                   `0`, `n`, `names`, `0`, `0`, `x0`, `x1`]
                  CL_Expr_nestOcc_replaceApps_head) >>
  simp [] >> disch_then (qspecl_then [`n`, `e`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Expr.replaceApps_canon_instantiateLevelParams  Verify_SubstFvars.lean:241 *)
Theorem CL_Expr_replaceApps_canon_instantiateLevelParams:
  !(names:CL_Name list) (lps:CL_Name list) (us:CL_Level list) (n:num).
    MAP (CL_Level_subst lps us) (MAP CL_Level_param lps) = us ==>
    (!(t:CL_Expr).
       ~CL_Expr_nestOcc names 0 0
          (CL_Expr_replaceApps (CL_nestCanonSub names (MAP CL_Level_param lps) n) 0 n t) ==>
       CL_Expr_replaceApps (CL_nestCanonSub names us n) 0 n (CL_Expr_instantiateLevelParams lps us t) =
         CL_Expr_instantiateLevelParams lps us
           (CL_Expr_replaceApps (CL_nestCanonSub names (MAP CL_Level_param lps) n) 0 n t))
Proof
  rpt gen_tac >> disch_tac >> Induct >>
  TRY (simp (List.drop (CONJUNCTS CL_Expr_replaceApps_def, 2) @
             [CL_Expr_instantiateLevelParams_def, CL_Expr_nestOcc_def]) >>
       rpt strip_tac >> asm_simp_tac (srw_ss ()) [] >> NO_TAC) >>
  rpt strip_tac >>
  drule_then (drule_then mp_tac) canon_hole_inst_local >>
  BasicProvers.TOP_CASE_TAC >> strip_tac >>
  gvs [CL_Expr_instantiateLevelParams_def, CL_Expr_replaceApps_const,
      CL_Expr_replaceApps_app, CL_Expr_nestOcc_def]
QED
