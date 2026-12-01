Theory CL3_Model_Inductives_BlockPosRun_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.looseBVarsBounded_nestCrest  Model_Inductives_BlockPosRun.lean:234 *)
Theorem CL_Model_looseBVarsBounded_nestCrest:
  !(names:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (cty:CL_Expr) (crest:CL_Expr).
    CL_Expr_looseBVarsBounded 0 cty ==>
    (!(x:CL_Expr). MEM x (ds ++ holes) ==> (?(i:num) (ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
    CL_nestCrest names us ds holes cty = SOME crest ==>
    CL_Expr_looseBVarsBounded 0 crest
Proof
  rw [CL_nestCrest_def, CL_nestCanonCrest_def, OPTION_MAP_EQ_SOME] >>
  irule CL_looseBVarsBounded_replaceFVars >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum ‘!x. _’ (qspec_then ‘r’ mp_tac) >>
      impl_tac
      >- (Cases_on ‘i < LENGTH ds’ >> fs [CL_nestKeyMap_def, oEL_EQ_EL] >>
          simp [MEM_EL] >>
          FIRST [disj1_tac >> qexists_tac ‘i’ >> fs [] >> NO_TAC,
                 disj2_tac >> qexists_tac ‘i - LENGTH ds’ >> fs [] >> NO_TAC]) >>
      rpt strip_tac >> gvs [CL_Expr_looseBVarsBounded_def]) >>
  irule CL_Expr_looseBVarsBounded_replaceApps >> conj_tac
  >- (rpt gen_tac >> strip_tac >> drule CL_nestCanonSub_some >>
      simp [CL_Expr_looseBVarsBounded_def] >>
      rpt strip_tac >> gvs [CL_Expr_looseBVarsBounded_def]) >>
  irule CL_looseBVarsBounded_instPisWith >>
  qexistsl_tac [‘CL_nestPhs (LENGTH ds)’, ‘cty’] >>
  fs [CL_nestPhs_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs [CL_Expr_looseBVarsBounded_def]
QED
