Theory CL3_Model_Inductives_PosFieldLeaf_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_ExprOps
  CL_Verify_Abstract_1 CL_Verify_Shift_1 CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_CoreDefs
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_PosFieldLeaf_1 CL3_Model_Inductives_PosFieldLeaf_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.posD_field_scoped  Model_Inductives_PosFieldLeaf.lean:219 *)
Theorem CL_Model_posD_field_scoped:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
    (!(J:CL_PosJ) (ts:CL_PosTree list).
       CL_PosD ops env ctx J ts ==>
       (case J of CL_PosJ_field _ dep _ e _ nd => CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep nd | _ => T))
Proof
  rpt gen_tac >> strip_tac >>
  ho_match_mp_tac CL_PosD_ind >> simp [] >> rpt conj_tac >>
  rpt strip_tac
  >- (IF_CASES_TAC >> metis_tac [])
  >- (qpat_x_assum `!d e w. _` (drule_all_then mp_tac) >>
      simp [CL_Expr_WScoped_def] >>
      metis_tac [CL_Expr_WScoped_instantiate1, CL_WScoped_abstract1]) >>
  metis_tac []
QED
