Theory CL3_Model_Inductives_TargetOutRow_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Denote_Inst_1 CLT_Term_Subst CLT_Kernel_Env CLT_Verify_Shift
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env
  CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_Inductives_RecCheck_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denoteSpine_liftD  Model_Inductives_TargetOutRow.lean:53 *)
Theorem CL_Model_denoteSpine_liftD:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num).
    (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!(d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
       CL_Verify_DenoteSpine acval env phi d ass vs ==>
       (!(x:CL_Expr). MEM x ass ==> CL_Expr_WScoped d x) ==>
       (!(k:num).
          CL_Verify_DenoteSpine acval env phi (d + k) ass
            (MAP (\(x:CL_Term_Term). CL_Term_Term_liftN k x 0) vs)))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> conj_tac
  >- simp [CL_Verify_DenoteSpine_nil] >>
  rpt gen_tac >> strip_tac >> simp [] >> strip_tac >> gen_tac >>
  irule CL_Verify_DenoteSpine_cons >> conj_tac
  >- (qspecl_then [`env`, `phi`, `acval`] mp_tac CL_Verify_denote_lift >>
      simp [] >> disch_then (qspecl_then [`d`, `a`] mp_tac) >>
      simp [] >> disch_then (qspec_then `d + k` mp_tac) >> simp []) >>
  first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Model.tgtRs_ctors  Model_Inductives_TargetOutRow.lean:68 *)
Theorem CL_Model_tgtRs_ctors:
  !(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
    oEL j (CL_tgtRs out) = SOME r ==> SND (SND (SND r)) = (CL_Model_tgtMajor out j).ctors
Proof
  rw [CL_tgtRs_def, oEL_EQ_EL, EL_MAP, CL_Model_tgtMajor_def,
      CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED
