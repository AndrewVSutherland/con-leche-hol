Theory CL3_Model_IndSubst_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Term_Subst CL_Term_Subst_1 CL_Verify_Denote_Inst_1 CL3_Verify_Denote_TeleOpen_1 CL3_Model_IndSubst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.instSeqAV_liftN  Model_IndSubst.lean:254 *)
Theorem CL_Model_instSeqAV_liftN:
  !(ass:CL_Term_Term list) (t:num) (a:CL_Term_Term).
    LENGTH ass <= t + 1 ==>
    CL_Term_Term_instSeq ass t (CL_Term_Term_liftN (t + 1) a 0) =
      CL_Term_Term_liftN (t + 1 - LENGTH ass) a 0
Proof
  Induct >> simp [CL_Term_Term_instSeq_def] >> rpt strip_tac
  >> simp [CL_Model_AVExprSubst_inst_liftN_absorb]
  >> Cases_on `t`
  >- (`LENGTH ass = 0` by decide_tac >> gvs [CL_Term_Term_instSeq_def])
  >> `LENGTH ass <= n + 1` by decide_tac
  >> `SUC n + 1 - SUC (LENGTH ass) = n + 1 - LENGTH ass` by decide_tac
  >> simp [SUC_SUB1, ADD1]
  >> first_x_assum (qspecl_then [`n`, `a`] mp_tac)
  >> simp []
QED

(* Lean: ConLeche.Model.instSeqAV_bvar_hit  Model_IndSubst.lean:281 *)
Theorem CL_Model_instSeqAV_bvar_hit:
  !(ass:CL_Term_Term list) (c:num) (i:num) (x:CL_Term_Term).
    oEL (LENGTH ass - 1 - i) ass = SOME x ==>
    i < LENGTH ass ==>
    CL_Term_Term_instSeq ass (c + LENGTH ass - 1) (CL_Term_Term_bvar (c + i)) = CL_Term_Term_liftN c x 0
Proof
  Induct >> simp [] >> rpt strip_tac
  >> simp [CL_Term_Term_instSeq_def, CL_Term_Term_inst_bvar]
  >> Cases_on `i = LENGTH ass`
  >- (gvs [oEL_def]
      >> Cases_on `c + LENGTH ass`
      >- (`c = 0 /\ LENGTH ass = 0` by decide_tac
          >> gvs [CL_Term_Term_instSeq_def])
      >> simp []
      >> `LENGTH ass <= n + 1` by decide_tac
      >> simp [ADD1, CL_Model_instSeqAV_liftN]
      >> `n + 1 - LENGTH ass = c` by decide_tac >> simp [])
  >> `i < LENGTH ass` by decide_tac
  >> `LENGTH ass - i <> 0` by decide_tac
  >> fs [oEL_def]
  >> `c + SUC (LENGTH ass) - 2 = c + LENGTH ass - 1` by decide_tac
  >> first_x_assum (qspecl_then [`c`, `i`, `x`] mp_tac)
  >> simp [] >> decide_tac
QED

(* Lean: ConLeche.Model.instSeqAV_inst0  Model_IndSubst.lean:326 *)
Theorem CL_Model_instSeqAV_inst0:
  !(ass:CL_Term_Term list) (t:num) (X:CL_Term_Term) (b:CL_Term_Term).
    LENGTH ass <= t + 1 ==>
    CL_Term_Term_instSeq ass t (CL_Term_Term_inst X b 0) =
      CL_Term_Term_inst (CL_Term_Term_instSeq ass (t + 1) X) (CL_Term_Term_instSeq ass t b) 0
Proof
  Induct >> simp [CL_Term_Term_instSeq_def] >> rpt strip_tac
  >> simp [Once CL_Model_AVExprSubst_inst_inst_comm]
  >> Cases_on `t`
  >- (`LENGTH ass = 0` by decide_tac >> gvs [CL_Term_Term_instSeq_def])
  >> `LENGTH ass <= n + 1` by decide_tac
  >> simp [SUC_SUB1, ADD_CLAUSES]
  >> first_x_assum (qspecl_then
       [`n`, `CL_Term_Term_inst X h (SUC n + 1)`,
        `CL_Term_Term_inst b h (SUC n)`] mp_tac)
  >> simp [ADD1]
QED

(* Lean: ConLeche.Model.instSeqAV_liftN0  Model_IndSubst.lean:354 *)
Theorem CL_Model_instSeqAV_liftN0:
  !(vs:CL_Term_Term list) (t:num) (m:num) (Y:CL_Term_Term).
    LENGTH vs <= t + 1 ==>
    CL_Term_Term_instSeq vs (t + m) (CL_Term_Term_liftN m Y 0) =
      CL_Term_Term_liftN m (CL_Term_Term_instSeq vs t Y) 0
Proof
  Induct >> simp [CL_Term_Term_instSeq_def] >> rpt strip_tac
  >> simp [CL_Model_AVExprSubst_inst_liftN_comm]
  >> Cases_on `t`
  >- (`LENGTH vs = 0` by decide_tac >> gvs [CL_Term_Term_instSeq_def])
  >> `LENGTH vs <= n + 1` by decide_tac
  >> first_x_assum (qspecl_then [`n`, `m`, `CL_Term_Term_inst Y h (SUC n)`] mp_tac)
  >> simp [SUC_SUB1, ADD_CLAUSES]
QED
