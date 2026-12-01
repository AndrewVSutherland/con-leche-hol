Theory CL3_Model_IndTowerRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CL_Verify_Denote_1 CLT_Kernel_ExprOps CL_Verify_Denote_IndFrame_1 CL_Kernel_ExprOps_1
  CL3_Model_IndTele_1 CL_Verify_Denote_Lemmas_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem openPisAtFvars_read_step[local]:
  CL_openPisAtFvars (SUC n) e j = SOME (fvs, body) ==>
  ?dom b tail. e = CL_Expr_forallE dom b /\
    fvs = CL_Expr_fvar j dom :: tail /\
    CL_openPisAtFvars n (CL_Expr_instantiate1 b (CL_Expr_fvar j dom) 0)
      (j + 1) = SOME (tail, body)
Proof
  Cases_on `e` >> simp [CL_openPisAtFvars_def, AllCaseEqs()] >> metis_tac []
QED

Theorem piTeleAV_read_length[local]:
  !k TT Gamma R. CL_Model_PiTeleAV k TT Gamma R ==> LENGTH Gamma = k
Proof
  ho_match_mp_tac CL_Model_PiTeleAV_ind >> simp []
QED

(* Lean: ConLeche.Model.openPisAtFvars_denotePTele  Model_IndTowerRead.lean:33 *)
Theorem CL_Model_openPisAtFvars_denotePTele:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (k:num) (e:CL_Expr) (j:num) (fvs:CL_Expr list) (body:CL_Expr) (TT:CL_Term_Term).
    CL_openPisAtFvars k e j = SOME (fvs, body) ==>
    CL_Verify_denote acval env phi j e = SOME TT ==>
    (?(Gamma:CL_Term_Term list) (R:CL_Term_Term).
       CL_Model_PiTeleAV k TT Gamma R /\
       CL_Verify_denote acval env phi (j + k) body = SOME R /\
       (!(i:num) (x:CL_Expr).
          oEL i fvs = SOME x ==>
          CL_Verify_denote acval env phi (j + i) (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD x) =
            SOME (CL_List_getD Gamma (k - 1 - i) CL_Term_instInhabitedTerm)))
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- (simp [CL_openPisAtFvars_def, oEL_def] >> rpt strip_tac >>
      qexists_tac `[]` >> simp [CL_Model_PiTeleAV_nil]) >>
  rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP openPisAtFvars_read_step) >>
  gvs [] >>
  disch_then (strip_assume_tac o MATCH_MP CL_Verify_denote_forallE_inv) >>
  gvs [] >>
  qpat_x_assum `!e j fvs body TT. _`
    (fn ih => drule_then (fn th => drule_then strip_assume_tac th) ih) >>
  `LENGTH Gamma = k` by metis_tac [piTeleAV_read_length] >>
  `LENGTH tail = k` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  qexistsl_tac [`Gamma ++ [ta]`, `R`] >>
  conj_tac >- metis_tac [CL_Model_PiTeleAV_cons, ADD1] >>
  conj_tac
  >- (`j + SUC k = (j + 1) + k` by decide_tac >> gvs [ADD1]) >>
  Cases_on `i`
  >- fs [oEL_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def, CL_List_getD_def,
           CL_Option_getD_def, oEL_THM, EL_APPEND_EQN] >>
  simp [oEL_def] >> rpt strip_tac >>
  `n < k` by fs [oEL_EQ_EL] >>
  `k - (n + 1) < LENGTH Gamma` by (simp [] >> decide_tac) >>
  `oEL (k - (n + 1)) (Gamma ++ [ta]) = oEL (k - (n + 1)) Gamma`
    by simp [oEL_THM, EL_APPEND_EQN] >>
  `j + SUC n = n + (j + 1)` by decide_tac >>
  `k - SUC n = k - (n + 1)` by decide_tac >>
  qpat_x_assum `!i x. oEL i tail = SOME x ==> _`
    (drule_then mp_tac) >>
  asm_simp_tac bool_ss [CL_List_getD_def]
QED
