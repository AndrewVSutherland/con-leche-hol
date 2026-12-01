Theory CL3_Model_IndPointKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Term_Subst
  CL_Term_Subst_1 CLT_Semantics_Interp CLT_Model_Env_Laws CLT_SetTheory_Core CL3_Verify_Denote_TeleOpen_1
  CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_Model_IndTele_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denoteSpine_getElem?'  Model_IndPointKit.lean:42 *)
Theorem CL_Model_denoteSpine_getElemQ':
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
    CL_Verify_DenoteSpine acval env phi d ass vs ==>
    (!(i:num) (x:CL_Expr).
       oEL i ass = SOME x ==>
       (?(v:CL_Term_Term). oEL i vs = SOME v /\ CL_Verify_denote acval env phi d x = SOME v))
Proof
  ntac 4 gen_tac >> Induct_on `ass`
  >- simp [oEL_def]
  >> rpt gen_tac >> simp [Once CL_Verify_DenoteSpine_cases] >>
  rpt strip_tac >> Cases_on `i` >> gvs [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.instSeqAV_app  Model_IndPointKit.lean:61 *)
Theorem CL_Model_instSeqAV_app:
  !(ass:CL_Term_Term list) (t:num) (f:CL_Term_Term) (a:CL_Term_Term).
    CL_Term_Term_instSeq ass t (CL_Term_Term_app f a) =
      CL_Term_Term_app (CL_Term_Term_instSeq ass t f) (CL_Term_Term_instSeq ass t a)
Proof
  Induct_on `ass` >> simp [CL_Term_Term_instSeq_def, CL_Term_Term_inst_app]
QED

(* Lean: ConLeche.Model.instSeqAV_mkAppN  Model_IndPointKit.lean:73 *)
Theorem CL_Model_instSeqAV_mkAppN:
  !(ass:CL_Term_Term list) (t:num) (f:CL_Term_Term) (args:CL_Term_Term list).
    CL_Term_Term_instSeq ass t (CL_Term_Term_mkAppN f args) =
      CL_Term_Term_mkAppN (CL_Term_Term_instSeq ass t f)
        (MAP (\(x:CL_Term_Term). CL_Term_Term_instSeq ass t x) args)
Proof
  rpt gen_tac >> qid_spec_tac `f` >> qid_spec_tac `args` >>
  Induct >> simp [CL_Term_Term_mkAppN_def, CL_Model_instSeqAV_app]
QED

(* Lean: ConLeche.Term.Term.mkAppN_inj  Model_IndPointKit.lean:87 *)
Theorem CL_Term_Term_mkAppN_inj:
  !(ass:CL_Term_Term list) (bs:CL_Term_Term list) (f:CL_Term_Term) (g:CL_Term_Term).
    CL_Term_Term_mkAppN f ass = CL_Term_Term_mkAppN g bs ==> LENGTH ass = LENGTH bs ==> f = g /\ ass = bs
Proof
  Induct_on `ass` >> Cases_on `bs` >>
  simp [CL_Term_Term_mkAppN_def] >> rpt strip_tac >>
  res_tac >> fs []
QED

Theorem piTeleAV_inst_exists[local]:
  !k TT Gamma R.
    CL_Model_PiTeleAV k TT Gamma R ==>
    !v j. ?Gamma'.
      CL_Model_PiTeleAV k (CL_Term_Term_inst TT v j) Gamma'
        (CL_Term_Term_inst R v (j + k))
Proof
  ho_match_mp_tac CL_Model_PiTeleAV_ind >> rpt conj_tac >> rpt strip_tac
  >- (qexists_tac `[]` >> simp [CL_Model_PiTeleAV_nil])
  >> simp [CL_Term_Term_inst_pi] >>
  first_x_assum (qspecl_then [`v`, `j + 1`] strip_assume_tac) >>
  `j + 1 + k = j + (k + 1)` by decide_tac >>
  metis_tac [CL_Model_PiTeleAV_cons]
QED

(* Lean: ConLeche.Model.teleFitPA_rest_eq  Model_IndPointKit.lean:110 *)
Theorem CL_Model_teleFitPA_rest_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
       CL_Model_PiTeleAV k TT Gamma R ==>
       (!(ws:CL_Term_Term list) (rho:num -> 'V) (rest:CL_Term_Term).
          LENGTH ws = k ==> CL_Model_TeleFitPA L rho TT ws rest ==> rest = CL_Term_Term_instSeq ws (k - 1) R))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `k`
  >- simp [Once CL_Model_PiTeleAV_cases, LENGTH_NIL,
           Once CL_Model_TeleFitPA_cases, CL_Term_Term_instSeq_def]
  >> rpt gen_tac >>
  simp [Once CL_Model_PiTeleAV_cases, GSYM ADD1] >> strip_tac >>
  Cases_on `ws` >> simp [] >> rpt strip_tac >>
  qpat_x_assum `CL_Model_TeleFitPA _ _ _ _ _` mp_tac >>
  simp [Once CL_Model_TeleFitPA_cases, CL_Term_Term_instSeq_def] >> strip_tac >>
  drule_then (qspecl_then [`h`,`0`] mp_tac) piTeleAV_inst_exists >>
  simp [] >> strip_tac >> metis_tac []
QED
