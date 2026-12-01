Theory CL3_Model_Inductives_StructEntryKit_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CL_Verify_Denote_VClosed_1
  CLT_Verify_Denote CL_Verify_Denote_Lemmas_1 CL_Verify_Leaves_1 CLT_Verify_Denote_VClosed CLT_Kernel_Expr
  CLT_Kernel_Name CL_Term_Subst_1 CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Term_Subst CLT_Kernel_Level
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Verify_Denote_Depth_1 CL_Model_Env_EnvModel_1 CLT_Verify_Level
  CLT_Verify_Shift CL_Verify_Denote_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4 CL3_Model_Inductives_StructEntryKit_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem leaf_free_open_body[local]:
  q < d /\
  (!l. MEM l (CL_Expr_fvarLeaves ty) ==> FST l <> q) /\
  (!l. MEM l (CL_Expr_fvarLeaves b) ==> FST l <> q) ==>
  !l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)) ==>
      FST l <> q
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  `d <> q` by intLib.ARITH_TAC >>
  drule CL_Expr_fvarLeaves_instantiate1 >>
  simp [CL_Expr_fvarLeaves_def] >>
  strip_tac >> gvs [] >> metis_tac []
QED

val sizeB_ind =
  relationTheory.WF_INDUCTION_THM
  |> Q.ISPEC `measure CL_Expr_sizeB`
  |> SIMP_RULE (srw_ss()) [prim_recTheory.WF_measure, prim_recTheory.measure_thm];

(* Specialize the size induction hypothesis to a successful child reading. *)
fun read_child e d a x =
  qpat_assum `!u. CL_Expr_sizeB u < _ ==> _`
    (qspec_then e (fn th =>
      mp_tac (DISCH (lhand (concl th)) (Q.SPECL [d,`q`,a] (UNDISCH th))))) >>
  impl_tac >- (simp [CLT_sizeB_instantiate1, CL_Expr_sizeB_def] >> intLib.ARITH_TAC) >>
  disch_then mp_tac >> impl_tac >-
    (rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC, intLib.ARITH_TAC,
            (irule CL_Expr_WScoped_instantiate1 >> fs [] >> NO_TAC),
            (match_mp_tac leaf_free_open_body >> fs [] >> NO_TAC)]) >>
  disch_then (qx_choose_then x assume_tac);

val leaf_split = fs [CL_Expr_WScoped_def, CL_Expr_fvarLeaves_def,
                     MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM];

Theorem leaf_free_reading_by_size[local]:
  !L env m phi. CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
  !e d q ea. CL_Expr_WScoped d e /\ q < d /\
    (!l. MEM l (CL_Expr_fvarLeaves e) ==> FST l <> q) /\
    CL_Verify_denote m env phi d e = SOME ea ==>
    ?X. ea = CL_Term_Term_liftN 1 X (d - 1 - q)
Proof
  rpt gen_tac >> strip_tac >> ho_match_mp_tac sizeB_ind >>
  rpt strip_tac >> Cases_on `e`  >|
  [fs [CL_Verify_denote_def],
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_fvar n ty) = SOME ea` >>
   fs [CL_Verify_denote_def, CL_Expr_WScoped_def] >>
   `n <> q` by (first_x_assum (qspec_then `(n,ty)` mp_tac) >>
                simp [CL_Expr_fvarLeaves_def]) >>
   gvs [] >> Cases_on `n < q` >-
     (qexists_tac `CL_Term_Term_bvar (d - 2 - n)` >>
      simp [CL_Term_Term_liftN_def] >> IF_CASES_TAC >> gvs [] >> intLib.ARITH_TAC) >>
   qexists_tac `CL_Term_Term_bvar (d - 1 - n)` >>
   simp [CL_Term_Term_liftN_def] >> IF_CASES_TAC >> gvs [] >> intLib.ARITH_TAC,
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_sort lev) = SOME ea` >>
   gvs [CL_Verify_denote_def] >> qexists_tac `CL_Term_Term_sort (CL_Level_eval phi lev)` >> simp [CL_Term_Term_liftN_def],
   fs [CL_Verify_denote_def, AllCaseEqs()] >>
   qexists_tac `ea` >> metis_tac [CL_Model_EnvModel_acval_closed],
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_app f a) = SOME ea` >>
   drule CL_Verify_denote_app_inv >>
   disch_then (qx_choosel_then [`fa`,`aa`] strip_assume_tac) >> leaf_split >>
   read_child `f` `d` `fa` `Xf` >> read_child `a` `d` `aa` `Xa` >>
   qexists_tac `CL_Term_Term_app Xf Xa` >> gvs [CL_Term_Term_liftN_def],
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_lam ty bd) = SOME ea` >>
   drule CL_Verify_denote_lam_inv >>
   disch_then (qx_choosel_then [`ta`,`ba`] strip_assume_tac) >> leaf_split >>
   read_child `ty` `d` `ta` `Xt` >>
   read_child `CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0` `d+1` `ba` `Xb` >>
   qexists_tac `CL_Term_Term_lam Xt Xb` >>
   gvs [CL_Term_Term_liftN_def] >> AP_TERM_TAC >> intLib.ARITH_TAC,
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_forallE ty bd) = SOME ea` >>
   drule CL_Verify_denote_forallE_inv >>
   disch_then (qx_choosel_then [`ta`,`ba`] strip_assume_tac) >> leaf_split >>
   read_child `ty` `d` `ta` `Xt` >>
   read_child `CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0` `d+1` `ba` `Xb` >>
   qexists_tac `CL_Term_Term_pi Xt Xb` >>
   gvs [CL_Term_Term_liftN_def] >> AP_TERM_TAC >> intLib.ARITH_TAC,
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_letE ty arg bd) = SOME ea` >>
   drule CL_Verify_denote_letE_inv >>
   disch_then (qx_choosel_then [`ta`,`va`,`ba`] strip_assume_tac) >> leaf_split >>
   read_child `arg` `d` `va` `Xv` >>
   read_child `CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0` `d+1` `ba` `Xb` >>
   qexists_tac `CL_Term_Term_letE Xv Xb` >>
   gvs [CL_Term_Term_liftN_def] >> AP_TERM_TAC >> intLib.ARITH_TAC,
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_lit lit) = SOME ea` >>
   Cases_on `lit` >-
     (fs [CL_Verify_denote_def, AllCaseEqs()] >> qexists_tac `ea` >>
      metis_tac [CL_Model_EnvModel_acval_closed, CL_Verify_natLitT_liftN]) >>
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_lit (CL_Literal_strVal str)) = SOME ea` >>
   `CL_Verify_denote m env phi 0 (CL_Expr_lit (CL_Literal_strVal str)) = SOME ea` by
     fs [CL_Verify_denote_def] >>
   `CL_Term_Term_bvarsBelow 0 ea` by
     (drule_then (qspecl_then [`env`,`phi`,`m`] mp_tac)
        CL_Model_bvarsBelow_of_reading >>
      disch_then (qspecl_then [`0`,`CL_Expr_lit (CL_Literal_strVal str)`,`ea`] mp_tac) >>
      fs [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]) >>
   qexists_tac `ea` >> CONV_TAC SYM_CONV >> irule CL_Term_Term_liftN_eq_self >>
   irule CL_Term_Term_bvarsBelow_mono >> qexists_tac `0` >> simp [],
   rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_proj sn n arg) = SOME ea` >>
   drule CL_Verify_denote_proj_inv >>
   disch_then (qx_choosel_then [`ia`,`entry`] strip_assume_tac) >> leaf_split >>
   read_child `arg` `d` `ia` `Xe` >>
   qexists_tac `CL_Verify_projNV (n+1) Xe` >> gvs [CL_Verify_projNV_liftN]]
QED

(* Lean: ConLeche.Model.denote_liftN_of_leaf_free  Model_Inductives_StructEntryKit.lean:648 *)
Theorem CL_Model_denote_liftN_of_leaf_free:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (e:CL_Expr).
          CL_Expr_WScoped d e ==>
          (!(q:num).
             q < d ==>
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> FST l <> q) ==>
             (!(ea:CL_Term_Term).
                CL_Verify_denote m env phi d e = SOME ea ==>
                (?(X:CL_Term_Term). ea = CL_Term_Term_liftN 1 X (d - 1 - q))))))
Proof
  rpt strip_tac >>
  qspecl_then [`L`,`env`,`m`,`phi`] mp_tac leaf_free_reading_by_size >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`e`,`d`,`q`,`ea`] mp_tac) >> simp []
QED
