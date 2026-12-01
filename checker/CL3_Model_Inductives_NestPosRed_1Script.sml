Theory CL3_Model_Inductives_NestPosRed_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Rules_Motive CLT_Kernel_Env
  CLT_Verify_Denote CL_Verify_Denote_Lemmas_1 CL_Verify_Leaves_1 CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Verify_Level CLT3_Kernel_Inductives_Positivity
  CLT_Semantics_Tower_TowerKit CLT_Model_Env_EnvModel CLT3_Kernel_Error CLT_Model_Rules_Inputs CLT3_Kernel_Env
  CL_Model_Rules_Sound_2 CLT3_Kernel_CheckerBase CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_TargetIhSlot_1
  CL3_Model_CtxOkP_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_TypeChecker_1
  CL3_Kernel_CheckerBase_1 CL3_Verify_Rules_Bridge_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.gradedTy_cons_congr  Model_Inductives_NestPosRed.lean:65 *)
Theorem CL_Model_gradedTy_cons_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta:CL_Term_Term list) (A:CL_Term_Term) (B:CL_Term_Term) (e:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Delta rho ==> CL_Semantics_interp L rho A = CL_Semantics_interp L rho B) ==>
       CL_Model_Rules_GradedTy L (A :: Delta) e ==>
       CL_Model_Rules_GradedTy L (B :: Delta) e)
Proof
  rw [CL_Model_Rules_GradedTy_def] >>
  metis_tac [CL_Semantics_sat_cons_congr]
QED

Theorem nestPosRed_opened_leaves:
  !env d ty b.
    CL_Verify_ConstsBound env ty /\
    (!l. MEM l (CL_Expr_fvarLeaves ty) \/ MEM l (CL_Expr_fvarLeaves b) ==>
         CL_Verify_ConstsBound env (SND l)) ==>
    !l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)) ==>
        CL_Verify_ConstsBound env (SND l)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Expr_fvarLeaves_def] o
    MATCH_MP CL_Expr_fvarLeaves_instantiate1) >>
  gvs [] >> res_tac
QED

(* Lean: ConLeche.Model.constsBound_of_read  Model_Inductives_NestPosRed.lean:74 *)
Theorem CL_Model_constsBound_of_read:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (e:CL_Expr) (ea:CL_Term_Term).
    CL_Verify_denote acval env phi d e = SOME ea ==>
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> CL_Verify_ConstsBound env (SND l)) ==>
    CL_Verify_ConstsBound env e
Proof
  let
    val leaves = [CL_Expr_fvarLeaves_def, MEM_APPEND];
    fun invert th = drule_then strip_assume_tac th;
    val binder =
      rename1 `CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0` >>
      fs leaves >>
      `CL_Verify_ConstsBound env ty` by metis_tac [] >>
      `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)) ==>
           CL_Verify_ConstsBound env (SND l)` by
        (mp_tac (Q.SPECL [`env`, `d`, `ty`, `b`] nestPosRed_opened_leaves) >>
         impl_tac >- metis_tac [] >> disch_then ACCEPT_TAC) >>
      `CL_Verify_ConstsBound env (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)`
        by metis_tac [] >>
      simp [CL_Verify_ConstsBound_def] >>
      metis_tac [CL_Model_constsBound_of_instantiate1];
  in
    ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >>
    simp [CL_Verify_ConstsBound_def, CL_Expr_fvarLeaves_def] >>
    rpt (gen_tac ORELSE (DISCH_THEN strip_assume_tac))
    >~ [`CL_Expr_const n us`] >-
      (Cases_on `CL_Env_findQ env n` >> fs [CL_Verify_denote_def])
    >~ [`CL_Expr_forallE _ _`] >- (invert CL_Verify_denote_forallE_inv >> binder)
    >~ [`CL_Expr_lam _ _`] >- (invert CL_Verify_denote_lam_inv >> binder)
    >~ [`CL_Expr_letE _ _ _`] >- (invert CL_Verify_denote_letE_inv >> binder)
    >~ [`CL_Expr_app _ _`] >- (invert CL_Verify_denote_app_inv >> fs leaves >> metis_tac [])
    >~ [`CL_Expr_proj _ _ _`] >- (invert CL_Verify_denote_proj_inv >> fs leaves >> metis_tac [])
    >~ [`CL_Expr_fvar idx ty`] >-
      (qpat_x_assum `!l. _` (qspec_then `(idx,ty)` mp_tac) >> simp [])
  end
QED

(* Lean: ConLeche.Model.RedJ  Model_Inductives_NestPosRed.lean:158 *)
Definition CL_Model_RedJ_def:
  ((CL_Model_RedJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
     (phi:CL_Name -> num)
     (CL_PosJ_field _ dep _ e _ nd) <=>
     CL_Model_Rules_Frame dep e ==>
     (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term).
        CL_Model_CtxOkP L env m phi dep Deltaa e ==>
        CL_Verify_denote m env phi dep e = SOME ea ==>
        CL_Model_Rules_GradedTy L Deltaa ea ==>
        CL_Model_Rules_Frame dep nd /\
        CL_Model_Rules_LeavesSub nd e /\
        (?(nda:CL_Term_Term).
           CL_Verify_denote m env phi dep nd = SOME nda /\
           CL_Model_Rules_GradedTy L Deltaa nda /\
           (!(rho:num -> 'V).
              CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_interp L rho ea = CL_Semantics_interp L rho nda)))) /\
  ((CL_Model_RedJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
     (phi:CL_Name -> num)
     (CL_PosJ_tele _ base n j cur _ nds res) <=>
     CL_Model_Rules_Frame (base + j) cur ==>
     (!(Deltaa:CL_Term_Term list) (ca:CL_Term_Term).
        CL_Model_CtxOkP L env m phi (base + j) Deltaa cur ==>
        CL_Verify_denote m env phi (base + j) cur = SOME ca ==>
        CL_Model_Rules_GradedTy L Deltaa ca ==>
        (?(abD:CL_Term_Term list) (abN:CL_Term_Term list) (B:CL_Term_Term).
           ca = CL_Semantics_mkPisAV abD B /\
           CL_Verify_denote m env phi (base + j) (CL_closeTelescope nds (base + j) res) =
             SOME (CL_Semantics_mkPisAV abN B) /\
           LENGTH abD = n /\
           LENGTH abN = n /\
           CL_Semantics_FieldsEqOn L Deltaa abD abN /\
           CL_Model_Rules_GradedTy L Deltaa (CL_Semantics_mkPisAV abN B) /\
           CL_Model_Rules_Frame (base + j) (CL_closeTelescope nds (base + j) res) /\
           CL_Model_Rules_LeavesSub (CL_closeTelescope nds (base + j) res) cur))) /\
  ((CL_Model_RedJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
     (phi:CL_Name -> num)
     _ <=>
     T)
End

(* Lean: ConLeche.Model.red_whnf  Model_Inductives_NestPosRed.lean:187 *)
Theorem CL_Model_red_whnf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num).
          CL_Model_Rules_RulesInputs L env m phi ==>
          (!(FF:num) (dep:num) (e:CL_Expr) (w:CL_Expr).
             (CL_fueledOps CL_CheckMode_verified FF).whnf env dep e = CL_Except_ok w ==>
             CL_Model_Rules_Frame dep e ==>
             (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term).
                CL_Model_CtxOkP L env m phi dep Deltaa e ==>
                CL_Verify_denote m env phi dep e = SOME ea ==>
                CL_Model_Rules_GradedTy L Deltaa ea ==>
                CL_Model_Rules_Frame dep w /\
                CL_Model_Rules_LeavesSub w e /\
                (?(nda:CL_Term_Term).
                   CL_Verify_denote m env phi dep w = SOME nda /\
                   CL_Model_Rules_GradedTy L Deltaa nda /\
                   (!(rho:num -> 'V).
                      CL_Semantics_Sat L Deltaa rho ==>
                      CL_Semantics_interp L rho ea = CL_Semantics_interp L rho nda))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gen_tac >> strip_tac >> rpt gen_tac >>
  PURE_REWRITE_TAC [CL_fueledOps_def] >> simp [] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Rules_Red env dep e w` by metis_tac [CL_Rules_whnf_bridge] >>
  `CL_Model_CtxOk L env m phi dep Deltaa e` by metis_tac [CL_Model_CtxOkP_toCtxOk] >>
  let
    fun specialize args th =
      qspecl_then args mp_tac th >> impl_tac >- first_assum ACCEPT_TAC
  in
    specialize [`L`] CL_Model_Rules_red_sound_ty >>
    disch_then (specialize [`env`, `m`]) >>
    disch_then (specialize [`phi`]) >>
    disch_then (specialize [`dep`, `e`, `w`]) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (specialize [`Deltaa`, `ea`]) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then ACCEPT_TAC
  end
QED
