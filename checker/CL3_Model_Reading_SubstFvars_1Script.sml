Theory CL3_Model_Reading_SubstFvars_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Verify_Denote CLT_Verify_Denote_VClosed CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Denote_VClosed_1 CL_Verify_Denote_Shift_2
  CL_Verify_Denote_Inst_1 CLT_Kernel_CoreDefs CL_Kernel_ExprOps_1 CLT_Term_Subst CLT_Kernel_Level
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift CL_Model_Env_EnvModel_1 CLT_Verify_Level
  CL_Verify_Shift_1 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.substTau  Model_Reading_SubstFvars.lean:38 *)
Definition CL_Model_substTau_def:
  (CL_Model_substTau : num -> num -> (num -> CL_Term_Term) -> num -> CL_Term_Term) (b:num) (D:num)
    (x:num -> CL_Term_Term)
    (j:num) =
    if j < b then x (b - 1 - j) else CL_Term_Term_bvar (j - b + D)
End

Theorem substFvars_open_body[local]:
  (!i. i < b ==> CL_Expr_looseBVarsBounded 0 (s i)) ==>
  CL_Expr_instantiate1 (CL_Expr_substFvars b D s body)
    (CL_Expr_fvar (D + t) (CL_Expr_substFvars b D s ty)) 0 =
  CL_Expr_substFvars b D s
    (CL_Expr_instantiate1 body (CL_Expr_fvar (b + t) ty) 0)
Proof
  strip_tac >>
  qspecl_then [‘b’, ‘D’, ‘s’] mp_tac CL_Expr_substFvars_instantiate1 >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspecl_then [‘CL_Expr_fvar (b + t) ty’, ‘body’, ‘0’]
    (fn th => REWRITE_TAC [th])) >>
  simp [CL_Expr_substFvars_def, ADD_COMM]
QED

Theorem substFvars_closed_term[local]:
  CL_Term_Term_Closed v ==> CL_Term_Term_substAV tau v t = v
Proof
  rw [CL_Term_Term_Closed_def] >> irule CL_Term_Term_substAV_eq_self >>
  irule CL_Term_Term_bvarsBelow_mono >> qexists_tac ‘0’ >> simp []
QED

Theorem substFvars_lit_depth[local]:
  CL_Verify_denote m env phi d (CL_Expr_lit l) =
  CL_Verify_denote m env phi 0 (CL_Expr_lit l)
Proof
  Cases_on ‘l’ >> simp [CL_Verify_denote_def]
QED

local
  val unfold_read = simp [CL_Expr_substFvars_def, CL_Verify_denote_def]
  fun use_IH ee tt =
    qpat_assum ‘!ee. CL_Expr_sizeB ee < CL_Expr_sizeB _ ==> _’
      (fn ih =>
        let val sth = Q.SPEC ee ih in
          SUBGOAL_THEN (lhand (concl sth))
            (fn h => mp_tac (Q.SPEC tt (MP sth h)))
          >- (simp [CL_Expr_sizeB_def, CLT_sizeB_instantiate1] >>
              POP_ASSUM_LIST (K ALL_TAC) >> intLib.ARITH_TAC)
        end) >>
    impl_tac >- (asm_rewrite_tac [ADD_ASSOC] >>
      TRY (irule CL_Expr_fvarsBelow_instantiate1 >> first_assum ACCEPT_TAC)) >>
    strip_tac
  val open_body =
    use_IH ‘CL_Expr_instantiate1 body (CL_Expr_fvar (b + t) ty) 0’ ‘t + 1’ >>
    qpat_x_assum ‘CL_Verify_denote _ _ _ (D + (t + 1)) _ = _’
      (assume_tac o REWRITE_RULE [ADD_ASSOC]) >>
    qpat_assum ‘!i. i < b ==> CL_Expr_looseBVarsBounded 0 (s i)’
      (fn hs =>
        let val th = Q.INST [‘b’ |-> ‘b’, ‘D’ |-> ‘D’, ‘t’ |-> ‘t’,
                            ‘s’ |-> ‘s’, ‘body’ |-> ‘body’, ‘ty’ |-> ‘ty’]
                       substFvars_open_body
        in REWRITE_TAC [MP th hs] end) >>
    asm_simp_tac bool_ss []
  fun split_options readings =
    MAP_EVERY (fn q => Cases_on q >> fs []) readings >>
    BasicProvers.EVERY_CASE_TAC >>
    fs [CL_Term_Term_substAV_def, CL_Term_Term_substAV_projNV]
  val ty_reading = ‘CL_Verify_denote m env phi (b + t) ty’
  val body_reading = ‘CL_Verify_denote m env phi (b + t + 1)
      (CL_Expr_instantiate1 body (CL_Expr_fvar (b + t) ty) 0)’
in

(* Lean: ConLeche.Model.denote_substFvars  Model_Reading_SubstFvars.lean:44 *)
Theorem CL_Model_denote_substFvars:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(b:num) (D:num) (s:num -> CL_Expr) (x:num -> CL_Term_Term).
          (!(i:num).
             i < b ==>
             CL_Expr_WScoped D (s i) /\
             CL_Expr_looseBVarsBounded 0 (s i) /\
             CL_Verify_denote m env phi D (s i) = SOME (x i)) ==>
          (!(e:CL_Expr) (t:num).
             CL_Expr_fvarsBelow (b + t) e ==>
             CL_Verify_denote m env phi (D + t) (CL_Expr_substFvars b D s e) =
               OPTION_MAP (\(x1:CL_Term_Term). CL_Term_Term_substAV (CL_Model_substTau b D x) x1 t)
                 (CL_Verify_denote m env phi (b + t) e))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> strip_tac >>
  ‘!n psi. CL_Term_Term_Closed (m n psi)’ by
    fs [CL_Model_EnvModel_def] >>
  ‘!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi’ by
    (rpt gen_tac >>
     qspecl_then [‘L’, ‘env’, ‘m’, ‘n’, ‘psi’, ‘k’] mp_tac
       CL_Model_EnvModel_acval_closed >> simp []) >>
  ‘!i. i < b ==> CL_Expr_looseBVarsBounded 0 (s i)’ by metis_tac [] >>
  numLib.measureInduct_on ‘CL_Expr_sizeB e’ >>
  Cases_on ‘e’ >> simp [CL_Expr_fvarsBelow_def] >> rpt strip_tac
  >~ [‘CL_Expr_substFvars b D s (CL_Expr_fvar i ty)’] >-
    (rename1 ‘CL_Expr_substFvars b D s (CL_Expr_fvar i ty)’ >>
     Cases_on ‘i < b’
     >- (sg ‘CL_Verify_denote m env phi (D + t) (s i) =
          SOME (CL_Term_Term_liftN t (x i) 0)’
         >- (qpat_assum ‘!j. j < b ==> CL_Expr_WScoped D (s j) /\ _’
               (fn hs => qpat_assum ‘i < b’
                 (strip_assume_tac o MP (Q.SPEC ‘i’ hs))) >>
             qspecl_then [‘env’, ‘phi’, ‘m’] mp_tac CL_Verify_denote_lift >>
             impl_tac >- first_assum ACCEPT_TAC >>
             disch_then (qspecl_then [‘D’, ‘s i’] mp_tac) >>
             impl_tac >- first_assum ACCEPT_TAC >>
             disch_then (qspec_then ‘D + t’ mp_tac) >> simp []) >>
         ‘~(b + t - 1 - i < t) /\ b + t - 1 - i - t < b /\
          b - 1 - (b + t - 1 - i - t) = i’ by intLib.ARITH_TAC >>
         simp [CL_Expr_substFvars_def, CL_Verify_denote_def,
               CL_Term_Term_substAV_def, CL_Model_substTau_def]) >>
     ‘b + t - 1 - i < t /\ D + t - 1 - (i - b + D) = b + t - 1 - i’ by
       intLib.ARITH_TAC >>
     simp [CL_Expr_substFvars_def, CL_Verify_denote_def, CL_Term_Term_substAV_def])
  >~ [‘CL_Expr_substFvars b D s (CL_Expr_app f a)’] >-
    (rename1 ‘CL_Expr_app f a’ >> use_IH ‘f’ ‘t’ >> use_IH ‘a’ ‘t’ >>
     unfold_read >> split_options [‘CL_Verify_denote m env phi (b + t) f’,
                                  ‘CL_Verify_denote m env phi (b + t) a’])
  >~ [‘CL_Expr_substFvars b D s (CL_Expr_lam ty body)’] >-
    (rename1 ‘CL_Expr_lam ty body’ >> use_IH ‘ty’ ‘t’ >>
     unfold_read >> open_body >> split_options [ty_reading, body_reading])
  >~ [‘CL_Expr_substFvars b D s (CL_Expr_forallE ty body)’] >-
    (rename1 ‘CL_Expr_forallE ty body’ >> use_IH ‘ty’ ‘t’ >>
     unfold_read >> open_body >> split_options [ty_reading, body_reading])
  >~ [‘CL_Expr_substFvars b D s (CL_Expr_letE ty vall body)’] >-
    (rename1 ‘CL_Expr_letE ty vall body’ >> use_IH ‘ty’ ‘t’ >> use_IH ‘vall’ ‘t’ >>
     unfold_read >> open_body >>
     split_options [ty_reading, ‘CL_Verify_denote m env phi (b + t) vall’, body_reading])
  >~ [‘CL_Expr_substFvars b D s (CL_Expr_proj sn i a)’] >-
    (rename1 ‘CL_Expr_proj sn i a’ >> use_IH ‘a’ ‘t’ >>
     unfold_read >> split_options [‘CL_Verify_denote m env phi (b + t) a’])
  >~ [‘CL_Expr_substFvars b D s (CL_Expr_lit l)’] >-
    (rename1 ‘CL_Expr_lit l’ >>
     simp [CL_Expr_substFvars_def, Once substFvars_lit_depth] >>
     simp [Once substFvars_lit_depth] >>
     Cases_on ‘CL_Verify_denote m env phi 0 (CL_Expr_lit l)’ >> simp [] >>
     irule (GSYM substFvars_closed_term) >> simp [CL_Term_Term_Closed_def] >>
     qspecl_then [‘m’, ‘env’, ‘phi’] mp_tac CL_Verify_denote_bvarsBelow >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [‘0’, ‘CL_Expr_lit l’] mp_tac) >>
     simp [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def])
  >> unfold_read >> BasicProvers.EVERY_CASE_TAC >>
     fs [CL_Term_Term_substAV_def, substFvars_closed_term]
QED

end
