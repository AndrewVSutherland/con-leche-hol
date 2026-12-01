Theory CL3_Model_NatEqs_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_EvalLemmas CLT_Kernel_CoreDefs CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CL_Verify_EnvGuards_1 CLT_Kernel_ExprOps CLT_Term_Subst CLT_Semantics_Sat CLT3_Kernel_CoreDefs
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Model_Env_EnvModel_1 CL_Kernel_Name_1 CLT_Verify_Level
  CLT_Verify_Shift CLT_SetModel_Ops CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Verify_EnvGuards_1 CL3_Verify_NatOpFrag_1 CL3_Verify_NatOpFrag_2 CL3_Verify_NatOpFrag_3
  CL3_Kernel_CoreDefs_1 CL3_Semantics_Decl_1 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Denote_SubstConst_1 CL3_Model_Env_Laws_1 CL3_Semantics_NatFrag_1
  CL3_Model_Claims_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

local
  val ds = [CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
            CL_natPredName_def, CL_natAddName_def, CL_natSubName_def,
            CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def,
            CL_natBleName_def, CL_boolName_def, CL_boolTrueName_def,
            CL_boolFalseName_def];
  val ns = map (lhs o concl) ds;
  val pairs = List.concat (map (fn a =>
    List.mapPartial (fn b => if aconv a b then NONE else
      SOME (prove (mk_neg (mk_eq (a,b)), simp (CL_Str_11::ds)))) ns) ns);
in
  val nat_names_simps = pairs;
end;

val nam = ``CL_ConstantInfo_defnInfo
    (<|name := c; levelParams := ([]:CL_Name list); type := type'|> : CL_ConstantVal)
    value' hint``;
val install_env = ` <| consts := ^nam :: env.consts; tables := env.tables |> `;
val install_ci = ` ^nam `;

val env2 = ``<| consts := ^nam :: env.consts; tables := env.tables |>``;

fun inst th args = let
  fun loop [] t = t
    | loop (xs as x::rest) t =
        if is_imp (concl t) then loop xs (UNDISCH t)
        else loop rest (Q.SPEC x t)
  in DISCH_ALL (loop args th) end;

val find_install_ne = prove (
  ``!env c type' value' hint n. n <> c ==>
       CL_Env_findQ ^env2 n = CL_Env_findQ env n``,
  rw [CL_Env_findQ_def, FIND_thm, CL_ConstantInfo_name_def,
      CL_ConstantInfo_toConstantVal_def] >> metis_tac []);

val nat_eq_simps = CL_Expr_substConst0_def :: CL_natOpDeps_def :: nat_names_simps;
fun complete tac g =
  let val res as (gs,_) = tac g in if null gs then res else NO_TAC g end;
fun nat_arg_tac g =
  FIRST (map (fn th => complete (irule th >> simp nat_eq_simps >>
    rpt conj_tac >> (complete (simp nat_eq_simps) ORELSE nat_arg_tac)))
    [CL_Model_natArg_var0, CL_Model_natArg_var1, CL_Model_natArg_zero,
     CL_Model_natArg_succ, CL_Model_natArg_of_bin, CL_Model_natArg_of_un]) g;

fun use_close cod = first_assum (fn th =>
  let val t = concl th in
    if is_forall t andalso fst (dest_var (fst (dest_forall t))) = "cod"
    then mp_tac (SPEC cod th) else NO_TAC
  end);

val bool_app = BETA_RULE (inst CL_Model_natBinHead_app
  [`L`,`env`,`m`,`psi`,`f`,`x`,`y`,
   `\(rho:num -> 'V). CL_Semantics_interp (L:'V CL_SetTheory_ops) rho
       (m CL_boolName (psi:CL_Name -> num))`]);

(* Lean: ConLeche.Model.natOps_install  Model_NatEqs.lean:1040 *)
Theorem CL_Model_natOps_install:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num) (FF:num).
          CL_Model_DefEqClaim L env (FST mp) phi FF ==>
          CL_Model_NatOps L env (FST mp) phi ==>
          (!(c:CL_Name) (lps:CL_Name list) (type':CL_Expr) (value':CL_Expr) (hint:CL_ReducibilityHint).
             MEM c CL_natOpNames ==>
             CL_Env_findQ env c = NONE ==>
             lps = [] ==>
             CL_natLitSupported env ==>
             CL_natOpGuard
               <| consts := (CL_ConstantInfo_defnInfo
                             (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                             value'
                             hint ::
                             env.consts) ;
                  tables := env.tables |>
               c ==>
             CL_natOpStoredOk
               <| consts := (CL_ConstantInfo_defnInfo
                             (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                             value'
                             hint ::
                             env.consts) ;
                  tables := env.tables |>
               c ==>
             CL_Semantics_NatEqsRun FF env
               (MAP
                  (\(eq:CL_Expr # CL_Expr).
                     (CL_Expr_substConst0 c value' (FST eq), CL_Expr_substConst0 c value' (SND eq)))
                  (CL_natOpEquations 0 c)) ==>
             (!(A:(CL_Name -> num) -> CL_Term_Term).
                (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 0 value' = SOME (A psi)) ==>
                (!(psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (A psi) k = A psi) ==>
                ~CL_Expr_hasFvar value' ==>
                CL_Expr_looseBVarsBounded 0 value' ==>
                (c <> CL_natPredName ==>
                 CL_Model_NatBinHead L env (FST mp) phi value'
                   (\(rho:num -> 'V). CL_Semantics_interp L rho (FST mp (CL_Model_natOpCodN c) phi))) ==>
                (c = CL_natPredName ==>
                 CL_Model_NatUnHead L env (FST mp) phi value'
                   (\(rho:num -> 'V). CL_Semantics_interp L rho (FST mp CL_natName phi))) ==>
                (c = CL_natBeqName \/ c = CL_natBleName ==>
                 (?(ciB:CL_ConstantInfo).
                    CL_Env_findQ env CL_boolName = SOME ciB /\
                    (CL_ConstantInfo_toConstantVal ciB).levelParams = [])) ==>
                (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                   CL_Model_EnvModel L
                     <| consts := (CL_ConstantInfo_defnInfo
                                   (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                                   value'
                                   hint ::
                                   env.consts) ;
                        tables := env.tables |>
                     m2 ==>
                   m2 = CL_Verify_acvalWith (FST mp) c A ==>
                   CL_Model_NatOps L
                     <| consts := (CL_ConstantInfo_defnInfo
                                   (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                                   value'
                                   hint ::
                                   env.consts) ;
                        tables := env.tables |>
                     m2
                     phi)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac >>
  qpat_x_assum `lps = []` SUBST_ALL_TAC >>
  PURE_REWRITE_TAC [CL_Model_NatOps_def] >> rpt (gen_tac ORELSE disch_tac) >>
  rename1 `CL_natOpGuard _ cq /\ _` >>
  Cases_on `cq = c` >| [qpat_x_assum `cq = c` SUBST_ALL_TAC,
    mp_tac (inst CL_Model_natOps_entry_cons [`L`,`env`,`mp`,`phi`,install_ci,`A`,`m2`,`cq`,`ci`]) >>
    simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]] >>
  `EVERY (CL_natOpPinnedOk ^env2) (CL_natOpDeps c)` by
    (irule (inst CL_Model_natOpDepsOk_install [`L`,`env`,`mp`,install_ci,`c`]) >>
     simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def ] >> qexistsl_tac [`L`,`mp`] >> simp []) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_NatHeads L env (FST mp) phi` by
    fs [CL_Model_EnvModelM_def] >>
  mp_tac (Q.SPECL [install_env,`c`] CL_Verify_natOpGuard_stored) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> strip_tac >>
  `!n. n <> c ==> CL_Verify_storedNoLevels ^env2 n ==> CL_Verify_storedNoLevels env n` by
    (mp_tac (Q.SPECL [`env`,install_ci,`c`] CL_Verify_storedNoLevels_of_cons) >>
     simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
  `CL_natName <> c /\ CL_natZeroName <> c /\ CL_natSuccName <> c /\
   CL_boolTrueName <> c /\ CL_boolFalseName <> c` by
    (rpt conj_tac >> irule CL_Verify_ne_of_mem_natOpNames >>
     simp (CL_natOpNames_def::nat_names_simps)) >>
  `CL_Verify_storedNoLevels env CL_natName` by metis_tac [] >>
  mp_tac (Q.SPECL [`env`,`CL_natName`] CL_Verify_storedNoLevels_exists) >>
  impl_tac >- simp [] >> disch_then (qx_choose_then `ciN` strip_assume_tac) >>
  `CL_Verify_natFragOk env c (FST eq) /\ CL_Verify_natFragOk env c (SND eq)` by
    (irule CL_Verify_natOpEquations_frag >> simp [] >> metis_tac []) >>
  `CL_Expr_WScoped 2 (CL_Expr_substConst0 c value' (FST eq)) /\
   CL_Expr_looseBVarsBounded 0 (CL_Expr_substConst0 c value' (FST eq)) /\
   CL_Expr_LeavesBounded (CL_Expr_substConst0 c value' (FST eq)) /\
   (!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_substConst0 c value' (FST eq))) ==>
        FST l < 2 /\ SND l = CL_Expr_const CL_natName [])` by
     (irule CL_Verify_natFrag_subst_syntax >> simp [] >> metis_tac []) >>
  `CL_Expr_WScoped 2 (CL_Expr_substConst0 c value' (SND eq)) /\
   CL_Expr_looseBVarsBounded 0 (CL_Expr_substConst0 c value' (SND eq)) /\
   CL_Expr_LeavesBounded (CL_Expr_substConst0 c value' (SND eq)) /\
   (!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_substConst0 c value' (SND eq))) ==>
        FST l < 2 /\ SND l = CL_Expr_const CL_natName [])` by
     (irule CL_Verify_natFrag_subst_syntax >> simp [] >> metis_tac []) >>
  `CL_isDefEqCore CL_CheckMode_verified F env FF 2
    (CL_Expr_substConst0 c value' (FST eq)) (CL_Expr_substConst0 c value' (SND eq)) = CL_Except_ok T` by
    (qpat_x_assum `CL_Semantics_NatEqsRun _ _ _` mp_tac >>
     simp [CL_Semantics_NatEqsRun_def, MEM_MAP, FORALL_PROD] >> metis_tac []) >>
  `!e. CL_Verify_shallowE e ==>
    CL_Verify_denote m2 ^env2 phi 2 e =
    CL_Verify_denote (FST mp) env phi 2 (CL_Expr_substConst0 c value' e)` by
    (qpat_x_assum `m2 = _` SUBST_ALL_TAC >>
     `!n psi k. CL_Term_Term_liftN 1 (FST mp n psi) k = FST mp n psi` by
        metis_tac [CL_Model_EnvModel_acval_closed] >>
     mp_tac (inst CL_Model_denote_substConst0
       [`env`,`FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`,`phi`,install_ci,`c`,`value'`,`A`,`2`]) >>
     simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
  `m2 CL_natName = FST mp CL_natName` by
    simp [CL_Verify_acvalWith_ne] >>
  `!rho. CL_SetTheory_IsTy L (CL_Semantics_interp L rho (FST mp CL_natName phi))` by
    fs [CL_Model_NatHeads_def, CL_Model_substFn_nil] >>
  `!cod. (!rho. CL_SetTheory_IsTy L (CL_Semantics_interp L rho (FST mp cod phi))) ==>
     (?la. CL_Verify_denote (FST mp) env phi 2
             (CL_Expr_substConst0 c value' (FST eq)) = SOME la /\
           (!rho. CL_Semantics_Sat L (CL_Model_natCtx2 L env (FST mp) phi) rho ==>
             CL_Semantics_WellDenoted L rho la /\
             L.Mem (CL_Semantics_interp L rho la) (CL_Semantics_interp L rho (FST mp cod phi)))) ==>
     (?ra. CL_Verify_denote (FST mp) env phi 2
             (CL_Expr_substConst0 c value' (SND eq)) = SOME ra /\
           (!rho. CL_Semantics_Sat L (CL_Model_natCtx2 L env (FST mp) phi) rho ==>
             CL_Semantics_WellDenoted L rho ra /\
             L.Mem (CL_Semantics_interp L rho ra) (CL_Semantics_interp L rho (FST mp cod phi)))) ==>
     ?la ra. CL_Verify_denote m2 ^env2 phi 2 (FST eq) = SOME la /\
             CL_Verify_denote m2 ^env2 phi 2 (SND eq) = SOME ra /\
             (!rho x y. L.Mem x (CL_Semantics_interp L rho (m2 CL_natName phi)) ==>
                       L.Mem y (CL_Semantics_interp L rho (m2 CL_natName phi)) ==>
                 CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) la =
                 CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) ra)` by
    (rpt (gen_tac ORELSE strip_tac) >> qexistsl_tac [`la`,`ra`] >>
     `CL_Verify_shallowE (FST eq) /\ CL_Verify_shallowE (SND eq)` by
        metis_tac [CL_Verify_shallowE_of_natFragOk] >>
     simp [] >> rpt strip_tac >>
     mp_tac (inst CL_Model_natEqLaw_of_run
       [`L`,`env`,`mp`,`phi`,`FF`,`ciN`,
        `CL_Expr_substConst0 c value' (FST (eq:CL_Expr # CL_Expr))`,`CL_Expr_substConst0 c value' (SND (eq:CL_Expr # CL_Expr))`,
        `la`,`ra`,`\rho. CL_Semantics_interp L rho (FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list) cod phi)`,`rho`,`x`,`y`]) >>
     simp [CL_Model_natLeafAV_def, CL_Model_natLeafV_def] >> metis_tac []) >>
  `!oo. MEM oo (CL_natOpDeps c) ==> oo <> c ==>
      ~(oo = CL_natBeqName \/ oo = CL_natBleName) ==> oo <> CL_natPredName ==>
      CL_Model_NatBinHead L env (FST mp) phi (CL_Expr_const oo [])
        (\rho. CL_Semantics_interp L rho (FST mp CL_natName phi))` by
    (rpt strip_tac >>
     `CL_natOpPinnedOk ^env2 oo` by fs [EVERY_MEM] >>
     mp_tac (Q.SPECL [`env`,install_ci,`oo`] CL_Model_natOpPinnedOk_descend) >>
     simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >> strip_tac >>
     drule_all CL_Model_natOpTyPinned_shape_bin >> strip_tac >>
     `cod = CL_Expr_const CL_natName []` by fs [] >>
     mp_tac (inst CL_Model_natBinHead_of_stored
       [`L`,`env`,`mp`,`phi`,`oo`,`cin`,`CL_natName`,`ciN`,`ciN`]) >> simp []) >>
  `!oo. MEM oo (CL_natOpDeps c) ==> oo <> c ==> oo = CL_natPredName ==>
      CL_Model_NatUnHead L env (FST mp) phi (CL_Expr_const oo [])
        (\rho. CL_Semantics_interp L rho (FST mp CL_natName phi))` by
    (rpt (gen_tac ORELSE disch_tac) >>
     qpat_x_assum `oo = CL_natPredName` SUBST_ALL_TAC >>
     `CL_natOpPinnedOk ^env2 CL_natPredName` by fs [EVERY_MEM] >>
     mp_tac (Q.SPECL [`env`,install_ci,`CL_natPredName`] CL_Model_natOpPinnedOk_descend) >>
     simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >> strip_tac >>
     mp_tac (Q.SPECL [install_env,`CL_natPredName`,`(CL_ConstantInfo_toConstantVal cin).type`]
       CL_Model_natOpTyPinned_shape_un) >> simp [] >> strip_tac >>
     mp_tac (inst CL_Model_natUnHead_of_stored
       [`L`,`env`,`mp`,`phi`,`CL_natPredName`,`cin`,`ciN`]) >> simp []) >>
  `(c = CL_natBeqName \/ c = CL_natBleName) ==>
     (!rho. CL_SetTheory_IsTy L (CL_Semantics_interp L rho (FST mp CL_boolName phi))) /\
     (!n. n = CL_boolTrueName \/ n = CL_boolFalseName ==>
       ?ea. CL_Verify_denote (FST mp) env phi 2 (CL_Expr_const n []) = SOME ea /\
            (!rho. CL_Semantics_Sat L (CL_Model_natCtx2 L env (FST mp) phi) rho ==>
                    CL_Semantics_WellDenoted L rho ea /\
                    L.Mem (CL_Semantics_interp L rho ea)
                      (CL_Semantics_interp L rho (FST mp CL_boolName phi))))` by
    (disch_tac >>
     `CL_Verify_storedNoLevels env CL_boolTrueName /\ CL_Verify_storedNoLevels env CL_boolFalseName` by
       metis_tac [] >>
     `?ciB. CL_Env_findQ env CL_boolName = SOME ciB /\
            (CL_ConstantInfo_toConstantVal ciB).levelParams = []` by metis_tac [] >>
     mp_tac (Q.SPECL [install_env,`c`] CL_natOpGuard_boolTy) >>
     impl_tac >- simp [] >>
     impl_tac >- metis_tac [] >>
     simp [find_install_ne] >> strip_tac >>
     conj_tac >-
       (mp_tac (inst CL_Model_natBool_isTy
         [`L`,`env`,`mp`,`phi`,`CL_boolTrueName`,`ciT`,`ciB`]) >> simp []) >>
     gen_tac >> (disch_then (DISJ_CASES_THEN SUBST_ALL_TAC) >| [
       mp_tac (Q.SPECL [`env`,`CL_boolTrueName`] CL_Verify_storedNoLevels_exists) >>
       impl_tac >- simp [] >> strip_tac >>
       mp_tac (inst CL_Model_natBoolConst_package
         [`L`,`env`,`mp`,`phi`,`CL_boolTrueName`,`ciT`,`ciB`]) >> gvs [],
       mp_tac (Q.SPECL [`env`,`CL_boolFalseName`] CL_Verify_storedNoLevels_exists) >>
       impl_tac >- simp [] >> strip_tac >>
       mp_tac (inst CL_Model_natBoolConst_package
         [`L`,`env`,`mp`,`phi`,`CL_boolFalseName`,`ciF`,`ciB`]) >> gvs []])) >>
  qpat_x_assum `MEM c CL_natOpNames`
    ((REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) o
      SIMP_RULE (srw_ss()) [CL_natOpNames_def]) >>
  fs (CL_Model_natOpCodN_def::nat_names_simps) >>
  qpat_x_assum `MEM eq (CL_natOpEquations 0 _)`
    ((REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) o
      SIMP_RULE (srw_ss()) (CL_natOpEquations_def::LET_THM::nat_names_simps)) >>
  FIRST [
    complete (use_close ``CL_natName`` >> simp nat_eq_simps >>
      rpt (impl_tac >- (irule CL_Model_NatArg_package >> simp [] >> nat_arg_tac)) >> simp []),
    use_close ``CL_boolName`` >> simp nat_eq_simps >>
      rpt (impl_tac >-
        (irule bool_app >> simp [] >> rpt conj_tac >> nat_arg_tac)) >> simp []]
QED
