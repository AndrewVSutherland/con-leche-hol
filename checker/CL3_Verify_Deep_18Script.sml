Theory CL3_Verify_Deep_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_Env CL_Verify_StrLitExpr_1
  CLT_Kernel_ExprOps CL_Verify_InferLemmas_1 CLT3_Kernel_Core CL_Verify_Shift_1 CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Verify_EnvWF CLT_Verify_Shift CLT_Kernel_Level CL3_Kernel_TypeChecker_1
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_StrLitExpr_1
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
  CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
  CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16
  CL3_Verify_Deep_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stuck_defeq_shift[local]:
  !mode eager env fuel p d a b.
    CL_ShiftClaims mode eager env fuel ==> p <= d ==>
    CL_Expr_WScoped d a ==> CL_Expr_WScoped d b ==>
    (CL_pureFns mode eager env fuel).defeq (d + 1)
        (CL_Expr_shiftFrom p a) (CL_Expr_shiftFrom p b) =
      (CL_pureFns mode eager env fuel).defeq d a b
Proof
  simp [CL_ShiftClaims_def, CL_DefEqShift_def, CL_isDefEqCore_def] >>
  metis_tac []
QED

Theorem stuck_spine_shift[local]:
  !mode eager env fuel p d a b.
    CL_EnvWF env ==> CL_ShiftClaims mode eager env fuel ==> p <= d ==>
    CL_Expr_WScoped d a ==> CL_Expr_WScoped d b ==>
    ((CL_pureFns mode eager env fuel).defeq (d + 1)
       (CL_Expr_getAppFn (CL_Expr_shiftFrom p a))
       (CL_Expr_getAppFn (CL_Expr_shiftFrom p b)) =
     (CL_pureFns mode eager env fuel).defeq d (CL_Expr_getAppFn a) (CL_Expr_getAppFn b)) /\
    (CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env (d + 1)
       (CL_Expr_getAppArgs (CL_Expr_shiftFrom p a))
       (CL_Expr_getAppArgs (CL_Expr_shiftFrom p b)) =
     CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env d
       (CL_Expr_getAppArgs a) (CL_Expr_getAppArgs b))
Proof
  rpt strip_tac
  >- (simp [CL_Expr_getAppFn_shiftFrom] >> irule stuck_defeq_shift >>
      metis_tac [CL_Expr_WScoped_getAppFn])
  >- (simp [CL_Expr_getAppArgs_shiftFrom] >> irule CL_defEqList_shift >>
      metis_tac [CL_Expr_WScoped_getAppArgs])
QED

Theorem stuck_string_shift[local]:
  !mode eager env fuel p d st a.
    CL_ShiftClaims mode eager env fuel ==> p <= d ==> CL_Expr_WScoped d a ==>
    ((CL_pureFns mode eager env fuel).defeq (d + 1)
       (CL_strLitToConstructor st) (CL_Expr_shiftFrom p a) =
     (CL_pureFns mode eager env fuel).defeq d (CL_strLitToConstructor st) a) /\
    ((CL_pureFns mode eager env fuel).defeq (d + 1)
       (CL_Expr_shiftFrom p a) (CL_strLitToConstructor st) =
     (CL_pureFns mode eager env fuel).defeq d a (CL_strLitToConstructor st))
Proof
  rpt strip_tac
  >- (qspecl_then [‘mode’, ‘eager’, ‘env’, ‘fuel’, ‘p’, ‘d’,
          ‘CL_strLitToConstructor st’, ‘a’] mp_tac stuck_defeq_shift >>
      simp [CL_strLitToConstructor_shiftFrom, CL_strLitToConstructor_WScoped])
  >- (qspecl_then [‘mode’, ‘eager’, ‘env’, ‘fuel’, ‘p’, ‘d’,
          ‘a’, ‘CL_strLitToConstructor st’] mp_tac stuck_defeq_shift >>
      simp [CL_strLitToConstructor_shiftFrom, CL_strLitToConstructor_WScoped])
QED

Theorem stuck_eta_shift[local]:
  !mode eager env fuel p d ty body b.
    CL_EnvWF env ==> CL_ShiftClaims mode eager env fuel ==> p <= d ==>
    CL_Expr_WScoped d (CL_Expr_lam ty body) ==> CL_Expr_WScoped d b ==>
    CL_etaCert_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1)
       (CL_Expr_shiftFrom p ty) (CL_Expr_shiftFrom p body) (CL_Expr_shiftFrom p b) =
    CL_etaCert_CheckM mode (CL_pureFns mode eager env fuel) env d ty body b
Proof
  rw [CL_Expr_WScoped_def] >> irule CL_etaCert_shift >> simp []
QED

Theorem stuck_spine_length[local]:
  !p a. LENGTH (CL_Expr_getAppArgs (CL_Expr_shiftFrom p a)) =
        LENGTH (CL_Expr_getAppArgs a)
Proof
  simp [CL_Expr_getAppArgs_shiftFrom]
QED

(* Keep free-variable shifts in constructor form without splitting the index test. *)
val stuck_shift_rules = CL_shiftFrom_fvar ::
  List.filter (fn th =>
    not (can (find_term (same_const “CL_Expr_fvar”)) (concl th)))
    (CONJUNCTS CL_Expr_shiftFrom_def);

(* Instantiate the shift certificates on the unshifted pair, then put
   their left sides in the constructor form of the unfolded comparison. *)
fun stuck_case_tac (g as (_, goal)) =
  let
    val [mode,r,env,d,a,b] = #2 (strip_comb (rhs goal))
    val [_,eager,_,fuel] = #2 (strip_comb r)
    val [_,_,_,_,sa,_] = #2 (strip_comb (lhs goal))
    val p = hd (#2 (strip_comb sa))
    val common = [mode,eager,env,fuel,p,d]
    fun is ctor = same_const ctor o #1 o strip_comb
    val lam = is “CL_Expr_lam”
    val app = is “CL_Expr_app”
    val lit = is “CL_Expr_lit”
    val str = is “CL_Literal_strVal”
    val cnst = is “CL_Expr_const”
    fun add th args =
      mp_tac (SPECL (common @ args) th) >>
      asm_simp_tac bool_ss [] >>
      disch_then (assume_tac o PURE_REWRITE_RULE stuck_shift_rules)
    fun lens x = assume_tac
      (PURE_REWRITE_RULE stuck_shift_rules (SPECL [p,x] stuck_spine_length))
    fun string l ap =
      let val ll = rand l and ff = rand (rator ap) in
        if is_var ll then Cases_on [ANTIQUOTE ll] >> stuck_case_tac
        else if is_var ff then Cases_on [ANTIQUOTE ff] >> stuck_case_tac
        else if str ll andalso cnst ff then add stuck_string_shift [rand ll,ap]
        else ALL_TAC
      end
  in
    (if lam a then add stuck_eta_shift (#2 (strip_comb a) @ [b])
     else if lam b then add stuck_eta_shift (#2 (strip_comb b) @ [a])
     else if app a andalso app b then add stuck_spine_shift [a,b] >> lens a >> lens b
     else if lit a andalso app b then string a b
     else if app a andalso lit b then string b a
     else ALL_TAC) g
  end;

(* Lean: ConLeche.defeqStuck_shift  Verify_Deep.lean:2684 *)
Theorem CL_defeqStuck_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(wa:CL_Expr) (wb:CL_Expr).
          CL_Expr_WScoped d wa ==>
          CL_Expr_WScoped d wb ==>
          CL_defeqStuck_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p wa)
            (CL_Expr_shiftFrom p wb) =
            CL_defeqStuck_CheckM mode (CL_pureFns mode eager env fuel) env d wa wb))
Proof
  rpt strip_tac >>
  ‘CL_stuckIrrel_CheckM (CL_pureFns mode eager env fuel) env (d + 1)
      (CL_Expr_shiftFrom p wa) (CL_Expr_shiftFrom p wb) =
    CL_stuckIrrel_CheckM (CL_pureFns mode eager env fuel) env d wa wb’
    by metis_tac [CL_stuckIrrel_shift] >>
  Cases_on ‘wa’ >> Cases_on ‘wb’ >> stuck_case_tac >>
  qpat_x_assum ‘CL_stuckIrrel_CheckM _ _ _ _ _ = _’
    (assume_tac o PURE_REWRITE_RULE stuck_shift_rules) >>
  asm_simp_tac (srw_ss ()) (CL_defeqStuck_CheckM_def :: CL_shiftIdx_beq :: stuck_shift_rules)
QED
