Theory CL3_Verify_Cached_DiscC3_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Cached_CoreC CLT_Kernel_ExprOps CLT_Kernel_Name CLT3_Cached_ExprOpsC CLT_Kernel_CoreDefs
  CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_Expr CLT_Verify_Shift CL_Verify_Shift_1 CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Kernel_Error CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Kernel_Expr_1 CL3_Kernel_Expr_2 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_GuardsC_1
  CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3 CL3_Verify_Cached_GuardsC_4
  CL3_Verify_Cached_GuardsC_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC3_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.getAppArgsArr_size  Verify_Cached_DiscC3.lean:174 *)
Theorem CL_Cached_getAppArgsArr_size:
  !(e:CL_Expr). LENGTH (CL_Cached_getAppArgsArr e) = LENGTH (CL_Expr_getAppArgs e)
Proof
  simp [CL_Cached_getAppArgsArr_toList]
QED

(* Lean: ConLeche.Cached.mkAppRange_eq  Verify_Cached_DiscC3.lean:178 *)
Theorem CL_Cached_mkAppRange_eq:
  !(f:CL_Expr) (A:CL_Expr list) (i:num) (j:num).
    CL_Cached_mkAppRange f A i j = CL_Expr_mkAppN f (DROP i (TAKE j A))
Proof
  ho_match_mp_tac CL_Cached_mkAppRange_ind >> rpt strip_tac >>
  ONCE_REWRITE_TAC [CL_Cached_mkAppRange_def] >>
  IF_CASES_TAC
  >- (`i < LENGTH (TAKE j A)` by (simp [LENGTH_TAKE_EQ] >> decide_tac) >>
      drule_then SUBST1_TAC DROP_EL_CONS >>
      gvs [CL_Expr_mkAppN_def, EL_TAKE]) >>
  `LENGTH (TAKE j A) <= i` by (simp [LENGTH_TAKE_EQ] >> decide_tac) >>
  simp [DROP_LENGTH_TOO_LONG, CL_Expr_mkAppN_def]
QED

(* Lean: ConLeche.Cached.pushRange_toList  Verify_Cached_DiscC3.lean:193 *)
Theorem CL_Cached_pushRange_toList:
  !(acc:CL_Expr list) (A:CL_Expr list) (i:num) (j:num).
    CL_Cached_pushRange acc A i j = acc ++ DROP i (TAKE j A)
Proof
  ho_match_mp_tac CL_Cached_pushRange_ind >> rpt strip_tac >>
  ONCE_REWRITE_TAC [CL_Cached_pushRange_def] >>
  IF_CASES_TAC
  >- (`i < LENGTH (TAKE j A)` by (simp [LENGTH_TAKE_EQ] >> decide_tac) >>
      drule_then SUBST1_TAC DROP_EL_CONS >>
      qpat_x_assum `_ ==> CL_Cached_pushRange _ _ _ _ = _`
        (fn ih => qpat_assum `_ /\ _` (SUBST1_TAC o MATCH_MP ih)) >>
      ASM_SIMP_TAC bool_ss [EL_TAKE, SNOC_APPEND, GSYM APPEND_ASSOC, APPEND]) >>
  `LENGTH (TAKE j A) <= i` by (simp [LENGTH_TAKE_EQ] >> decide_tac) >>
  simp [DROP_LENGTH_TOO_LONG]
QED

(* Lean: ConLeche.Cached.iotaReduct_eq  Verify_Cached_DiscC3.lean:208 *)
Theorem CL_Cached_iotaReduct_eq:
  !(rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (A:CL_Expr list) (M:CL_Expr list) (rP:num) (k:num) (i:num).
    CL_Expr_instantiateRev
      (CL_Expr_instantiateLevelParams lps us (CL_Expr_lamBody (rP + rl.nfields) rl.rhs))
      (CL_Cached_iotaVals A (MIN rP k) M i)
      0 =
      CL_RecRule_iotaReduct rl lps us rP (TAKE rP (TAKE k A) ++ DROP i M)
Proof
  simp [CL_Expr_instantiateRev_spec, CL_Cached_iotaVals_def,
        CL_Cached_pushRange_toList, CL_RecRule_iotaReduct_def,
        TAKE_TAKE_MIN, TAKE_LENGTH_ID]
QED

(* Lean: ConLeche.Cached.take_getD_of_lt  Verify_Cached_DiscC3.lean:219 *)
Theorem CL_Cached_take_getD_of_lt:
  !(A:CL_Expr list) (i:num) (k:num).
    i < k ==> CL_List_getD (TAKE k A) i (CL_Expr_bvar 0) = CL_Cached_spineArg A i
Proof
  rpt strip_tac >>
  `i < LENGTH (TAKE k A) <=> i < LENGTH A` by
    (simp [LENGTH_TAKE_EQ] >> decide_tac) >>
  simp [CL_Cached_spineArg_def, CL_Expr_mkBvar_eq, CL_List_getD_def,
        oEL_THM, EL_TAKE]
QED

(* Lean: ConLeche.Cached.AllWS.spineArg  Verify_Cached_DiscC3.lean:224 *)
Theorem CL_Cached_AllWS_spineArg:
  !(d:num) (A:CL_Expr list). CL_Cached_AllWS d A ==> (!(i:num). CL_Expr_WScoped d (CL_Cached_spineArg A i))
Proof
  simp [CL_Cached_spineArg_def, CL_Expr_mkBvar_eq, CL_Cached_AllWS_getD]
QED

(* Lean: ConLeche.Cached.length_take_of_le  Verify_Cached_DiscC3.lean:233 *)
Theorem CL_Cached_length_take_of_le:
  !(A:CL_Expr list) (k:num). k <= LENGTH A ==> LENGTH (TAKE k A) = k
Proof
  simp [LENGTH_TAKE]
QED

(* Lean: ConLeche.Cached.getAppArgs_const'  Verify_Cached_DiscC3.lean:237 *)
Theorem CL_Cached_getAppArgs_const':
  !(c:CL_Name) (us:CL_Level list). CL_Expr_getAppArgs (CL_Expr_const c us) = []
Proof
  simp [CL_Expr_getAppArgs_def]
QED

(* Lean: ConLeche.Cached.getAppFn_const'  Verify_Cached_DiscC3.lean:239 *)
Theorem CL_Cached_getAppFn_const':
  !(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn (CL_Expr_const c us) = CL_Expr_const c us
Proof
  simp [CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Cached.leafGuardP  Verify_Cached_DiscC3.lean:263 *)
Definition CL_Cached_leafGuardP_def:
  (CL_Cached_leafGuardP : CL_Expr -> CL_Expr -> bool) (fab:CL_Expr) (major:CL_Expr) <=>
    EVERY (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves major)) (CL_Expr_fvarLeaves fab)
End

(* Lean: ConLeche.Cached.leafGuard_eq  Verify_Cached_DiscC3.lean:267 *)
Theorem CL_Cached_leafGuard_eq:
  !(fab:CL_Expr) (major:CL_Expr). CL_Expr_leafGuard fab major <=> CL_Cached_leafGuardP fab major
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`fab`, `major`, `fab`, `major`] CL_Cached_leafGuard_spec') >>
  simp [CL_Cached_leafGuardP_def]
QED

(* Lean: ConLeche.Cached.wscopedBC_eq  Verify_Cached_DiscC3.lean:271 *)
Theorem CL_Cached_wscopedBC_eq:
  !(d:num) (e:CL_Expr). CL_Expr_wscopedBC d e <=> CL_Expr_wscopedB d e
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`d`, `e`, `e`] CL_Cached_wscopedB_spec') >> simp []
QED

(* Lean: ConLeche.Cached.wscoped_of_wscopedB  Verify_Cached_DiscC3.lean:275 *)
Theorem CL_Cached_wscoped_of_wscopedB:
  !(d:num) (e:CL_Expr). CL_Expr_wscopedB d e ==> CL_Expr_WScoped d e
Proof
  simp [CL_Expr_WScoped_of_wscopedB]
QED

(* Lean: ConLeche.Cached.andRescueSlotsF_eq  Verify_Cached_DiscC3.lean:280 *)
Theorem CL_Cached_andRescueSlotsF_eq:
  !(env:CL_Env) (ctor:CL_Name) (nP:num).
    CL_FEnv_andRescueSlotsF (CL_mkFEnv env) ctor nP <=> CL_andRescueSlots env ctor nP
Proof
  ACCEPT_TAC CL_Cached_andRescueSlotsF_spec
QED

(* Lean: ConLeche.Cached.proofIrrelGate  Verify_Cached_DiscC3.lean:284 *)
Definition CL_Cached_proofIrrelGate_CheckM_def:
  (CL_Cached_proofIrrelGate_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_CheckMode_verifiedChecks mode then CL_proofIrrel_CheckM r depth a b else CL_Except_ok T
End

Definition CL_Cached_proofIrrelGate_FueledM_def:
  (CL_Cached_proofIrrelGate_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_CheckMode_verifiedChecks mode then CL_proofIrrel_FueledM r depth a b else CL_FueledM_pure T
End

(* Lean: ConLeche.Cached.proofIrrelGate_of  Verify_Cached_DiscC3.lean:289 *)
Theorem CL_Cached_proofIrrelGate_of_CheckM:
  !(r:CL_CoreFns_CheckM) (depth:num) (a:CL_Expr) (b:CL_Expr).
    CL_Cached_proofIrrelGate_CheckM CL_CheckMode_verified r depth a b = CL_proofIrrel_CheckM r depth a b
Proof
  simp [CL_Cached_proofIrrelGate_CheckM_def, CL_CheckMode_verifiedChecks_def]
QED
