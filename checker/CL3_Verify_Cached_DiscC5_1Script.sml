Theory CL3_Verify_Cached_DiscC5_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Kernel_Core CLT3_Kernel_FEnv CLT_Kernel_Env CLT3_Cached_StateC
  CLT3_Cached_CoreC CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_Basis_Names CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Kernel_CoreDefs_1 CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2
  CL3_Verify_Cached_GuardsC_3 CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CL3_Verify_EnvBound_1
  CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2 CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4
  CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6 CL3_Verify_Cached_DiscC3_7 CL3_Verify_Cached_DiscC3_8
  CL3_Verify_Cached_DiscC3_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.OptBinderPairWS  Verify_Cached_DiscC5.lean:53 *)
Definition CL_Cached_OptBinderPairWS_def:
  ((CL_Cached_OptBinderPairWS : num -> CL_Expr list -> (CL_Expr # (CL_Expr # (CL_Expr # CL_Expr))) option -> bool)
     (d:num)
     (vs:CL_Expr list)
     NONE <=>
     T) /\
  ((CL_Cached_OptBinderPairWS : num -> CL_Expr list -> (CL_Expr # (CL_Expr # (CL_Expr # CL_Expr))) option -> bool)
     (d:num)
     (vs:CL_Expr list)
     (SOME (q:CL_Expr # (CL_Expr # (CL_Expr # CL_Expr)))) <=>
     CL_Expr_WScoped d (CL_Expr_instantiateList (FST q) vs 0) /\
     CL_Expr_WScoped d (CL_Expr_instantiateList (FST (SND q)) vs 1) /\
     CL_Expr_WScoped d (CL_Expr_instantiateList (FST (SND (SND q))) vs 0) /\
     CL_Expr_WScoped d (CL_Expr_instantiateList (SND (SND (SND q))) vs 1))
End

(* Lean: ConLeche.Cached.OptBinderPairWS.some_eq  Verify_Cached_DiscC5.lean:63 *)
Theorem CL_Cached_OptBinderPairWS_some_eq:
  !(d:num) (vs:CL_Expr list) (q:CL_Expr # (CL_Expr # (CL_Expr # CL_Expr))).
    CL_Cached_OptBinderPairWS d vs (SOME q) <=>
      CL_Expr_WScoped d (CL_Expr_instantiateList (FST q) vs 0) /\
      CL_Expr_WScoped d (CL_Expr_instantiateList (FST (SND q)) vs 1) /\
      CL_Expr_WScoped d (CL_Expr_instantiateList (FST (SND (SND q))) vs 0) /\
      CL_Expr_WScoped d (CL_Expr_instantiateList (SND (SND (SND q))) vs 1)
Proof
  simp [CL_Cached_OptBinderPairWS_def]
QED

(* Lean: ConLeche.Cached.wscoped_binderPair?  Verify_Cached_DiscC5.lean:69 *)
Theorem CL_Cached_wscoped_binderPairQ:
  !(d:num) (lam:bool) (b1:CL_Expr) (b2:CL_Expr) (vs:CL_Expr list).
    CL_Expr_WScoped d (CL_Expr_instantiateList b1 vs 0) ==>
    CL_Expr_WScoped d (CL_Expr_instantiateList b2 vs 0) ==>
    CL_Cached_OptBinderPairWS d vs (CL_Expr_binderPairQ lam b1 b2)
Proof
  rpt strip_tac >> Cases_on `CL_Expr_binderPairQ lam b1 b2` >>
  gvs [CL_Cached_OptBinderPairWS_def] >> PairCases_on `x` >>
  drule CL_Expr_binderPairQ_some >> strip_tac >>
  Cases_on `lam` >>
  gvs [CL_Expr_binderOf_def, CL_Cached_instList_lam_eq,
       CL_Cached_instList_forallE_eq, CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_natPred?  Verify_Cached_DiscC5.lean:84 *)
Theorem CL_Cached_wscoped_natPredQ:
  !(d:num) (e:CL_Expr). CL_Expr_WScoped d e ==> CL_Cached_OptWS d (CL_Expr_natPredQ e)
Proof
  rpt strip_tac >> Cases_on `CL_Expr_natPredQ e` >>
  gvs [CL_Cached_OptWS_def] >> metis_tac [CL_natPredQ_WScoped]
QED

(* Lean: ConLeche.Cached.StepPairWS  Verify_Cached_DiscC5.lean:90 *)
Definition CL_Cached_StepPairWS_def:
  ((CL_Cached_StepPairWS : num -> CL_DeltaStep -> bool) (d:num) (CL_DeltaStep_cont a b) <=>
     CL_Expr_WScoped d a /\ CL_Expr_WScoped d b) /\
  ((CL_Cached_StepPairWS : num -> CL_DeltaStep -> bool) (d:num) _ <=> T)
End

(* Lean: ConLeche.Cached.StepPairWS.cont_eq  Verify_Cached_DiscC5.lean:95 *)
Theorem CL_Cached_StepPairWS_cont_eq:
  !(d:num) (a:CL_Expr) (b:CL_Expr).
    CL_Cached_StepPairWS d (CL_DeltaStep_cont a b) <=> CL_Expr_WScoped d a /\ CL_Expr_WScoped d b
Proof
  simp [CL_Cached_StepPairWS_def]
QED

(* Lean: ConLeche.Cached.StepPairWS.eq_eq  Verify_Cached_DiscC5.lean:97 *)
Theorem CL_Cached_StepPairWS_eq_eq:
  !(d:num). CL_Cached_StepPairWS d CL_DeltaStep_eq <=> T
Proof
  simp [CL_Cached_StepPairWS_def]
QED

(* Lean: ConLeche.Cached.StepPairWS.diff_eq  Verify_Cached_DiscC5.lean:98 *)
Theorem CL_Cached_StepPairWS_diff_eq:
  !(d:num). CL_Cached_StepPairWS d CL_DeltaStep_diff <=> T
Proof
  simp [CL_Cached_StepPairWS_def]
QED

(* Lean: ConLeche.Cached.StepPairWS.unknown_eq  Verify_Cached_DiscC5.lean:99 *)
Theorem CL_Cached_StepPairWS_unknown_eq:
  !(d:num). CL_Cached_StepPairWS d CL_DeltaStep_unknown <=> T
Proof
  simp [CL_Cached_StepPairWS_def]
QED

(* Lean: ConLeche.Cached.LazyPairWS  Verify_Cached_DiscC5.lean:101 *)
Definition CL_Cached_LazyPairWS_def:
  ((CL_Cached_LazyPairWS : num -> CL_LazyRes -> bool) (d:num) (CL_LazyRes_unknown a b) <=>
     CL_Expr_WScoped d a /\ CL_Expr_WScoped d b) /\
  ((CL_Cached_LazyPairWS : num -> CL_LazyRes -> bool) (d:num) (CL_LazyRes_verdict _) <=> T)
End

(* Lean: ConLeche.Cached.LazyPairWS.unknown_eq  Verify_Cached_DiscC5.lean:106 *)
Theorem CL_Cached_LazyPairWS_unknown_eq:
  !(d:num) (a:CL_Expr) (b:CL_Expr).
    CL_Cached_LazyPairWS d (CL_LazyRes_unknown a b) <=> CL_Expr_WScoped d a /\ CL_Expr_WScoped d b
Proof
  simp [CL_Cached_LazyPairWS_def]
QED

(* Lean: ConLeche.Cached.LazyPairWS.verdict_eq  Verify_Cached_DiscC5.lean:108 *)
Theorem CL_Cached_LazyPairWS_verdict_eq:
  !(d:num) (v:bool). CL_Cached_LazyPairWS d (CL_LazyRes_verdict v) <=> T
Proof
  simp [CL_Cached_LazyPairWS_def]
QED

(* Lean: ConLeche.Cached.unfoldableHeadC_eq  Verify_Cached_DiscC5.lean:111 *)
Theorem CL_Cached_unfoldableHeadC_eq:
  !(env:CL_Env) (e:CL_Expr). CL_Cached_unfoldableHeadC (CL_mkFEnv env) e <=> CL_unfoldableHead env e
Proof
  ACCEPT_TAC CL_Cached_unfoldableHeadC_spec
QED

(* Lean: ConLeche.Cached.headHintC_eq  Verify_Cached_DiscC5.lean:114 *)
Theorem CL_Cached_headHintC_eq:
  !(env:CL_Env) (e:CL_Expr). CL_Cached_headHintC (CL_mkFEnv env) e = CL_headHint env e
Proof
  ACCEPT_TAC CL_Cached_headHintC_spec
QED

(* Lean: ConLeche.Cached.sameConstHeadsC_eq  Verify_Cached_DiscC5.lean:117 *)
Theorem CL_Cached_sameConstHeadsC_eq:
  !(a:CL_Expr) (b:CL_Expr). CL_Cached_sameConstHeadsC a b <=> CL_sameConstHeads a b
Proof
  ACCEPT_TAC CL_Cached_sameConstHeadsC_spec
QED

(* Lean: ConLeche.Cached.ctorTargetC_eq  Verify_Cached_DiscC5.lean:120 *)
Theorem CL_Cached_ctorTargetC_eq:
  !(env:CL_Env) (e:CL_Expr). CL_Cached_ctorTargetC (CL_mkFEnv env) e = CL_ctorTarget env e
Proof
  simp [CL_Cached_ctorTargetC_def, CL_ctorTarget_def,
        CL_Cached_iotaNumArgs_eq_length, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.Cached.ctorTargetForC_eq  Verify_Cached_DiscC5.lean:136 *)
Theorem CL_Cached_ctorTargetForC_eq:
  !(env:CL_Env) (eager:bool) (oo:CL_Expr) (e:CL_Expr).
    CL_Cached_ctorTargetForC (CL_mkFEnv env) eager oo e = CL_ctorTargetFor env eager oo e
Proof
  simp [CL_Cached_ctorTargetForC_def, CL_ctorTargetFor_def,
        CL_Cached_ctorTargetC_eq]
QED
