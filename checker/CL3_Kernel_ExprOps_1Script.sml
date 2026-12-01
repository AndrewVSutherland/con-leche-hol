Theory CL3_Kernel_ExprOps_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Expr CLT3_Kernel_ExprOps CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CL_Kernel_ExprOps_1 CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_Expr_2 CL3_Kernel_Expr_1 CL3_Kernel_Expr_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.looseBVarsBounded_iff  Kernel_ExprOps.lean:90 *)
Theorem CL_Expr_looseBVarsBounded_iff:
  !(x:CL_Expr) (k:num). CL_Expr_looseBVarsBounded k x <=> CL_Expr_bvarBound x <= k
Proof
  Induct >> simp [CL_Expr_looseBVarsBounded_def, CL_Expr_bvarBound_def,
                  MAX_LE, SUB_RIGHT_LESS_EQ, ADD_COMM, GSYM ADD1]
QED

(* Lean: ConLeche.Expr.fvarRange  Kernel_ExprOps.lean:97 *)
Definition CL_Expr_fvarRange_def:
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_fvar idx _) = idx + 1 /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_bvar _) = 0 /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_sort _) = 0 /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_const _ _) = 0 /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_lit _) = 0 /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_app f a) = MAX (CL_Expr_fvarRange f) (CL_Expr_fvarRange a) /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_lam ty body) =
    MAX (CL_Expr_fvarRange ty) (CL_Expr_fvarRange body) /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_forallE ty body) =
    MAX (CL_Expr_fvarRange ty) (CL_Expr_fvarRange body) /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_letE ty vall body) =
    MAX (MAX (CL_Expr_fvarRange ty) (CL_Expr_fvarRange vall)) (CL_Expr_fvarRange body) /\
  (CL_Expr_fvarRange : CL_Expr -> num) (CL_Expr_proj _ _ e) = CL_Expr_fvarRange e
End

(* Lean: ConLeche.Expr.hasFvar_eq_false_iff  Kernel_ExprOps.lean:110 *)
Theorem CL_Expr_hasFvar_eq_false_iff:
  !(x:CL_Expr). ~CL_Expr_hasFvar x <=> CL_Expr_fvarRange x = 0
Proof
  Induct >> gvs [CL_Expr_hasFvar_def, CL_Expr_fvarRange_def, DE_MORGAN_THM]
QED

(* Lean: ConLeche.Expr.fvarBRaw_exact  Kernel_ExprOps.lean:372 *)
Theorem CL_Expr_fvarBRaw_exact:
  !(e:CL_Expr). CL_Expr_fvarBRaw e < CL_satRange ==> CL_Expr_fvarBRaw e = CL_Expr_fvarRange e
Proof
  Induct >>
  simp [CL_Expr_fvarRange_def, CL_Expr_fvarBRaw_bvar, CL_Expr_fvarBRaw_fvar,
        CL_Expr_fvarBRaw_sort, CL_Expr_fvarBRaw_const, CL_Expr_fvarBRaw_lit,
        CL_Expr_fvarBRaw_app, CL_Expr_fvarBRaw_lam, CL_Expr_fvarBRaw_forallE,
        CL_Expr_fvarBRaw_letE, CL_Expr_fvarBRaw_proj, MAX_LT] >>
  rw [MIN_DEF] >> fs []
QED

(* Lean: ConLeche.Expr.MemoFInv  Kernel_ExprOps.lean:401 *)
Definition CL_Expr_MemoFInv_def:
  (CL_Expr_MemoFInv : (CL_Expr |-> num) -> bool) (memo:(CL_Expr |-> num)) <=>
    !(e:CL_Expr) (r:num). FLOOKUP memo e = SOME r ==> r = CL_Expr_fvarRange e
End

(* Lean: ConLeche.Expr.MemoFInv.empty  Kernel_ExprOps.lean:405 *)
Theorem CL_Expr_MemoFInv_empty:
  CL_Expr_MemoFInv FEMPTY
Proof
  simp [CL_Expr_MemoFInv_def]
QED

(* Lean: ConLeche.Expr.MemoFInv.insert  Kernel_ExprOps.lean:408 *)
Theorem CL_Expr_MemoFInv_insert:
  !(memo:(CL_Expr |-> num)).
    CL_Expr_MemoFInv memo ==>
    (!(e:CL_Expr) (r:num). r = CL_Expr_fvarRange e ==> CL_Expr_MemoFInv (memo |+ (e, r)))
Proof
  rw [CL_Expr_MemoFInv_def, FLOOKUP_UPDATE] >>
  fs [AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.Expr.fvarRangeGo_spec  Kernel_ExprOps.lean:420 *)
Theorem CL_Expr_fvarRangeGo_spec:
  !(e:CL_Expr) (memo:(CL_Expr |-> num)).
    CL_Expr_MemoFInv memo ==>
    FST (CL_Expr_fvarRangeGo memo e) = CL_Expr_fvarRange e /\
    CL_Expr_MemoFInv (SND (CL_Expr_fvarRangeGo memo e))
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Expr_fvarRangeGo_def]) THENC
            RAND_CONV (ONCE_REWRITE_CONV [CL_Expr_fvarRangeGo_def])) >>
  gvs [CL_Expr_fvarRange_def, pairTheory.UNCURRY_VAR] >>
  CASE_TAC >> gvs [] >>
  TRY (qpat_x_assum ‘CL_Expr_MemoFInv memo’
         (strip_assume_tac o REWRITE_RULE [CL_Expr_MemoFInv_def]) >>
       first_x_assum drule >> simp [CL_Expr_fvarRange_def] >> NO_TAC) >>
  fs [CL_Expr_MemoFInv_insert, CL_Expr_fvarRange_def]
QED

(* Lean: ConLeche.Expr.fvarRangeMemo_eq  Kernel_ExprOps.lean:476 *)
Theorem CL_Expr_fvarRangeMemo_eq:
  !(e:CL_Expr). CL_Expr_fvarRangeMemo e = CL_Expr_fvarRange e
Proof
  simp [CL_Expr_fvarRangeMemo_def, CL_Expr_fvarRangeGo_spec, CL_Expr_MemoFInv_empty]
QED

(* Lean: ConLeche.Expr.fvarB_eq  Kernel_ExprOps.lean:481 *)
Theorem CL_Expr_fvarB_eq:
  !(e:CL_Expr). CL_Expr_fvarB e = CL_Expr_fvarRange e
Proof
  rw [CL_Expr_fvarB_def, CL_Expr_fvarRangeMemo_eq] >>
  irule CL_Expr_fvarBRaw_exact >>
  rename1 ‘CL_Expr_fvarBRaw e’ >>
  qspec_then ‘e’ mp_tac CL_Expr_fvarBRaw_lt >>
  fs [CL_satRange_def] >> decide_tac
QED

(* Lean: ConLeche.Expr.instantiateList_eq_self  Kernel_ExprOps.lean:578 *)
Theorem CL_Expr_instantiateList_eq_self:
  !(vs:CL_Expr list) (e:CL_Expr) (d:num).
    CL_Expr_looseBVarsBounded d e ==> CL_Expr_instantiateList e vs d = e
Proof
  gen_tac >> Induct >> rw [CL_Expr_looseBVarsBounded_def, CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Expr.instantiate1Lift  Kernel_ExprOps.lean:694 *)
Definition CL_Expr_instantiate1Lift_def:
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_bvar i) (v:CL_Expr) (d:num) =
    (if i = d then CL_Expr_liftLooseBVars d 0 v else if i > d then CL_Expr_bvar (i - 1) else CL_Expr_bvar i) /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_fvar idx ty) (v:CL_Expr)
    (d:num) =
    CL_Expr_fvar idx ty /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_sort u) (v:CL_Expr) (d:num) =
    CL_Expr_sort u /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_const n us) (v:CL_Expr) (d:num) =
    CL_Expr_const n us /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_app f a) (v:CL_Expr) (d:num) =
    CL_Expr_app (CL_Expr_instantiate1Lift f v d) (CL_Expr_instantiate1Lift a v d) /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_lam ty body) (v:CL_Expr)
    (d:num) =
    CL_Expr_lam (CL_Expr_instantiate1Lift ty v d) (CL_Expr_instantiate1Lift body v (d + 1)) /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_forallE ty body) (v:CL_Expr)
    (d:num) =
    CL_Expr_forallE (CL_Expr_instantiate1Lift ty v d) (CL_Expr_instantiate1Lift body v (d + 1)) /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_letE ty vall body) (v:CL_Expr)
    (d:num) =
    CL_Expr_letE (CL_Expr_instantiate1Lift ty v d) (CL_Expr_instantiate1Lift vall v d)
      (CL_Expr_instantiate1Lift body v (d + 1)) /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_lit l) (v:CL_Expr) (d:num) =
    CL_Expr_lit l /\
  (CL_Expr_instantiate1Lift : CL_Expr -> CL_Expr -> num -> CL_Expr) (CL_Expr_proj s i e) (v:CL_Expr) (d:num) =
    CL_Expr_proj s i (CL_Expr_instantiate1Lift e v d)
End

(* Lean: ConLeche.Expr.abstractRange  Kernel_ExprOps.lean:754 *)
Definition CL_Expr_abstractRange_def:
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_bvar i) (d:num) (k:num) (c:num) =
    CL_Expr_bvar i /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_fvar idx ty) (d:num) (k:num)
    (c:num) =
    (if d <= idx /\ idx < d + k then CL_Expr_bvar (c + (d + k - 1 - idx)) else CL_Expr_fvar idx ty) /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_sort u) (d:num) (k:num) (c:num) =
    CL_Expr_sort u /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_const n us) (d:num) (k:num)
    (c:num) =
    CL_Expr_const n us /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_app f a) (d:num) (k:num)
    (c:num) =
    CL_Expr_app (CL_Expr_abstractRange f d k c) (CL_Expr_abstractRange a d k c) /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_lam ty body) (d:num) (k:num)
    (c:num) =
    CL_Expr_lam (CL_Expr_abstractRange ty d k c) (CL_Expr_abstractRange body d k (c + 1)) /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_forallE ty body) (d:num)
    (k:num)
    (c:num) =
    CL_Expr_forallE (CL_Expr_abstractRange ty d k c) (CL_Expr_abstractRange body d k (c + 1)) /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_letE ty vall body) (d:num)
    (k:num)
    (c:num) =
    CL_Expr_letE (CL_Expr_abstractRange ty d k c) (CL_Expr_abstractRange vall d k c)
      (CL_Expr_abstractRange body d k (c + 1)) /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_lit l) (d:num) (k:num) (c:num) =
    CL_Expr_lit l /\
  (CL_Expr_abstractRange : CL_Expr -> num -> num -> num -> CL_Expr) (CL_Expr_proj s i e) (d:num) (k:num)
    (c:num) =
    CL_Expr_proj s i (CL_Expr_abstractRange e d k c)
End

(* Lean: ConLeche.Expr.instantiateLift_of_bvarBound_le  Kernel_ExprOps.lean:963 *)
Theorem CL_Expr_instantiateLift_of_bvarBound_le:
  !(vs:CL_Expr list) (e:CL_Expr) (d:num). CL_Expr_bvarBound e <= d ==> CL_Expr_instantiateLift e vs d = e
Proof
  simp [GSYM CL_Expr_looseBVarsBounded_iff] >>
  gen_tac >> Induct >> rw [CL_Expr_looseBVarsBounded_def, CL_Expr_instantiateLift_def]
QED

(* Lean: ConLeche.Level.hasParam  Kernel_ExprOps.lean:1019 *)
Definition CL_Level_hasParam_def:
  ((CL_Level_hasParam : CL_Level -> bool) (CL_Level_param _) <=> T) /\
  ((CL_Level_hasParam : CL_Level -> bool) CL_Level_zero <=> F) /\
  ((CL_Level_hasParam : CL_Level -> bool) (CL_Level_succ u) <=> CL_Level_hasParam u) /\
  ((CL_Level_hasParam : CL_Level -> bool) (CL_Level_max u v) <=> CL_Level_hasParam u \/ CL_Level_hasParam v) /\
  ((CL_Level_hasParam : CL_Level -> bool) (CL_Level_imax u v) <=>
     CL_Level_hasParam u \/ CL_Level_hasParam v)
End

(* Lean: ConLeche.Level.subst_eq_self  Kernel_ExprOps.lean:1027 *)
Theorem CL_Level_subst_eq_self:
  !(ks:CL_Name list) (vs:CL_Level list) (l:CL_Level). ~CL_Level_hasParam l ==> CL_Level_subst ks vs l = l
Proof
  ntac 2 gen_tac >> Induct >>
  gvs [CL_Level_hasParam_def, CL_Level_subst_def, DE_MORGAN_THM]
QED

(* Lean: ConLeche.Level.allParamsDefined_of_not_hasParam  Kernel_ExprOps.lean:1033 *)
Theorem CL_Level_allParamsDefined_of_not_hasParam:
  !(params:CL_Name list) (l:CL_Level). ~CL_Level_hasParam l ==> CL_Level_allParamsDefined params l
Proof
  gen_tac >> Induct >>
  gvs [CL_Level_hasParam_def, CL_Level_allParamsDefined_def, DE_MORGAN_THM]
QED
