Theory CL3_Kernel_Canon_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Canon CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT3_Kernel_Env
  CL_Kernel_Expr_2 CL_Kernel_Name_1 CL_Kernel_Expr_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.canonExprEqFast  Kernel_Canon.lean:113 *)
Definition CL_canonExprEqFast_def:
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_bvar i)
     (CL_Expr_bvar j) <=>
     i = j) /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_fvar i t)
     (CL_Expr_fvar j t') <=>
     i = j /\ CL_canonExprEqFast m m' t t') /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_sort u)
     (CL_Expr_sort v) <=>
     CL_canonLevel m u = CL_canonLevel m' v) /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_const n us)
     (CL_Expr_const n' us') <=>
     n = n' /\ MAP (CL_canonLevel m) us = MAP (CL_canonLevel m') us') /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_app f a)
     (CL_Expr_app f' a') <=>
     CL_canonExprEqFast m m' f f' /\ CL_canonExprEqFast m m' a a') /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_lam t b)
     (CL_Expr_lam t' b') <=>
     CL_canonExprEqFast m m' t t' /\ CL_canonExprEqFast m m' b b') /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_forallE t b)
     (CL_Expr_forallE t' b') <=>
     CL_canonExprEqFast m m' t t' /\ CL_canonExprEqFast m m' b b') /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_letE t v b)
     (CL_Expr_letE t' v' b') <=>
     (CL_canonExprEqFast m m' t t' /\ CL_canonExprEqFast m m' v v') /\ CL_canonExprEqFast m m' b b') /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_lit l)
     (CL_Expr_lit l') <=>
     l = l') /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     (CL_Expr_proj s i e)
     (CL_Expr_proj s' i' e') <=>
     (s = s' /\ i = i') /\ CL_canonExprEqFast m m' e e') /\
  ((CL_canonExprEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_Expr -> CL_Expr -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     _
     _ <=>
     F)
End

(* Lean: ConLeche.ConstantVal.canonEqFast  Kernel_Canon.lean:175 *)
Definition CL_ConstantVal_canonEqFast_def:
  (CL_ConstantVal_canonEqFast : CL_ConstantVal -> CL_ConstantVal -> bool) (cv:CL_ConstantVal)
    (cv':CL_ConstantVal) <=>
    (cv.name = cv'.name /\ LENGTH cv.levelParams = LENGTH cv'.levelParams) /\
    CL_canonExprEqFast (CL_canonNameMap cv.levelParams) (CL_canonNameMap cv'.levelParams) cv.type cv'.type
End

(* Lean: ConLeche.canonRulesEqFast  Kernel_Canon.lean:198 *)
Definition CL_canonRulesEqFast_def:
  ((CL_canonRulesEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_RecRule list -> CL_RecRule list -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     []
     [] <=>
     T) /\
  ((CL_canonRulesEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_RecRule list -> CL_RecRule list -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     ((r:CL_RecRule) :: (rs:CL_RecRule list))
     ((r':CL_RecRule) :: (rs':CL_RecRule list)) <=>
     ((<| ctor := r.ctor ; nfields := r.nfields ; fire := r.fire ; rhs := CL_Expr_bvar 0 |> : CL_RecRule) =
        (<| ctor := r'.ctor ; nfields := r'.nfields ; fire := r'.fire ; rhs := CL_Expr_bvar 0 |> : CL_RecRule) /\
      CL_canonExprEqFast m m' r.rhs r'.rhs) /\
     CL_canonRulesEqFast m m' rs rs') /\
  ((CL_canonRulesEqFast : (CL_Name -> CL_Name) -> (CL_Name -> CL_Name) -> CL_RecRule list -> CL_RecRule list -> bool)
     (m:CL_Name -> CL_Name)
     (m':CL_Name -> CL_Name)
     _
     _ <=>
     F)
End

(* Lean: ConLeche.ConstantInfo.canonEqFast  Kernel_Canon.lean:228 *)
Definition CL_ConstantInfo_canonEqFast_def:
  ((CL_ConstantInfo_canonEqFast : CL_ConstantInfo -> CL_ConstantInfo -> bool) (CL_ConstantInfo_axiomInfo cv)
     (CL_ConstantInfo_axiomInfo cv') <=>
     CL_ConstantVal_canonEqFast cv cv') /\
  ((CL_ConstantInfo_canonEqFast : CL_ConstantInfo -> CL_ConstantInfo -> bool)
     (CL_ConstantInfo_defnInfo cv v h)
     (CL_ConstantInfo_defnInfo cv' v' h') <=>
     (CL_ConstantVal_canonEqFast cv cv' /\
      CL_canonExprEqFast (CL_canonNameMap cv.levelParams) (CL_canonNameMap cv'.levelParams) v v') /\
     h = h') /\
  ((CL_ConstantInfo_canonEqFast : CL_ConstantInfo -> CL_ConstantInfo -> bool) (CL_ConstantInfo_thmInfo cv)
     (CL_ConstantInfo_thmInfo cv') <=>
     CL_ConstantVal_canonEqFast cv cv') /\
  ((CL_ConstantInfo_canonEqFast : CL_ConstantInfo -> CL_ConstantInfo -> bool) (CL_ConstantInfo_indInfo cv _)
     (CL_ConstantInfo_indInfo cv' _) <=>
     CL_ConstantVal_canonEqFast cv cv') /\
  ((CL_ConstantInfo_canonEqFast : CL_ConstantInfo -> CL_ConstantInfo -> bool)
     (CL_ConstantInfo_ctorInfo cv nP nF TT)
     (CL_ConstantInfo_ctorInfo cv' nP' nF' T') <=>
     ((CL_ConstantVal_canonEqFast cv cv' /\ nP = nP') /\ nF = nF') /\ TT = T') /\
  ((CL_ConstantInfo_canonEqFast : CL_ConstantInfo -> CL_ConstantInfo -> bool)
     (CL_ConstantInfo_recInfo cv mI rP isK rules)
     (CL_ConstantInfo_recInfo cv' mI' rP' isK' rules') <=>
     (((CL_ConstantVal_canonEqFast cv cv' /\ mI = mI') /\ rP = rP') /\ (isK <=> isK')) /\
     CL_canonRulesEqFast (CL_canonNameMap cv.levelParams) (CL_canonNameMap cv'.levelParams) rules rules') /\
  ((CL_ConstantInfo_canonEqFast : CL_ConstantInfo -> CL_ConstantInfo -> bool) _ _ <=> F)
End

(* Lean: ConLeche.eq_of_listBeqBy  Kernel_Canon.lean:297 *)
Theorem CL_eq_of_listBeqBy:
  !(f:'alpha -> 'alpha -> bool).
    (!(a:'alpha) (b:'alpha). f a b ==> a = b) ==>
    (!(l:'alpha list) (l':'alpha list). CL_listBeqBy f l l' ==> l = l')
Proof
  gen_tac >> strip_tac >> Induct >> Cases_on `l'` >>
  simp [CL_listBeqBy_def] >> metis_tac []
QED

(* Lean: ConLeche.ConstantVal.eq_of_beqP  Kernel_Canon.lean:309 *)
Theorem CL_ConstantVal_eq_of_beqP:
  !(a:CL_ConstantVal) (b:CL_ConstantVal). CL_ConstantVal_beqP a b ==> a = b
Proof
  simp [CL_ConstantVal_beqP_def, CL_ConstantVal_component_equality]
QED

(* Lean: ConLeche.RecRuleFire.eq_of_beqP  Kernel_Canon.lean:323 *)
Theorem CL_RecRuleFire_eq_of_beqP:
  !(a:CL_RecRuleFire) (b:CL_RecRuleFire). CL_RecRuleFire_beqP a b ==> a = b
Proof
  Cases_on `a` >> Cases_on `b` >> simp [CL_RecRuleFire_beqP_def]
QED

(* Lean: ConLeche.RecRule.eq_of_beqP  Kernel_Canon.lean:330 *)
Theorem CL_RecRule_eq_of_beqP:
  !(a:CL_RecRule) (b:CL_RecRule). CL_RecRule_beqP a b ==> a = b
Proof
  simp [CL_RecRule_beqP_def, CL_RecRule_component_equality] >>
  metis_tac [CL_RecRuleFire_eq_of_beqP]
QED

(* Lean: ConLeche.ConstantInfo.eq_of_beqP  Kernel_Canon.lean:349 *)
Theorem CL_ConstantInfo_eq_of_beqP:
  !(a:CL_ConstantInfo) (b:CL_ConstantInfo). CL_ConstantInfo_beqP a b ==> a = b
Proof
  rpt gen_tac >> Cases_on `a` >> Cases_on `b` >>
  simp [CL_ConstantInfo_beqP_def] >>
  metis_tac [CL_ConstantVal_eq_of_beqP,
    MATCH_MP (ISPEC ``CL_RecRule_beqP`` CL_eq_of_listBeqBy) CL_RecRule_eq_of_beqP]
QED
