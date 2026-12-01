Theory CLT3_Kernel_Canon
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ConstantVal.beqP  ConLeche/Kernel/Canon.lean:305-307 *)
Definition CL_ConstantVal_beqP_def:
  CL_ConstantVal_beqP (a:CL_ConstantVal) (b:CL_ConstantVal) <=>
    (a.name = b.name /\ a.levelParams = b.levelParams) /\ a.type = b.type
End

(* Lean: ConLeche.listBeqBy  ConLeche/Kernel/Canon.lean:291-295 *)
Definition CL_listBeqBy_def:
  ((CL_listBeqBy : ('alpha -> 'alpha -> bool) -> 'alpha list -> 'alpha list -> bool) f [] [] <=> T) /\
  ((CL_listBeqBy : ('alpha -> 'alpha -> bool) -> 'alpha list -> 'alpha list -> bool) f (a :: ass) (b :: bs) <=>
     f a b /\ CL_listBeqBy f ass bs) /\
  ((CL_listBeqBy : ('alpha -> 'alpha -> bool) -> 'alpha list -> 'alpha list -> bool) f _ _ <=> F)
End

(* Lean: ConLeche.RecRuleFire.beqP  ConLeche/Kernel/Canon.lean:316-321 *)
Definition CL_RecRuleFire_beqP_def:
  (CL_RecRuleFire_beqP CL_RecRuleFire_plain CL_RecRuleFire_plain <=> T) /\
  (CL_RecRuleFire_beqP (CL_RecRuleFire_nested l p) (CL_RecRuleFire_nested l' p') <=> l = l' /\ p = p') /\
  (CL_RecRuleFire_beqP (CL_RecRuleFire_levels l) (CL_RecRuleFire_levels l') <=> l = l') /\
  (CL_RecRuleFire_beqP _ _ <=> F)
End

(* Lean: ConLeche.RecRule.beqP  ConLeche/Kernel/Canon.lean:326-328 *)
Definition CL_RecRule_beqP_def:
  CL_RecRule_beqP (a:CL_RecRule) (b:CL_RecRule) <=>
    ((a.ctor = b.ctor /\ a.nfields = b.nfields) /\ CL_RecRuleFire_beqP a.fire b.fire) /\ a.rhs = b.rhs
End

(* Lean: ConLeche.ConstantInfo.beqP  ConLeche/Kernel/Canon.lean:337-347 *)
Definition CL_ConstantInfo_beqP_def:
  (CL_ConstantInfo_beqP (CL_ConstantInfo_axiomInfo v) (CL_ConstantInfo_axiomInfo v') <=>
     CL_ConstantVal_beqP v v') /\
  (CL_ConstantInfo_beqP (CL_ConstantInfo_defnInfo v e h) (CL_ConstantInfo_defnInfo v' e' h') <=>
     (CL_ConstantVal_beqP v v' /\ e = e') /\ h = h') /\
  (CL_ConstantInfo_beqP (CL_ConstantInfo_thmInfo v) (CL_ConstantInfo_thmInfo v') <=>
     CL_ConstantVal_beqP v v') /\
  (CL_ConstantInfo_beqP (CL_ConstantInfo_indInfo v c) (CL_ConstantInfo_indInfo v' c') <=>
     CL_ConstantVal_beqP v v' /\ c = c') /\
  (CL_ConstantInfo_beqP (CL_ConstantInfo_ctorInfo v a b TT) (CL_ConstantInfo_ctorInfo v' a' b' T') <=>
     ((CL_ConstantVal_beqP v v' /\ a = a') /\ b = b') /\ TT = T') /\
  (CL_ConstantInfo_beqP (CL_ConstantInfo_recInfo v a b isK rs) (CL_ConstantInfo_recInfo v' a' b' isK' rs') <=>
     (((CL_ConstantVal_beqP v v' /\ a = a') /\ b = b') /\ (isK <=> isK')) /\
     CL_listBeqBy CL_RecRule_beqP rs rs') /\
  (CL_ConstantInfo_beqP _ _ <=> F)
End

(* Lean: ConLeche.canonLevel  ConLeche/Kernel/Canon.lean:28-35 *)
Definition CL_canonLevel_def:
  CL_canonLevel m CL_Level_zero = CL_Level_zero /\
  CL_canonLevel m (CL_Level_succ u) = CL_Level_succ (CL_canonLevel m u) /\
  CL_canonLevel m (CL_Level_max u v) = CL_Level_max (CL_canonLevel m u) (CL_canonLevel m v) /\
  CL_canonLevel m (CL_Level_imax u v) = CL_Level_imax (CL_canonLevel m u) (CL_canonLevel m v) /\
  CL_canonLevel m (CL_Level_param n) = CL_Level_param (m n)
End

(* Lean: ConLeche.canonExpr  ConLeche/Kernel/Canon.lean:37-55 *)
Definition CL_canonExpr_def:
  CL_canonExpr m (CL_Expr_bvar i) = CL_Expr_bvar i /\
  CL_canonExpr m (CL_Expr_fvar idx ty) = CL_Expr_fvar idx (CL_canonExpr m ty) /\
  CL_canonExpr m (CL_Expr_sort u) = CL_Expr_sort (CL_canonLevel m u) /\
  CL_canonExpr m (CL_Expr_const n us) = CL_Expr_const n (MAP (CL_canonLevel m) us) /\
  CL_canonExpr m (CL_Expr_app f a) = CL_Expr_app (CL_canonExpr m f) (CL_canonExpr m a) /\
  CL_canonExpr m (CL_Expr_lam ty b) = CL_Expr_lam (CL_canonExpr m ty) (CL_canonExpr m b) /\
  CL_canonExpr m (CL_Expr_forallE ty b) = CL_Expr_forallE (CL_canonExpr m ty) (CL_canonExpr m b) /\
  CL_canonExpr m (CL_Expr_letE ty v b) =
    CL_Expr_letE (CL_canonExpr m ty) (CL_canonExpr m v) (CL_canonExpr m b) /\
  CL_canonExpr m (CL_Expr_lit l) = CL_Expr_lit l /\
  CL_canonExpr m (CL_Expr_proj s i e) = CL_Expr_proj s i (CL_canonExpr m e)
End

(* Lean: ConLeche.canonNameMap  ConLeche/Kernel/Canon.lean:57-63 *)
Definition CL_canonNameMap_def:
  CL_canonNameMap ps n =
    case CL_List_findIdxQ (\p. p = n) ps of SOME i => CL_Name_num CL_Name_anonymous i | NONE => n
End

(* Lean: ConLeche.ConstantVal.canon  ConLeche/Kernel/Canon.lean:65-70 *)
Definition CL_ConstantVal_canon_def:
  CL_ConstantVal_canon (cv:CL_ConstantVal) =
    (<| name := cv.name ; levelParams := MAP (\x. CL_Name_num CL_Name_anonymous x) (COUNT_LIST (LENGTH cv.levelParams)) ; type := CL_canonExpr (CL_canonNameMap cv.levelParams) cv.type |> : CL_ConstantVal)
End

(* Lean: ConLeche.ConstantInfo.canon  ConLeche/Kernel/Canon.lean:72-84 *)
Definition CL_ConstantInfo_canon_def:
  CL_ConstantInfo_canon ci =
    let ps = (CL_ConstantInfo_toConstantVal ci).levelParams in
    let m = CL_canonNameMap ps in
    let cv = CL_ConstantVal_canon (CL_ConstantInfo_toConstantVal ci) in
    case ci of
      CL_ConstantInfo_axiomInfo _ => CL_ConstantInfo_axiomInfo cv
    | CL_ConstantInfo_defnInfo _ v hint => CL_ConstantInfo_defnInfo cv (CL_canonExpr m v) hint
    | CL_ConstantInfo_thmInfo _ => CL_ConstantInfo_thmInfo cv
    | CL_ConstantInfo_indInfo _ _ =>
          CL_ConstantInfo_indInfo cv
            (<| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |> : CL_IndCaps)
    | CL_ConstantInfo_ctorInfo _ nP nF TT => CL_ConstantInfo_ctorInfo cv nP nF TT
    | CL_ConstantInfo_recInfo _ mI rP isK rules =>
          CL_ConstantInfo_recInfo cv mI rP isK
            (MAP
               (\(r:CL_RecRule).
                  (<| ctor := r.ctor ; nfields := r.nfields ; fire := r.fire ; rhs := CL_canonExpr m r.rhs |> : CL_RecRule))
               rules)
End

(* Lean: ConLeche.canonEqList  ConLeche/Kernel/Canon.lean:259-262 *)
Definition CL_canonEqList_def:
  CL_canonEqList xs ys <=> MAP CL_ConstantInfo_canon xs = MAP CL_ConstantInfo_canon ys
End
