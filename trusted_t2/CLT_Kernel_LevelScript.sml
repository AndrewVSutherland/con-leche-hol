Theory CLT_Kernel_Level
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_PropWhen
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Level.defaultFuel  ConLeche/Kernel/Level.lean:139-142 *)
Definition CL_Level_defaultFuel_def:
  CL_Level_defaultFuel = 10000
End

(* Lean: ConLeche.Level.isNeverZero  ConLeche/Kernel/Level.lean:51-60 *)
Definition CL_Level_isNeverZero_def:
  (CL_Level_isNeverZero CL_Level_zero <=> F) /\
  (CL_Level_isNeverZero (CL_Level_param _) <=> F) /\
  (CL_Level_isNeverZero (CL_Level_succ _) <=> T) /\
  (CL_Level_isNeverZero (CL_Level_max l r) <=> CL_Level_isNeverZero l \/ CL_Level_isNeverZero r) /\
  (CL_Level_isNeverZero (CL_Level_imax _ r) <=> CL_Level_isNeverZero r)
End

(* Lean: ConLeche.Level.combining  ConLeche/Kernel/Level.lean:62-67 *)
Definition CL_Level_combining_def:
  CL_Level_combining CL_Level_zero r = r /\
  CL_Level_combining l CL_Level_zero = l /\
  CL_Level_combining (CL_Level_succ l) (CL_Level_succ r) = CL_Level_succ (CL_Level_combining l r) /\
  CL_Level_combining l r = CL_Level_max l r
End

(* Lean: ConLeche.Level.subst.go  ConLeche/Kernel/Level.lean:40-42 *)
Definition CL_Level_subst_go_def:
  CL_Level_subst_go (k :: ks) (v :: vs) n = (if k = n then v else CL_Level_subst_go ks vs n) /\
  CL_Level_subst_go _ _ n = CL_Level_param n
End

(* Lean: ConLeche.Level.subst  ConLeche/Kernel/Level.lean:31-42 *)
Definition CL_Level_subst_def:
  CL_Level_subst ks vs CL_Level_zero = CL_Level_zero /\
  CL_Level_subst ks vs (CL_Level_succ l) = CL_Level_succ (CL_Level_subst ks vs l) /\
  CL_Level_subst ks vs (CL_Level_max l r) = CL_Level_max (CL_Level_subst ks vs l) (CL_Level_subst ks vs r) /\
  CL_Level_subst ks vs (CL_Level_imax l r) = CL_Level_imax (CL_Level_subst ks vs l) (CL_Level_subst ks vs r) /\
  CL_Level_subst ks vs (CL_Level_param n) = CL_Level_subst_go ks vs n
End

(* Lean: ConLeche.Level.simplify  ConLeche/Kernel/Level.lean:69-82 *)
Definition CL_Level_simplify_def:
  CL_Level_simplify CL_Level_zero = CL_Level_zero /\
  CL_Level_simplify (CL_Level_param n) = CL_Level_param n /\
  CL_Level_simplify (CL_Level_succ l) = CL_Level_succ (CL_Level_simplify l) /\
  CL_Level_simplify (CL_Level_max l r) = CL_Level_combining (CL_Level_simplify l) (CL_Level_simplify r) /\
  CL_Level_simplify (CL_Level_imax l r) =
    (let ls = CL_Level_simplify l in
     let rs = CL_Level_simplify r in
     if ls = CL_Level_zero \/ ls = CL_Level_succ CL_Level_zero then
       rs
     else
       case rs of
         CL_Level_zero => CL_Level_zero
       | CL_Level_succ _ => CL_Level_combining ls rs
       | _ => CL_Level_imax ls rs)
End

(* Lean: ConLeche.Level.leqCore  ConLeche/Kernel/Level.lean:86-93 ; ConLeche.Level.rest  ConLeche/Kernel/Level.lean:95-113 ; ConLeche.Level.imaxRules  ConLeche/Kernel/Level.lean:115-125 ; ConLeche.Level.byCases  ConLeche/Kernel/Level.lean:127-135 *)
Definition CL_Level_leqCore_def:
  CL_Level_leqCore 0 l r (diff:int) = NONE /\
  CL_Level_leqCore (SUC fuel) l r (diff:int) =
    (if l = CL_Level_zero /\ diff >= 0 then
       SOME T
     else if r = CL_Level_zero /\ diff < 0 then
       SOME F
     else
       CL_Level_rest fuel l r diff) /\
  CL_Level_rest fuel (CL_Level_param a) (CL_Level_param x) (diff:int) = SOME (a = x /\ diff >= 0) /\
  CL_Level_rest fuel (CL_Level_param _) CL_Level_zero (diff:int) = SOME F /\
  CL_Level_rest fuel CL_Level_zero (CL_Level_param _) (diff:int) = SOME (diff >= 0) /\
  CL_Level_rest fuel (CL_Level_succ s) r (diff:int) = CL_Level_leqCore fuel s r (diff - 1) /\
  CL_Level_rest fuel l (CL_Level_succ s) (diff:int) = CL_Level_leqCore fuel l s (diff + 1) /\
  CL_Level_rest fuel (CL_Level_max a b) r (diff:int) =
    (case CL_Level_leqCore fuel a r diff of
       NONE => NONE
     | SOME ok => (if ok then CL_Level_leqCore fuel b r diff else SOME F)) /\
  CL_Level_rest fuel (CL_Level_param n) (CL_Level_max x y) (diff:int) =
    (case CL_Level_leqCore fuel (CL_Level_param n) x diff of
       NONE => NONE
     | SOME ok => (if ok then SOME T else CL_Level_leqCore fuel (CL_Level_param n) y diff)) /\
  CL_Level_rest fuel CL_Level_zero (CL_Level_max x y) (diff:int) =
    (case CL_Level_leqCore fuel CL_Level_zero x diff of
       NONE => NONE
     | SOME ok => (if ok then SOME T else CL_Level_leqCore fuel CL_Level_zero y diff)) /\
  CL_Level_rest fuel l r (diff:int) =
    (case (l, r) of
       (CL_Level_imax a b, CL_Level_imax x y) =>
           (if (a = x /\ b = y) /\ diff >= 0 then SOME T else CL_Level_imaxRules fuel l r diff)
     | (_, _) => CL_Level_imaxRules fuel l r diff) /\
  CL_Level_imaxRules fuel (CL_Level_imax u (CL_Level_param p)) r (diff:int) =
    CL_Level_byCases fuel p (CL_Level_imax u (CL_Level_param p)) r diff /\
  CL_Level_imaxRules fuel l (CL_Level_imax u (CL_Level_param p)) (diff:int) =
    CL_Level_byCases fuel p l (CL_Level_imax u (CL_Level_param p)) diff /\
  CL_Level_imaxRules fuel (CL_Level_imax a (CL_Level_imax x y)) r (diff:int) =
    CL_Level_leqCore fuel (CL_Level_max (CL_Level_imax a y) (CL_Level_imax x y)) r diff /\
  CL_Level_imaxRules fuel (CL_Level_imax a (CL_Level_max x y)) r (diff:int) =
    CL_Level_leqCore fuel (CL_Level_simplify (CL_Level_max (CL_Level_imax a x) (CL_Level_imax a y))) r diff /\
  CL_Level_imaxRules fuel l (CL_Level_imax x (CL_Level_imax j k)) (diff:int) =
    CL_Level_leqCore fuel l (CL_Level_max (CL_Level_imax x k) (CL_Level_imax j k)) diff /\
  CL_Level_imaxRules fuel l (CL_Level_imax x (CL_Level_max j k)) (diff:int) =
    CL_Level_leqCore fuel l (CL_Level_simplify (CL_Level_max (CL_Level_imax x j) (CL_Level_imax x k))) diff /\
  CL_Level_imaxRules fuel _ _ (diff:int) = NONE /\
  CL_Level_byCases fuel p l r (diff:int) =
    (let l0 = CL_Level_simplify (CL_Level_subst [p] [CL_Level_zero] l) in
     let r0 = CL_Level_simplify (CL_Level_subst [p] [CL_Level_zero] r) in
     case CL_Level_leqCore fuel l0 r0 diff of
       NONE => NONE
     | SOME ok =>
           (if ok then
              let ls = CL_Level_simplify (CL_Level_subst [p] [CL_Level_succ (CL_Level_param p)] l) in
              let rs = CL_Level_simplify (CL_Level_subst [p] [CL_Level_succ (CL_Level_param p)] r) in
              CL_Level_leqCore fuel ls rs diff
            else
              SOME F))
Termination
  WF_REL_TAC ‘measure (\x. case x of
      INL (fuel, _, _, _) => 4 * fuel
    | INR (INL (fuel, _, _, _)) => 4 * fuel + 3
    | INR (INR (INL (fuel, _, _, _))) => 4 * fuel + 2
    | INR (INR (INR (fuel, _, _, _, _))) => 4 * fuel + 1)’ >> rw []
End

(* Lean: ConLeche.Level.leq  ConLeche/Kernel/Level.lean:144-146 *)
Definition CL_Level_leq_def:
  CL_Level_leq l r = CL_Level_leqCore CL_Level_defaultFuel (CL_Level_simplify l) (CL_Level_simplify r) 0
End

(* Lean: ConLeche.Level.isEquiv  ConLeche/Kernel/Level.lean:148-167 *)
Definition CL_Level_isEquiv_def:
  CL_Level_isEquiv l r =
    if l = r then
      SOME T
    else if CL_Level_simplify l = CL_Level_simplify r then
      SOME T
    else
      case CL_Level_leq l r of NONE => NONE | SOME ok => (if ok then CL_Level_leq r l else SOME F)
End

(* Lean: ConLeche.Level.isEquivList  ConLeche/Kernel/Level.lean:169-175 *)
Definition CL_Level_isEquivList_def:
  CL_Level_isEquivList [] [] = SOME T /\
  CL_Level_isEquivList (l :: ls) (r :: rs) =
    (case CL_Level_isEquiv l r of
       NONE => NONE
     | SOME ok => (if ok then CL_Level_isEquivList ls rs else SOME F)) /\
  CL_Level_isEquivList _ _ = SOME F
End

(* Lean: ConLeche.Expr.instantiateLevelParams  ConLeche/Kernel/Level.lean:232-247 *)
Definition CL_Expr_instantiateLevelParams_def:
  CL_Expr_instantiateLevelParams ks us (CL_Expr_bvar i) = CL_Expr_bvar i /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_fvar idx ty) =
    CL_Expr_fvar idx (CL_Expr_instantiateLevelParams ks us ty) /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_sort u) = CL_Expr_sort (CL_Level_subst ks us u) /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_const n vs) =
    CL_Expr_const n (MAP (CL_Level_subst ks us) vs) /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_app f a) =
    CL_Expr_app (CL_Expr_instantiateLevelParams ks us f) (CL_Expr_instantiateLevelParams ks us a) /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_lam ty body) =
    CL_Expr_lam (CL_Expr_instantiateLevelParams ks us ty) (CL_Expr_instantiateLevelParams ks us body) /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_forallE ty body) =
    CL_Expr_forallE (CL_Expr_instantiateLevelParams ks us ty) (CL_Expr_instantiateLevelParams ks us body) /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_letE ty vall body) =
    CL_Expr_letE (CL_Expr_instantiateLevelParams ks us ty) (CL_Expr_instantiateLevelParams ks us vall)
      (CL_Expr_instantiateLevelParams ks us body) /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_lit l) = CL_Expr_lit l /\
  CL_Expr_instantiateLevelParams ks us (CL_Expr_proj s i e) =
    CL_Expr_proj s i (CL_Expr_instantiateLevelParams ks us e)
End

(* Lean: ConLeche.Level.eval  ConLeche/Kernel/Level.lean:271-278 *)
Definition CL_Level_eval_def:
  CL_Level_eval phi CL_Level_zero = 0 /\
  CL_Level_eval phi (CL_Level_succ l) = CL_Level_eval phi l + 1 /\
  CL_Level_eval phi (CL_Level_max l r) = MAX (CL_Level_eval phi l) (CL_Level_eval phi r) /\
  CL_Level_eval phi (CL_Level_imax l r) =
    (if CL_Level_eval phi r = 0 then 0 else MAX (CL_Level_eval phi l) (CL_Level_eval phi r)) /\
  CL_Level_eval phi (CL_Level_param n) = phi n
End

(* Lean: ConLeche.Level.allParamsDefined  ConLeche/Kernel/Level.lean:44-49 *)
Definition CL_Level_allParamsDefined_def:
  (CL_Level_allParamsDefined params CL_Level_zero <=> T) /\
  (CL_Level_allParamsDefined params (CL_Level_succ l) <=> CL_Level_allParamsDefined params l) /\
  (CL_Level_allParamsDefined params (CL_Level_max l r) <=>
     CL_Level_allParamsDefined params l /\ CL_Level_allParamsDefined params r) /\
  (CL_Level_allParamsDefined params (CL_Level_imax l r) <=>
     CL_Level_allParamsDefined params l /\ CL_Level_allParamsDefined params r) /\
  (CL_Level_allParamsDefined params (CL_Level_param n) <=> MEM n params)
End

(* Lean: ConLeche.Expr.allLevelParamsDefined  ConLeche/Kernel/Level.lean:249-265 *)
Definition CL_Expr_allLevelParamsDefined_def:
  (CL_Expr_allLevelParamsDefined params (CL_Expr_bvar _) <=> T) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_fvar _ t) <=> CL_Expr_allLevelParamsDefined params t) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_sort u) <=> CL_Level_allParamsDefined params u) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_const _ us) <=>
     EVERY (CL_Level_allParamsDefined params) us) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_app f a) <=>
     CL_Expr_allLevelParamsDefined params f /\ CL_Expr_allLevelParamsDefined params a) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_lam t b) <=>
     CL_Expr_allLevelParamsDefined params t /\ CL_Expr_allLevelParamsDefined params b) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_forallE t b) <=>
     CL_Expr_allLevelParamsDefined params t /\ CL_Expr_allLevelParamsDefined params b) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_letE t v b) <=>
     (CL_Expr_allLevelParamsDefined params t /\ CL_Expr_allLevelParamsDefined params v) /\
     CL_Expr_allLevelParamsDefined params b) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_lit _) <=> T) /\
  (CL_Expr_allLevelParamsDefined params (CL_Expr_proj _ _ e) <=> CL_Expr_allLevelParamsDefined params e)
End

(* Lean: ConLeche.Level.zeronessOf  ConLeche/Kernel/Level.lean:187-197 *)
Definition CL_Level_zeronessOf_def:
  CL_Level_zeronessOf CL_Level_zero = CL_PropWhen_ifAllZero [] /\
  CL_Level_zeronessOf (CL_Level_succ _) = CL_PropWhen_never /\
  CL_Level_zeronessOf (CL_Level_param n) = CL_PropWhen_ifAllZero [n] /\
  CL_Level_zeronessOf (CL_Level_max a b) = CL_PropWhen_inter (CL_Level_zeronessOf a) (CL_Level_zeronessOf b) /\
  CL_Level_zeronessOf (CL_Level_imax _ b) = CL_Level_zeronessOf b
End

(* Lean: ConLeche.Level.isAlwaysZero  ConLeche/Kernel/Level.lean:199-204 *)
Definition CL_Level_isAlwaysZero_def:
  CL_Level_isAlwaysZero s <=> case CL_Level_zeronessOf s of CL_PropWhen_ifAllZero [] => T | _ => F
End

(* Lean: ConLeche.Level.zeroWhereZero  ConLeche/Kernel/Level.lean:206-213 *)
Definition CL_Level_zeroWhereZero_def:
  CL_Level_zeroWhereZero s u <=>
    case (CL_Level_zeronessOf s, CL_Level_zeronessOf u) of
      (CL_PropWhen_never, _) => T
    | (CL_PropWhen_ifAllZero _, CL_PropWhen_never) => F
    | (CL_PropWhen_ifAllZero ps, CL_PropWhen_ifAllZero qs) => EVERY (\x. MEM x ps) qs
End

(* Lean: ConLeche.Level.substPW  ConLeche/Kernel/Level.lean:215-221 *)
Definition CL_Level_substPW_def:
  CL_Level_substPW ks vs pw = CL_PropWhen_bindZ (\n. CL_Level_zeronessOf (CL_Level_subst_go ks vs n)) pw
End
