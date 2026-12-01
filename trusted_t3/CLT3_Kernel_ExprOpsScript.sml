Theory CLT3_Kernel_ExprOps
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Basis_Names CLT3_Kernel_Expr CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.fvarRangeGo  ConLeche/Kernel/ExprOps.lean:182-207 *)
Definition CL_Expr_fvarRangeGo_def:
  CL_Expr_fvarRangeGo memo e =
    case FLOOKUP memo e of
      SOME r => (r, memo)
    | NONE =>
          (let (r, memo1) = (case e of
                    CL_Expr_fvar idx _ => (idx + 1, memo)
                  | CL_Expr_bvar _ => (0, memo)
                  | CL_Expr_sort _ => (0, memo)
                  | CL_Expr_const _ _ => (0, memo)
                  | CL_Expr_lit _ => (0, memo)
                  | CL_Expr_app f a =>
                        (let (rf, memo1) = CL_Expr_fvarRangeGo memo f in
                         let (ra, memo2) = CL_Expr_fvarRangeGo memo1 a in (MAX rf ra, memo2))
                  | CL_Expr_lam ty body =>
                        (let (rt, memo1) = CL_Expr_fvarRangeGo memo ty in
                         let (rb, memo2) = CL_Expr_fvarRangeGo memo1 body in (MAX rt rb, memo2))
                  | CL_Expr_forallE ty body =>
                        (let (rt, memo1) = CL_Expr_fvarRangeGo memo ty in
                         let (rb, memo2) = CL_Expr_fvarRangeGo memo1 body in (MAX rt rb, memo2))
                  | CL_Expr_letE ty vall body =>
                        (let (rt, memo1) = CL_Expr_fvarRangeGo memo ty in
                         let (rv, memo2) = CL_Expr_fvarRangeGo memo1 vall in
                         let (rb, memo3) = CL_Expr_fvarRangeGo memo2 body in (MAX (MAX rt rv) rb, memo3))
                  | CL_Expr_proj _ _ sub => CL_Expr_fvarRangeGo memo sub) in
           (r, memo1 |+ (e, r)))
End

(* Lean: ConLeche.Expr.fvarRangeMemo  ConLeche/Kernel/ExprOps.lean:209-210 *)
Definition CL_Expr_fvarRangeMemo_def:
  CL_Expr_fvarRangeMemo e = FST (CL_Expr_fvarRangeGo FEMPTY e)
End

(* Lean: ConLeche.Expr.fvarB  ConLeche/Kernel/ExprOps.lean:219-224 *)
Definition CL_Expr_fvarB_def:
  CL_Expr_fvarB e = let r = CL_Expr_fvarBRaw e in if r = CL_satRange then CL_Expr_fvarRangeMemo e else r
End

(* Lean: ConLeche.Expr.fvarTypeD  ConLeche/Kernel/ExprOps.lean:911-916 *)
Definition CL_Expr_fvarTypeD_def:
  CL_Expr_fvarTypeD (CL_Expr_fvar _ ty) = ty /\
  CL_Expr_fvarTypeD e = e
End

(* Lean: ConLeche.Expr.instantiateLift  ConLeche/Kernel/ExprOps.lean:941-961 *)
Definition CL_Expr_instantiateLift_def:
  CL_Expr_instantiateLift (CL_Expr_bvar j) vs d =
    (if j < d then
       CL_Expr_bvar j
     else if j - d < LENGTH vs then
       CL_Expr_liftLooseBVars d 0 (EL (j - d) vs)
     else
       CL_Expr_bvar (j - LENGTH vs)) /\
  CL_Expr_instantiateLift (CL_Expr_fvar idx ty) vs d = CL_Expr_fvar idx ty /\
  CL_Expr_instantiateLift (CL_Expr_sort u) vs d = CL_Expr_sort u /\
  CL_Expr_instantiateLift (CL_Expr_const n us) vs d = CL_Expr_const n us /\
  CL_Expr_instantiateLift (CL_Expr_app f a) vs d =
    CL_Expr_app (CL_Expr_instantiateLift f vs d) (CL_Expr_instantiateLift a vs d) /\
  CL_Expr_instantiateLift (CL_Expr_lam ty body) vs d =
    CL_Expr_lam (CL_Expr_instantiateLift ty vs d) (CL_Expr_instantiateLift body vs (d + 1)) /\
  CL_Expr_instantiateLift (CL_Expr_forallE ty body) vs d =
    CL_Expr_forallE (CL_Expr_instantiateLift ty vs d) (CL_Expr_instantiateLift body vs (d + 1)) /\
  CL_Expr_instantiateLift (CL_Expr_letE ty vall body) vs d =
    CL_Expr_letE (CL_Expr_instantiateLift ty vs d) (CL_Expr_instantiateLift vall vs d)
      (CL_Expr_instantiateLift body vs (d + 1)) /\
  CL_Expr_instantiateLift (CL_Expr_lit l) vs d = CL_Expr_lit l /\
  CL_Expr_instantiateLift (CL_Expr_proj s i e) vs d = CL_Expr_proj s i (CL_Expr_instantiateLift e vs d)
End

(* Lean: ConLeche.Expr.dropVars  ConLeche/Kernel/ExprOps.lean:1171-1174 *)
Definition CL_Expr_dropVars_def:
  CL_Expr_dropVars 0 e = e /\
  CL_Expr_dropVars (SUC n) e = CL_Expr_dropVars n (CL_Expr_instantiate1 e (CL_Expr_sort CL_Level_zero) 0)
End

(* Lean: ConLeche.Expr.mentionsAnyConst  ConLeche/Kernel/ExprOps.lean:1155-1169 *)
Definition CL_Expr_mentionsAnyConst_def:
  (CL_Expr_mentionsAnyConst names (CL_Expr_bvar _) <=> F) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_sort _) <=> F) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_lit _) <=> F) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_const n _) <=> MEM n names) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_fvar _ ty) <=> CL_Expr_mentionsAnyConst names ty) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_app f a) <=>
     CL_Expr_mentionsAnyConst names f \/ CL_Expr_mentionsAnyConst names a) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_lam ty b) <=>
     CL_Expr_mentionsAnyConst names ty \/ CL_Expr_mentionsAnyConst names b) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_forallE ty b) <=>
     CL_Expr_mentionsAnyConst names ty \/ CL_Expr_mentionsAnyConst names b) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_letE ty v b) <=>
     (CL_Expr_mentionsAnyConst names ty \/ CL_Expr_mentionsAnyConst names v) \/
     CL_Expr_mentionsAnyConst names b) /\
  (CL_Expr_mentionsAnyConst names (CL_Expr_proj s _ e) <=> MEM s names \/ CL_Expr_mentionsAnyConst names e)
End

(* Lean: ConLeche.usesSorry  ConLeche/Kernel/ExprOps.lean:1180-1181 *)
Definition CL_usesSorry_def:
  CL_usesSorry v <=> CL_Expr_mentionsAnyConst [CL_sorryAxName] v
End
