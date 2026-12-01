Theory CLT3_Cached_Needs
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Install CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.litNeeds  ConLeche/Cached/Needs.lean:24-29 *)
Definition CL_Cached_litNeeds_def:
  CL_Cached_litNeeds (CL_Literal_natVal _) = [CL_natName; CL_natZeroName; CL_natSuccName] /\
  CL_Cached_litNeeds (CL_Literal_strVal _) =
    [CL_natName;
     CL_natZeroName;
     CL_natSuccName;
     CL_stringName;
     CL_stringOfListName;
     CL_listName;
     CL_listNilName;
     CL_listConsName;
     CL_charName;
     CL_charOfNatName]
End

(* Lean: ConLeche.Cached.needsGo  ConLeche/Cached/Needs.lean:42-69 *)
Definition CL_Cached_needsGo_def:
  CL_Cached_needsGo seen acc (CL_Expr_bvar _) = (seen, acc) /\
  CL_Cached_needsGo seen acc (CL_Expr_sort _) = (seen, acc) /\
  CL_Cached_needsGo seen acc (CL_Expr_lit l) = (seen, acc ++ CL_Cached_litNeeds l) /\
  CL_Cached_needsGo seen acc (CL_Expr_const n _) = (seen, SNOC n acc) /\
  CL_Cached_needsGo seen acc e =
    (if e IN FDOM seen then
       (seen, acc)
     else
       let (seen1, acc1) = (case e of
                CL_Expr_fvar _ ty => CL_Cached_needsGo seen acc ty
              | CL_Expr_app f a =>
                    (let (seen1, acc1) = CL_Cached_needsGo seen acc f in CL_Cached_needsGo seen1 acc1 a)
              | CL_Expr_lam ty b =>
                    (let (seen1, acc1) = CL_Cached_needsGo seen acc ty in CL_Cached_needsGo seen1 acc1 b)
              | CL_Expr_forallE ty b =>
                    (let (seen1, acc1) = CL_Cached_needsGo seen acc ty in CL_Cached_needsGo seen1 acc1 b)
              | CL_Expr_letE ty v b =>
                    (let (seen1, acc1) = CL_Cached_needsGo seen acc ty in
                     let (seen2, acc2) = CL_Cached_needsGo seen1 acc1 v in CL_Cached_needsGo seen2 acc2 b)
              | CL_Expr_proj s _ x => CL_Cached_needsGo seen (SNOC s acc) x
              | _ => (seen, acc)) in
       (seen1 |+ (e, ()), acc1))
End

(* Lean: ConLeche.Cached.NeedsSt.expr  ConLeche/Cached/Needs.lean:74-75 *)
Definition CL_Cached_NeedsSt_expr_def:
  CL_Cached_NeedsSt_expr x e = CL_Cached_needsGo (FST x) (SND x) e
End

(* Lean: ConLeche.Cached.NeedsSt.names  ConLeche/Cached/Needs.lean:77-78 *)
Definition CL_Cached_NeedsSt_names_def:
  (CL_Cached_NeedsSt_names : (CL_Expr |-> unit) # CL_Name list -> CL_Name list -> (CL_Expr |-> unit) # CL_Name list)
    x
    ns =
    (FST x, SND x ++ ns)
End

(* Lean: ConLeche.Cached.NeedsSt.rule  ConLeche/Cached/Needs.lean:80-85 *)
Definition CL_Cached_NeedsSt_rule_def:
  CL_Cached_NeedsSt_rule x (r:CL_RecRule) =
    let x1 = CL_Cached_NeedsSt_names (CL_Cached_NeedsSt_expr x r.rhs) [r.ctor] in
    case r.fire of CL_RecRuleFire_nested _ pins => FOLDL CL_Cached_NeedsSt_expr x1 pins | _ => x1
End

(* Lean: ConLeche.Cached.NeedsSt.const  ConLeche/Cached/Needs.lean:87-95 *)
Definition CL_Cached_NeedsSt_const_def:
  CL_Cached_NeedsSt_const x ci =
    let x1 = CL_Cached_NeedsSt_expr x (CL_ConstantInfo_toConstantVal ci).type in
    let x2 = (case ci of
             CL_ConstantInfo_defnInfo _ v _ => CL_Cached_NeedsSt_expr x1 v
           | CL_ConstantInfo_recInfo _ _ _ _ rules => FOLDL CL_Cached_NeedsSt_rule x1 rules
           | CL_ConstantInfo_indInfo _ caps => CL_Cached_NeedsSt_names x1 caps.all
           | _ => x1) in
    CL_Cached_NeedsSt_names x2 (CL_pinFootprint (CL_ConstantInfo_toConstantVal ci).name)
End

(* Lean: ConLeche.Cached.NeedsSt.table  ConLeche/Cached/Needs.lean:97-99 *)
Definition CL_Cached_NeedsSt_table_def:
  CL_Cached_NeedsSt_table x (t:CL_ProjTable) =
    FOLDL CL_Cached_NeedsSt_expr (CL_Cached_NeedsSt_names x [t.structName; t.ctor]) t.bodies
End
