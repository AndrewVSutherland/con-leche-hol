Theory CLT_Verify_EnvPreds
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.uN  ConLeche/Verify/EnvPreds.lean:27-27 *)
Definition CL_uN_def:
  CL_uN = CL_Name_str CL_Name_anonymous (CL_Str "u")
End

(* Lean: ConLeche.vN  ConLeche/Verify/EnvPreds.lean:29-29 *)
Definition CL_vN_def:
  CL_vN = CL_Name_str CL_Name_anonymous (CL_Str "v")
End

(* Lean: ConLeche.RecCtorsStored  ConLeche/Verify/EnvPreds.lean:31-39 *)
Definition CL_RecCtorsStored_def:
  CL_RecCtorsStored env <=>
    !n (cv:CL_ConstantVal) mI rP isK (rules:CL_RecRule list).
      CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
      (!(r:CL_RecRule).
         MEM r rules ==>
         (?(cvj:CL_ConstantVal) cnP cnF TT.
            CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)))
End

(* Lean: ConLeche.TableHead  ConLeche/Verify/EnvPreds.lean:68-81 *)
Definition CL_TableHead_def:
  CL_TableHead env (tbl:CL_ProjTable) <=>
    ~MEM tbl.structName CL_reservedBasisNames /\
    ~MEM (CL_Name_str tbl.structName (CL_Str "rec")) CL_reservedBasisNames /\
    ~MEM tbl.ctor CL_reservedBasisNames /\
    (?(cvT:CL_ConstantVal) caps.
       CL_Env_findQ env tbl.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
       cvT.levelParams = tbl.levelParams) /\
    (?(cvC:CL_ConstantVal) TT.
       CL_Env_findQ env tbl.ctor = SOME (CL_ConstantInfo_ctorInfo cvC tbl.numParams tbl.numFields TT) /\
       cvC.levelParams = tbl.levelParams /\
       IS_SOME (CL_Expr_stripPis (tbl.numParams + tbl.numFields) cvC.type))
End

(* Lean: ConLeche.ProjOkT  ConLeche/Verify/EnvPreds.lean:100-108 *)
Definition CL_ProjOkT_def:
  CL_ProjOkT env <=> !TT (tbl:CL_ProjTable). CL_Env_findTableQ env TT = SOME tbl ==> CL_TableHead env tbl
End

(* Lean: ConLeche.eqI  ConLeche/Verify/EnvPreds.lean:126-129 *)
Definition CL_eqI_def:
  CL_eqI =
    CL_ConstantInfo_indInfo (CL_ConstantInfo_toConstantVal CL_eqA)
      <| eta := F ;
         all := [CL_eqName] ;
         nparams := 2 ;
         nIdx := 1 ;
         ctors := [CL_eqReflName] ;
         neverZero := F |>
End

(* Lean: ConLeche.natI  ConLeche/Verify/EnvPreds.lean:131-134 *)
Definition CL_natI_def:
  CL_natI =
    CL_ConstantInfo_indInfo (CL_ConstantInfo_toConstantVal CL_natA)
      <| eta := F ;
         all := [CL_natName] ;
         nparams := 0 ;
         nIdx := 0 ;
         ctors := [CL_natZeroName; CL_natSuccName] ;
         neverZero := T |>
End

(* Lean: ConLeche.emptyI  ConLeche/Verify/EnvPreds.lean:136-138 *)
Definition CL_emptyI_def:
  CL_emptyI =
    CL_ConstantInfo_indInfo (CL_ConstantInfo_toConstantVal CL_emptyA)
      <| eta := F ; all := [CL_emptyName] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := T |>
End

(* Lean: ConLeche.falseI  ConLeche/Verify/EnvPreds.lean:140-142 *)
Definition CL_falseI_def:
  CL_falseI =
    CL_ConstantInfo_indInfo (CL_ConstantInfo_toConstantVal CL_falseA)
      <| eta := F ; all := [CL_falseName] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |>
End

(* Lean: ConLeche.pinnedInfo  ConLeche/Verify/EnvPreds.lean:153-171 *)
Definition CL_pinnedInfo_def:
  CL_pinnedInfo n =
    if n = CL_eqName then
      CL_eqI
    else if n = CL_eqReflName then
      CL_eqReflA
    else if n = CL_Name_str CL_eqName (CL_Str "rec") then
      CL_eqRecA
    else if n = CL_natName then
      CL_natI
    else if n = CL_natZeroName then
      CL_natZeroA
    else if n = CL_natSuccName then
      CL_natSuccA
    else if n = CL_Name_str CL_natName (CL_Str "rec") then
      CL_natRecA
    else if n = CL_emptyName then
      CL_emptyI
    else if n = CL_Name_str CL_emptyName (CL_Str "rec") then
      CL_emptyRecA
    else if n = CL_falseName then
      CL_falseI
    else if n = CL_Name_str CL_falseName (CL_Str "rec") then
      CL_falseRecA
    else if n = CL_quotName then
      CL_quotA
    else if n = CL_quotMkName then
      CL_quotMkA
    else if n = CL_quotLiftName then
      CL_quotLiftA
    else if n = CL_quotIndName then
      CL_quotIndA
    else if n = CL_quotSoundName then
      CL_quotSoundA
    else
      CL_ConstantInfo_axiomInfo <| name := n ; levelParams := [] ; type := CL_Expr_sort CL_Level_zero |>
End
