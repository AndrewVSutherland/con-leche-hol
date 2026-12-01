(* Parser-free statements of T4's consistency theorems (used by verify_top.sml through VT_EXPECT): built constant by constant, each with
   its defining theory named explicitly.  CL_no_False: in a set theory, no stream the checker accepts has a constant whose type is `False`. *)
local
  val V = Type.alpha
  fun ty0 thy n = Type.mk_thy_type {Thy = thy, Tyop = n, Args = []}
  val opsTy = Type.mk_thy_type {Thy = "CLT_SetTheory_Core", Tyop = "CL_SetTheory_ops", Args = [V]}
  val cinfoTy = ty0 "CLT_Kernel_Env" "CL_ConstantInfo"
  val L = mk_var ("L", opsTy)
  val pins = mk_var ("pins", listSyntax.mk_list_type (ty0 "CLT3_Kernel_NatOpPinSet" "CL_NatOpPinSet"))
  val mns = mk_var ("maxNatSize", numSyntax.num)
  val ds = mk_var ("ds", listSyntax.mk_list_type (ty0 "CLT3_Kernel_Env" "CL_Declaration"))
  val c = mk_var ("c", cinfoTy) val x = mk_var ("x", cinfoTy)
  val run = list_mk_comb (EX_C "CLT3_Cached_Decls" "CL_Cached_checkDecls", [EX_C "CLT3_Kernel_Env" "CL_CheckMode_verified", pins, mns, ds])
  val accepted = mk_comb (EX_inst (EX_C "CLT3_Prelude" "CL_Except_isOk") (type_of run --> bool), run)
  val consts = mk_comb (EX_C "CLT3_IsModel" "CL_constantsOf", ds)
  val stream = mk_abs (x, listSyntax.mk_mem (x, consts))
  val setTheory = mk_comb (EX_inst (EX_C "CLT_SetTheory_Core" "CL_SetTheory") (opsTy --> bool), L)
  val levelTy = ty0 "CLT_Kernel_Expr" "CL_Level"
  val falseTy = list_mk_comb (EX_C "CLT_Kernel_Expr" "CL_Expr_const", [EX_C "CLT_Kernel_Basis_Names" "CL_falseName", listSyntax.mk_nil levelTy])
  val hasFalseType = mk_eq (mk_comb (EX_C "CLT4_IsModelBasis" "CL_ConstantInfo_type", c), falseTy)
  val noConst = mk_forall (c, mk_imp (listSyntax.mk_mem (c, consts), mk_imp (hasFalseType, boolSyntax.F)))
  val declaresFalse = mk_comb (EX_C "CLT4_IsModelBasis" "CL_DeclaresFalse", stream)
  fun stmt body = mk_forall (L, mk_imp (setTheory, list_mk_forall ([pins, mns, ds], mk_imp (accepted, body))))
in
val expected = [("CL_no_False_of_declaresFalse", stmt (mk_imp (declaresFalse, noConst))),
                ("CL_no_False", stmt noConst)]
end;
