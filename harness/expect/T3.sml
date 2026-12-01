(* Parser-free statement of T3's primary theorem (used by verify_top.sml through VT_EXPECT): built constant by constant, each with its
   defining theory named explicitly.  Lean: ConLeche.model_exists, ConLeche/Model/PureChecker.lean:30-39. *)
local
  val V = Type.alpha
  fun ty0 thy n = Type.mk_thy_type {Thy = thy, Tyop = n, Args = []}
  val opsTy = Type.mk_thy_type {Thy = "CLT_SetTheory_Core", Tyop = "CL_SetTheory_ops", Args = [V]}
  val modelTy = ty0 "CLT_Kernel_Name" "CL_Name" --> listSyntax.mk_list_type numSyntax.num --> V
  val cinfoTy = ty0 "CLT_Kernel_Env" "CL_ConstantInfo"
  val L = mk_var ("L", opsTy)
  val pins = mk_var ("pins", listSyntax.mk_list_type (ty0 "CLT3_Kernel_NatOpPinSet" "CL_NatOpPinSet"))
  val mns = mk_var ("maxNatSize", numSyntax.num)
  val ds = mk_var ("ds", listSyntax.mk_list_type (ty0 "CLT3_Kernel_Env" "CL_Declaration"))
  val model = mk_var ("model", modelTy) val x = mk_var ("x", cinfoTy)
  val run = list_mk_comb (EX_C "CLT3_Cached_Decls" "CL_Cached_checkDecls", [EX_C "CLT3_Kernel_Env" "CL_CheckMode_verified", pins, mns, ds])
  val accepted = mk_comb (EX_inst (EX_C "CLT3_Prelude" "CL_Except_isOk") (type_of run --> bool), run)
  val stream = mk_abs (x, listSyntax.mk_mem (x, mk_comb (EX_C "CLT3_IsModel" "CL_constantsOf", ds)))
  val isModel = EX_inst (EX_C "CLT3_IsModel" "CL_IsModel") (opsTy --> modelTy --> (cinfoTy --> bool) --> bool)
  val setTheory = mk_comb (EX_inst (EX_C "CLT_SetTheory_Core" "CL_SetTheory") (opsTy --> bool), L)
in
val expected = [("CL_model_exists",
  mk_forall (L, mk_imp (setTheory, list_mk_forall ([pins, mns, ds],
    mk_imp (accepted, mk_exists (model, list_mk_comb (isModel, [L, model, stream])))))))]
end;
