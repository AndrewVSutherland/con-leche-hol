(* Parser-free statement of T1's primary theorem (used by verify_top.sml through VT_EXPECT): the term is built constant by constant, each
   with its defining theory named explicitly, so no grammar, overload or name resolution is involved.
   Lean: Fragment.model_exists, whitepaper/Fragment/Main.lean:43-50. *)
local
  val V = Type.mk_vartype "'V"
  fun ty0 thy n = Type.mk_thy_type {Thy = thy, Tyop = n, Args = []}
  val libTy = Type.mk_thy_type {Thy = "FragT_Lib", Tyop = "lib", Args = [V]}
  val oracleTy = ty0 "FragT_Level" "oracle"
  val declsTy = listSyntax.mk_list_type (ty0 "FragT_Modular" "Decl")
  val nameTy = listSyntax.mk_list_type (ty0 "string" "char")
  val modelTy = nameTy --> listSyntax.mk_list_type numSyntax.num --> V
  val L = mk_var ("L", libTy) val lo = mk_var ("lo", oracleTy) val ds = mk_var ("ds", declsTy) val M = mk_var ("M", modelTy)
  val indLib = EX_inst (EX_C "FragT_IndLib" "IndLib") (libTy --> bool)
  val isModel = EX_C "FragT_IsModel" "IsModel"
  val consts = mk_comb (EX_C "FragT_Modular" "constantsOf", ds)
  val isModel = EX_inst isModel (libTy --> modelTy --> type_of consts --> bool)
  val hyp = list_mk_conj [mk_comb (indLib, L), mk_comb (EX_C "FragT_Level" "LevelOracle", lo),
                          list_mk_comb (EX_C "FragT_Modular" "Checks", [lo, EX_C "FragT_Env" "Env_empty", ds])]
in
val expected = [("model_exists", list_mk_forall ([L, lo, ds], mk_imp (hyp, mk_exists (M, list_mk_comb (isModel, [L, M, consts])))))]
end;
