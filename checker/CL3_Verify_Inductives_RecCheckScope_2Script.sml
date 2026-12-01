Theory CL3_Verify_Inductives_RecCheckScope_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Rules_Rel CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_Level CL3_Verify_Inductives_RecCheckScope_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.infer_bvarClosed_of_full  Verify_Inductives_RecCheckScope.lean:261 *)
Theorem CL_infer_bvarClosed_of_full:
  !(env:CL_Env) (g:CL_Rules_Grade) (d:num) (e:CL_Expr) (t:CL_Expr).
    CL_Rules_Infer env g d e t ==> g = CL_Rules_Grade_full ==> CL_Expr_looseBVarsBounded 0 e
Proof
  gen_tac >>
  qsuff_tac `
    (!d e t. CL_Rules_Red env d e t ==> T) /\
    (!d a b. CL_Rules_DefEq env d a b ==> T) /\
    (!d a b t. CL_Rules_DefEqExpand env d a b t ==> T) /\
    (!d t. CL_Rules_UnitLike env d t ==> T) /\
    (!d t n. CL_Rules_UnitFields env d t n ==> T) /\
    (!d a b. CL_Rules_DefEqLams env d a b ==> T) /\
    (!g d e t. CL_Rules_Infer env g d e t ==>
       g = CL_Rules_Grade_full ==> CL_Expr_looseBVarsBounded 0 e) /\
    (!d n e s. CL_Rules_FormerSort env d n e s ==> T) /\
    (!k i us b. CL_Rules_IotaCase env k i us b ==> T) /\
    (!k i us b. CL_Rules_IotaCaseS env k i us b ==> T) /\
    (!s rows. CL_Rules_GuardRows env s rows ==> T) /\
    (!entry us. CL_Rules_ProjGuard env entry us ==> T) /\
    (!d t args. CL_Rules_CertsF env d t args ==> T) /\
    (!d xs ys. CL_Rules_DefEqList env d xs ys ==> T)`
  >- simp [] >>
  ho_match_mp_tac CL_Rules_Red_ind >>
  simp [CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >> gvs [] >>
  metis_tac [SIMP_RULE (srw_ss()) []
    (Q.SPECL [`v`, `e`, `0`] CL_looseBVarsBounded_of_instantiate1)]
QED

(* Lean: ConLeche.infer_full_bvarClosed  Verify_Inductives_RecCheckScope.lean:289 *)
Theorem CL_infer_full_bvarClosed:
  !(env:CL_Env) (d:num) (e:CL_Expr) (t:CL_Expr).
    CL_Rules_Infer env CL_Rules_Grade_full d e t ==> CL_Expr_looseBVarsBounded 0 e
Proof
  metis_tac [CL_infer_bvarClosed_of_full]
QED
