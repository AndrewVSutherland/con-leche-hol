Theory CL3_Verify_Inductives_PosDerivFun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT3_Kernel_CheckerBase CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CLT3_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PosJ.Fun  Verify_Inductives_PosDerivFun.lean:25 *)
Definition CL_PosJ_Fun_def:
  ((CL_PosJ_Fun : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_PosJ -> bool)
     (ops:CL_CheckerOps_CheckM)
     (env:CL_Env)
     (ctx:CL_NestCtx)
     (CL_PosJ_field prog dep kb e k nff) <=>
     (!(k':CL_NestFieldKind) (nf':CL_Expr) (ts':CL_PosTree list).
        CL_PosD ops env ctx (CL_PosJ_field prog dep kb e k' nf') ts' ==> k = k' /\ nff = nf')) /\
  ((CL_PosJ_Fun : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_PosJ -> bool)
     (ops:CL_CheckerOps_CheckM)
     (env:CL_Env)
     (ctx:CL_NestCtx)
     (CL_PosJ_tele prog base nF j cur ks nds res) <=>
     (!(ks':CL_NestFieldKind list) (nds':CL_Expr list) (res':CL_Expr) (ts':CL_PosTree list).
        CL_PosD ops env ctx (CL_PosJ_tele prog base nF j cur ks' nds' res') ts' ==>
        ks = ks' /\ nds = nds' /\ res = res')) /\
  ((CL_PosJ_Fun : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_PosJ -> bool)
     (ops:CL_CheckerOps_CheckM)
     (env:CL_Env)
     (ctx:CL_NestCtx)
     _ <=>
     T)
End

(* Lean: ConLeche.ok_inj  Verify_Inductives_PosDerivFun.lean:35 *)
Theorem CL_ok_inj:
  !(a:'alpha) (b:'alpha). CL_Except_ok a = CL_Except_ok b ==> a = b
Proof
  simp [CL_Except_11]
QED
