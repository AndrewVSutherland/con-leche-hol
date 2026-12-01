Theory CL3_Model_Inductives_NestPosAcc_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity CLT_SetTheory_Core CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_Kernel_Env CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote
  CL_SetModel_Ops_2 CLT_SetModel_Ops CL_Semantics_Interp_1 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2
  CL3_Semantics_Inductives_HoleAcc_3 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_NestPosAcc_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.AccConcl  Model_Inductives_NestPosAcc.lean:321 *)
Definition CL_Model_AccConcl_def:
  (CL_Model_AccConcl : 'V CL_SetTheory_ops -> num -> CL_NestCtx -> CL_NestHole list -> num -> CL_Expr -> CL_Expr -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (dep:num)
    (e:CL_Expr)
    (nff:CL_Expr)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (ea:CL_Term_Term) <=>
    (w <> 0 ==> CL_Semantics_PtOn L R ea) /\
    (?(A:(num -> 'V) -> 'V).
       CL_Semantics_AccOn L w (CL_Model_HoleQ ctx prog dep) R A ea /\
       CL_Semantics_SizeOn L w R A /\
       CL_Semantics_InvOn (CL_Model_MentP ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) dep nff) A) /\
    CL_Model_OutMent dep e nff
End

(* Lean: ConLeche.Model.OutOk  Model_Inductives_NestPosAcc.lean:330 *)
Definition CL_Model_OutOk_def:
  (CL_Model_OutOk : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> CL_NestHole list -> num -> CL_Term_Term list -> CL_NestFieldKind -> CL_Expr -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (dep:num)
    (Deltaa:CL_Term_Term list)
    (k:CL_NestFieldKind)
    (nff:CL_Expr)
    (ea:CL_Term_Term) <=>
    CL_Expr_looseBVarsBounded 0 nff /\
    CL_Expr_WScoped dep nff /\
    (k = CL_NestFieldKind_ordinary ==>
     ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) nff) /\
    (?(na:CL_Term_Term).
       CL_Verify_denote m env phi dep nff = SOME na /\
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_interp L rho na = CL_Semantics_interp L rho ea))
End

(* Lean: ConLeche.Model.OutOk.congr_read  Model_Inductives_NestPosAcc.lean:343 *)
Theorem CL_Model_OutOk_congr_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ctx:CL_NestCtx) (prog:CL_NestHole list) (dep:num) (Deltaa:CL_Term_Term list) (k:CL_NestFieldKind) (nff:CL_Expr) (ea:CL_Term_Term) (ea':CL_Term_Term).
          CL_Model_OutOk L env m phi ctx prog dep Deltaa k nff ea ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea') ==>
          CL_Model_OutOk L env m phi ctx prog dep Deltaa k nff ea'))
Proof
  rw [CL_Model_OutOk_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.interp_pi_congr_body  Model_Inductives_NestPosAcc.lean:351 *)
Theorem CL_Model_interp_pi_congr_body:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:CL_Term_Term) (B:CL_Term_Term) (B':CL_Term_Term) (rho:num -> 'V).
       (!(x:'V).
          L.Mem x (CL_Semantics_interp L rho A) ==>
          CL_Semantics_interp L (CL_Semantics_cons x rho) B =
            CL_Semantics_interp L (CL_Semantics_cons x rho) B') ==>
       CL_Semantics_interp L rho (CL_Term_Term_pi A B) = CL_Semantics_interp L rho (CL_Term_Term_pi A B'))
Proof
  rw [CL_Semantics_interp_pi] >> irule CL_SetModel_piV_congr >> simp []
QED

(* Lean: ConLeche.Model.PiAccThen  Model_Inductives_NestPosAcc.lean:360 *)
Definition CL_Model_PiAccThen_def:
  ((CL_Model_PiAccThen : 'V CL_SetTheory_ops -> num -> CL_NestCtx -> CL_NestHole list -> (((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) -> num -> num -> CL_Expr list -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (ctx:CL_NestCtx)
     (prog:CL_NestHole list)
     (Q:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     0
     _
     _
     (R:(num -> 'V) -> (num -> 'V) -> bool)
     (r:CL_Term_Term) <=>
     Q R r) /\
  ((CL_Model_PiAccThen : 'V CL_SetTheory_ops -> num -> CL_NestCtx -> CL_NestHole list -> (((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) -> num -> num -> CL_Expr list -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (ctx:CL_NestCtx)
     (prog:CL_NestHole list)
     (Q:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (SUC (n:num))
     (d:num)
     ((nd:CL_Expr) :: (nds:CL_Expr list))
     (R:(num -> 'V) -> (num -> 'V) -> bool)
     (CL_Term_Term_pi A B) <=>
     (?(Af:(num -> 'V) -> 'V).
        CL_Semantics_AccOn L w (CL_Model_HoleQ ctx prog d) R Af A /\
        CL_Semantics_SizeOn L w R Af /\
        CL_Semantics_InvOn (CL_Model_MentP ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) d nd) Af) /\
     CL_Model_PiAccThen L w ctx prog Q n (d + 1) nds (CL_Semantics_FrameRel_underBoth L R A) B) /\
  ((CL_Model_PiAccThen : 'V CL_SetTheory_ops -> num -> CL_NestCtx -> CL_NestHole list -> (((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) -> num -> num -> CL_Expr list -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (ctx:CL_NestCtx)
     (prog:CL_NestHole list)
     (Q:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (SUC _)
     _
     _
     _
     _ <=>
     F)
End

(* Lean: ConLeche.Model.OutTele  Model_Inductives_NestPosAcc.lean:374 *)
Definition CL_Model_OutTele_def:
  ((CL_Model_OutTele : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> CL_NestHole list -> CL_NestFieldKind list -> CL_Expr list -> num -> CL_Term_Term list -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (prog:CL_NestHole list)
     []
     []
     _
     _
     _ <=>
     T) /\
  ((CL_Model_OutTele : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> CL_NestHole list -> CL_NestFieldKind list -> CL_Expr list -> num -> CL_Term_Term list -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (prog:CL_NestHole list)
     ((k:CL_NestFieldKind) :: (ks:CL_NestFieldKind list))
     ((nd:CL_Expr) :: (nds:CL_Expr list))
     (d:num)
     (Delta:CL_Term_Term list)
     (CL_Term_Term_pi A B) <=>
     CL_Model_OutOk L env m phi ctx prog d Delta k nd A /\
     CL_Model_OutTele L env m phi ctx prog ks nds (d + 1) (A :: Delta) B) /\
  ((CL_Model_OutTele : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> CL_NestHole list -> CL_NestFieldKind list -> CL_Expr list -> num -> CL_Term_Term list -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (prog:CL_NestHole list)
     _
     _
     _
     _
     _ <=>
     F)
End

(* Lean: ConLeche.Model.PiAccThen.mono  Model_Inductives_NestPosAcc.lean:384 *)
Theorem CL_Model_PiAccThen_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (Q:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) (Q':((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool).
       (!(R:(num -> 'V) -> (num -> 'V) -> bool) (r:CL_Term_Term). Q R r ==> Q' R r) ==>
       (!(n:num) (d:num) (nds:CL_Expr list) (R:(num -> 'V) -> (num -> 'V) -> bool) (r:CL_Term_Term).
          CL_Model_PiAccThen L w ctx prog Q n d nds R r ==> CL_Model_PiAccThen L w ctx prog Q' n d nds R r))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on `n` >- simp [CL_Model_PiAccThen_def] >>
  rpt gen_tac >> Cases_on `nds` >> Cases_on `r` >>
  simp [CL_Model_PiAccThen_def] >> strip_tac >> simp []
QED
