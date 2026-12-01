Theory CL3_Verify_Inductives_UniformOcc_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT_Kernel_Expr CLT3_Prelude CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem findSomeQ_none_every[local]:
  !f xs. CL_List_findSomeQ f xs = NONE <=> EVERY (\x. f x = NONE) xs
Proof
  gen_tac >> Induct >> simp [CL_List_findSomeQ_def] >>
  gen_tac >> Cases_on `f h` >> simp []
QED

Theorem find_none_every[local]:
  !p xs. FIND p xs = NONE <=> EVERY (\x. ~p x) xs
Proof
  gen_tac >> Induct >> simp [FIND_thm] >> rw []
QED

(* Lean: ConLeche.nestUniform_inv  Verify_Inductives_UniformOcc.lean:23 *)
Theorem CL_nestUniform_inv:
  !(ctx:CL_NestCtx) (ctorss:(CL_ConstantVal # num) list list).
    CL_nestUniform_CheckM ctx ctorss = CL_Except_ok () ==>
    (!(cs:(CL_ConstantVal # num) list).
       MEM cs ctorss ==> (!(c:CL_ConstantVal # num). MEM c cs ==> CL_nestUniformOk ctx (FST c)))
Proof
  rpt gen_tac >>
  simp [CL_nestUniform_CheckM_def] >>
  Cases_on `CL_List_findSomeQ
    (\cs. FIND (\c. ~CL_nestUniformOk ctx (FST c)) cs) ctorss` >>
  fs [findSomeQ_none_every, find_none_every, EVERY_MEM] >> metis_tac []
QED

(* Lean: ConLeche.nestRootCanon_nestOcc_zero  Verify_Inductives_UniformOcc.lean:37 *)
Theorem CL_nestRootCanon_nestOcc_zero:
  !(ctx:CL_NestCtx) (cv:CL_ConstantVal).
    CL_nestUniformOk ctx cv ==>
    (?(A:CL_Expr). CL_nestRootCanon ctx cv = SOME A /\ ~CL_Expr_nestOcc ctx.names 0 0 A)
Proof
  rpt gen_tac >> simp [CL_nestUniformOk_def] >>
  Cases_on `CL_nestRootCanon ctx cv` >> simp []
QED
