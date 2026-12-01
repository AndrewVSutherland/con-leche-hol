Theory CL3_Verify_InferLeaves_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Leaves_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CL_Verify_Shift_1
  CLT_Kernel_CoreDefs CLT_Verify_Shift CL_Verify_InferLeaves_1 CLT_Kernel_Env
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.instPisAt_fvarLeaves  Verify_InferLeaves.lean:27 *)
Theorem CL_instPisAt_fvarLeaves:
  !(args:CL_Expr list) (ty:CL_Expr) (doms:CL_Expr list) (res:CL_Expr).
    CL_Expr_instPisAt args ty = SOME (doms, res) ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves res) ==>
       MEM l (CL_Expr_fvarLeaves ty) \/ (?(a:CL_Expr). MEM a args /\ MEM l (CL_Expr_fvarLeaves a)))
Proof
  Induct >> simp [CL_Expr_instPisAt_def] >>
  Cases_on `ty` >> simp [CL_Expr_instPisAt_def] >>
  rpt strip_tac >> PairCases_on `z` >> gvs [] >>
  qpat_x_assum `!ty doms res. _` (drule_then (drule_then strip_assume_tac)) >>
  simp [CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  metis_tac [CL_Expr_fvarLeaves_instantiate1]
QED

(* Lean: ConLeche.piResidual_WScoped  Verify_InferLeaves.lean:62 *)
Theorem CL_piResidual_WScoped:
  !(d:num) (ass:CL_Expr list) (t:CL_Expr) (res:CL_Expr).
    CL_piResidual t ass = SOME res ==>
    CL_Expr_WScoped d t ==>
    (!(x:CL_Expr). MEM x ass ==> CL_Expr_WScoped d x) ==>
    CL_Expr_WScoped d res
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_piResidual_def] >>
  Cases_on `t` >>
  simp [CL_piResidual_def, CL_Expr_WScoped_def] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED

(* Lean: ConLeche.litToCtorIfNat_fvarLeaves  Verify_InferLeaves.lean:249 *)
Theorem CL_litToCtorIfNat_fvarLeaves:
  !(env:CL_Env) (e:CL_Expr) (l:num # CL_Expr).
    MEM l (CL_Expr_fvarLeaves (CL_litToCtorIfNat env e)) ==> MEM l (CL_Expr_fvarLeaves e)
Proof
  gen_tac >> Cases_on `e` >> simp [CL_litToCtorIfNat_def] >>
  qmatch_goalsub_rename_tac `CL_Expr_lit ll` >> Cases_on `ll` >>
  rw [CL_litToCtorIfNat_def, CL_natLitToConstructor_fvarLeaves]
QED

(* Lean: ConLeche.litToCtorIfNat_looseBVars  Verify_InferLeaves.lean:265 *)
Theorem CL_litToCtorIfNat_looseBVars:
  !(env:CL_Env) (e:CL_Expr) (k:num).
    CL_Expr_looseBVarsBounded k e ==> CL_Expr_looseBVarsBounded k (CL_litToCtorIfNat env e)
Proof
  gen_tac >> Cases_on `e` >> simp [CL_litToCtorIfNat_def] >>
  qmatch_goalsub_rename_tac `CL_Expr_lit ll` >> Cases_on `ll` >>
  rw [CL_litToCtorIfNat_def, CL_natLitToConstructor_looseBVars]
QED
