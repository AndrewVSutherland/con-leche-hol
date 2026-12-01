Theory CL3_Verify_EnvPreds_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis_Quot CLT3_Kernel_Env
  CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq CLT_Kernel_Basis_False CLT_Kernel_Basis_Nat CLT_Kernel_Env
  CLT_Kernel_Name CLT_Verify_EnvPreds CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Basis_Names
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.u1N  Verify_EnvPreds.lean:28 *)
Definition CL_u1N_def:
  (CL_u1N : CL_Name) = CL_Name_str CL_Name_anonymous (CL_Str "u_1")
End

(* Lean: ConLeche.RecCtorsStored.empty  Verify_EnvPreds.lean:41 *)
Theorem CL_RecCtorsStored_empty:
  CL_RecCtorsStored CL_Env_empty
Proof
  simp [CL_RecCtorsStored_def, CL_Env_findQ_def, CL_Env_empty_def, FIND_thm]
QED

(* Lean: ConLeche.TableHead.mono  Verify_EnvPreds.lean:89 *)
Theorem CL_TableHead_mono:
  !(env:CL_Env) (env':CL_Env) (tbl:CL_ProjTable).
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       CL_Env_findQ env n = SOME ci ==>
       CL_Env_findQ env' n = SOME ci) ==>
    CL_TableHead env tbl ==>
    CL_TableHead env' tbl
Proof
  rpt gen_tac >> disch_tac >> PURE_REWRITE_TAC [CL_TableHead_def] >>
  strip_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qexistsl_tac [`cvT`, `caps`] >> simp [] >>
      first_x_assum irule >> simp [])
  >- (qexistsl_tac [`cvC`, `TT`] >> simp [] >>
      first_x_assum irule >> simp [])
QED

(* Lean: ConLeche.ProjOkT.empty  Verify_EnvPreds.lean:110 *)
Theorem CL_ProjOkT_empty:
  CL_ProjOkT CL_Env_empty
Proof
  simp [CL_ProjOkT_def, CL_Env_findTableQ_def, CL_Env_findQ_def,
        CL_Env_empty_def, FIND_thm]
QED

(* Lean: ConLeche.BasisKind.installed  Verify_EnvPreds.lean:144 *)
Definition CL_BasisKind_installed_def:
  (CL_BasisKind_installed : CL_BasisKind -> CL_ConstantInfo list) CL_BasisKind_eqK =
    [CL_eqI; CL_eqReflA; CL_eqRecA] /\
  (CL_BasisKind_installed : CL_BasisKind -> CL_ConstantInfo list) CL_BasisKind_natK =
    [CL_natI; CL_natZeroA; CL_natSuccA; CL_natRecA] /\
  (CL_BasisKind_installed : CL_BasisKind -> CL_ConstantInfo list) CL_BasisKind_emptyK =
    [CL_emptyI; CL_emptyRecA] /\
  (CL_BasisKind_installed : CL_BasisKind -> CL_ConstantInfo list) CL_BasisKind_falseK =
    [CL_falseI; CL_falseRecA] /\
  (CL_BasisKind_installed : CL_BasisKind -> CL_ConstantInfo list) CL_BasisKind_quotK = CL_quotBasis
End
