Theory CL3_Verify_EnvBound_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_FEnv CL_Kernel_Name_1 CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT_Kernel_Expr
  CLT3_Kernel_CoreDefs CL3_Kernel_FEnv_1 CL3_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.NodupNames  Verify_EnvBound.lean:19 *)
Definition CL_NodupNames_def:
  (CL_NodupNames : CL_Env -> bool) (env:CL_Env) <=>
    ALL_DISTINCT (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) env.consts)
End

(* Lean: ConLeche.FBase.find?_empty  Verify_EnvBound.lean:23 *)
Theorem CL_FBase_findQ_empty:
  !(n:CL_Name).
    CL_FBase_findQ (<| idx := FEMPTY ; tbls := FEMPTY ; below := 0 ; belowRec := 0 |> : CL_FBase) n = NONE
Proof
  simp [CL_FBase_findQ_def, FLOOKUP_EMPTY]
QED

(* Lean: ConLeche.mkIdxGo_getElem?  Verify_EnvBound.lean:30 *)
Theorem CL_mkIdxGo_getElemQ:
  !(n:CL_Name) (l:CL_ConstantInfo list).
    FLOOKUP (CL_mkIdxGo l) n = FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) l
Proof
  gen_tac >> Induct >> simp [CL_mkIdxGo_def, FIND_thm, FLOOKUP_EMPTY, FLOOKUP_UPDATE, EQ_SYM_EQ]
QED

Theorem lookupIn_case_local[local]:
  CL_lookupIn idx base n =
    (case FLOOKUP idx n of SOME ci => SOME ci | NONE => CL_FBase_findQ base n)
Proof
  Cases_on `idx = FEMPTY` >> gvs [CL_lookupIn_def, FLOOKUP_EMPTY]
QED

(* Lean: ConLeche.mkFEnv_find?  Verify_EnvBound.lean:40 *)
Theorem CL_mkFEnv_findQ:
  !(env:CL_Env) (n:CL_Name). CL_FEnv_findQ (CL_mkFEnv env) n = CL_Env_findQ env n
Proof
  rpt gen_tac >> simp [CL_FEnv_findQ_def, CL_mkFEnv_def, CL_FEnv_ofParts_def,
        CL_findIn_def, lookupIn_case_local, CL_FBase_findQ_empty,
        CL_mkIdxGo_getElemQ, CL_Env_findQ_def] >> CASE_TAC >> simp []
QED

(* Lean: ConLeche.mkTblsGo_getElem?  Verify_EnvBound.lean:53 *)
Theorem CL_mkTblsGo_getElemQ:
  !(TT:CL_Name) (ts:CL_ProjTable list).
    FLOOKUP (CL_mkTblsGo ts) TT = FIND (\(x:CL_ProjTable). x.structName = TT) ts
Proof
  gen_tac >> Induct >> simp [CL_mkTblsGo_def, FIND_thm, FLOOKUP_EMPTY, FLOOKUP_UPDATE, EQ_SYM_EQ]
QED

(* Lean: ConLeche.FBase.findTable?_empty  Verify_EnvBound.lean:63 *)
Theorem CL_FBase_findTableQ_empty:
  !(TT:CL_Name).
    CL_FBase_findTableQ (<| idx := FEMPTY ; tbls := FEMPTY ; below := 0 ; belowRec := 0 |> : CL_FBase) TT =
      NONE
Proof
  simp [CL_FBase_findTableQ_def, FLOOKUP_EMPTY]
QED

(* Lean: ConLeche.mkFEnv_rawTable?  Verify_EnvBound.lean:67 *)
Theorem CL_mkFEnv_rawTableQ:
  !(env:CL_Env) (TT:CL_Name).
    CL_FEnv_rawTableQ (CL_mkFEnv env) TT = FIND (\(x:CL_ProjTable). x.structName = TT) env.tables
Proof
  rpt gen_tac >> simp [CL_FEnv_rawTableQ_def, CL_mkFEnv_def, CL_FEnv_ofParts_def,
                       CL_mkTblsGo_getElemQ, CL_FBase_findTableQ_empty] >>
  CASE_TAC >> simp []
QED

(* Lean: ConLeche.mkFEnv_findTable?  Verify_EnvBound.lean:76 *)
Theorem CL_mkFEnv_findTableQ:
  !(env:CL_Env) (TT:CL_Name). CL_FEnv_findTableQ (CL_mkFEnv env) TT = CL_Env_findTableQ env TT
Proof
  simp [CL_FEnv_findTableQ_def, CL_Env_findTableQ_def,
        CL_mkFEnv_findQ, CL_mkFEnv_rawTableQ]
QED

(* Lean: ConLeche.mkFEnv_findProj?  Verify_EnvBound.lean:83 *)
Theorem CL_mkFEnv_findProjQ:
  !(env:CL_Env) (TT:CL_Name) (i:num). CL_FEnv_findProjQ (CL_mkFEnv env) TT i = CL_Env_findProjQ env TT i
Proof
  simp [CL_FEnv_findProjQ_def, CL_Env_findProjQ_def, CL_mkFEnv_findTableQ]
QED

(* Lean: ConLeche.natLitSupportedF_eq  Verify_EnvBound.lean:91 *)
Theorem CL_natLitSupportedF_eq:
  !(env:CL_Env). CL_natLitSupportedF (CL_mkFEnv env) <=> CL_natLitSupported env
Proof
  simp [CL_natLitSupportedF_def, CL_natLitSupported_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.mkFEnv_natLit  Verify_EnvBound.lean:95 *)
Theorem CL_mkFEnv_natLit:
  !(env:CL_Env). (CL_mkFEnv env).natLit <=> CL_natLitStored env
Proof
  gen_tac >>
  mp_tac (Q.SPEC `env` (GEN_ALL CL_FEnv_ok_mkFEnv)) >>
  simp [CL_FEnv_ok_def, CL_natLitStoredBy_def, GSYM CL_FEnv_findQ_def,
        CL_mkFEnv_findQ, CL_natLitStored_def]
QED

(* Lean: ConLeche.mkFEnv_strLit  Verify_EnvBound.lean:101 *)
Theorem CL_mkFEnv_strLit:
  !(env:CL_Env). (CL_mkFEnv env).strLit <=> CL_strLitStored env
Proof
  gen_tac >>
  mp_tac (Q.SPEC `env` (GEN_ALL CL_FEnv_ok_mkFEnv)) >>
  simp [CL_FEnv_ok_def, CL_strLitStoredBy_def, CL_natLitStoredBy_def,
        GSYM CL_FEnv_findQ_def, CL_mkFEnv_findQ, CL_strLitStored_def, CL_natLitStored_def]
QED

(* Lean: ConLeche.natOpGuardF_eq  Verify_EnvBound.lean:107 *)
Theorem CL_natOpGuardF_eq:
  !(env:CL_Env) (c:CL_Name). CL_natOpGuardF (CL_mkFEnv env) c <=> CL_natOpGuard env c
Proof
  simp [CL_natOpGuardF_def, CL_natOpGuard_def, CL_mkFEnv_findQ, CL_natLitSupportedF_eq]
QED
