Theory CL3_Verify_PinRen_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Denote_Pinned
  CLT_Verify_EnvPreds CLT_Verify_Level CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CL_Verify_EnvWF_1 CL_EvalLemmas CL3_Verify_PinRen_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.ConstRen.name  Verify_PinRen.lean:290 *)
Theorem CL_Verify_ConstRen_name:
  !(c:CL_ConstantInfo) (c':CL_ConstantInfo).
    CL_Verify_ConstRen c c' ==> CL_ConstantInfo_name c' = CL_ConstantInfo_name c
Proof
  `!pin ps. CL_ConstantInfo_name (CL_ConstantInfo_atLps pin ps) = CL_ConstantInfo_name pin` by
    (Cases_on `pin` >> simp [CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def,
                             CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
  `!c pin. CL_Verify_PinCopy c pin ==> CL_ConstantInfo_name c = CL_ConstantInfo_name pin` by
    (simp [CL_Verify_PinCopy_def] >> metis_tac []) >>
  rw [CL_Verify_ConstRen_def] >> metis_tac []
QED
(* Lean: ConLeche.Verify.ConstRen.symm  Verify_PinRen.lean:296 *)
Theorem CL_Verify_ConstRen_symm:
  !(c:CL_ConstantInfo) (c':CL_ConstantInfo). CL_Verify_ConstRen c c' ==> CL_Verify_ConstRen c' c
Proof
  rpt strip_tac >>
  drule CL_Verify_ConstRen_name >>
  gvs [CL_Verify_ConstRen_def] >> metis_tac []
QED
(* Lean: ConLeche.Verify.find_ren  Verify_PinRen.lean:310 *)
Theorem CL_Verify_find_ren:
  !(cs:CL_ConstantInfo list) (cs':CL_ConstantInfo list).
    CL_Verify_ConstsRen cs cs' ==>
    (!(n:CL_Name).
       FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) cs = NONE /\
       FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) cs' = NONE \/
       (?(c:CL_ConstantInfo) (c':CL_ConstantInfo).
          FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) cs = SOME c /\
          FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) cs' = SOME c' /\
          CL_Verify_ConstRen c c'))
Proof
  ho_match_mp_tac CL_Verify_ConstsRen_ind >> simp [FIND_thm] >>
  rpt strip_tac >>
  drule_then SUBST_ALL_TAC CL_Verify_ConstRen_name >>
  IF_CASES_TAC >> simp []
QED
(* Lean: ConLeche.Verify.RenEnv.find  Verify_PinRen.lean:321 *)
Theorem CL_Verify_RenEnv_find:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==>
    (!(n:CL_Name).
       CL_Env_findQ env n = NONE /\ CL_Env_findQ env' n = NONE \/
       (?(c:CL_ConstantInfo) (c':CL_ConstantInfo).
          CL_Env_findQ env n = SOME c /\ CL_Env_findQ env' n = SOME c' /\ CL_Verify_ConstRen c c'))
Proof
  rw [CL_Verify_RenEnv_def, CL_Env_findQ_def] >>
  metis_tac [CL_Verify_find_ren]
QED
(* Lean: ConLeche.Verify.RenEnv.find_nonres  Verify_PinRen.lean:339 *)
Theorem CL_Verify_RenEnv_find_nonres:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==>
    (!(n:CL_Name). ~MEM n CL_reservedBasisNames ==> CL_Env_findQ env' n = CL_Env_findQ env n)
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP CL_Verify_RenEnv_find) >>
  disch_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `n` strip_assume_tac) >>
  gvs [CL_Verify_ConstRen_def] >>
  metis_tac [CL_Env_findQ_name]
QED

Theorem pin_copy_no_lps[local]:
  !c pin. CL_Verify_PinCopy c pin /\
          (CL_ConstantInfo_toConstantVal pin).levelParams = [] ==>
          c = CL_ConstantInfo_atLps pin []
Proof
  rw [CL_Verify_PinCopy_def] >>
  `(CL_ConstantInfo_toConstantVal c).levelParams = []` by fs [LENGTH_NIL] >>
  fs []
QED
(* Lean: ConLeche.Verify.RenEnv.find_noLps  Verify_PinRen.lean:351 *)
Theorem CL_Verify_RenEnv_find_noLps:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==>
    (!(n:CL_Name).
       (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams = [] ==>
       CL_Env_findQ env' n = CL_Env_findQ env n)
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP CL_Verify_RenEnv_find) >>
  rpt strip_tac >>
  first_x_assum (qspec_then `n` strip_assume_tac) >>
  simp [] >>
  `CL_ConstantInfo_name c = n` by metis_tac [CL_Env_findQ_name] >>
  fs [CL_Verify_ConstRen_def] >>
  metis_tac [pin_copy_no_lps]
QED
(* Lean: ConLeche.Verify.RenEnv.isSome  Verify_PinRen.lean:367 *)
Theorem CL_Verify_RenEnv_isSome:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==>
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env' n) <=> IS_SOME (CL_Env_findQ env n))
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP CL_Verify_RenEnv_find) >>
  disch_tac >> gen_tac >> first_x_assum (qspec_then `n` strip_assume_tac) >> simp []
QED

Theorem nat_pins_no_lps[local]:
  (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_natName)).levelParams = [] /\
  (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_natZeroName)).levelParams = [] /\
  (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_natSuccName)).levelParams = []
Proof
  simp [CL_pinnedInfo_def, CL_natI_def, CL_natA_def, CL_natZeroA_def, CL_natSuccA_def,
        CL_ConstantInfo_toConstantVal_def, CL_eqName_def, CL_eqReflName_def,
        CL_natName_def, CL_natZeroName_def, CL_natSuccName_def, CL_Str_11]
QED
(* Lean: ConLeche.Verify.RenEnv.natLit  Verify_PinRen.lean:389 *)
Theorem CL_Verify_RenEnv_natLit:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==> (CL_natLitSupported env' <=> CL_natLitSupported env)
Proof
  rpt strip_tac >> drule CL_Verify_RenEnv_find_noLps >> strip_tac >>
  simp [CL_natLitSupported_def, nat_pins_no_lps]
QED

Theorem literal_names_nonres[local]:
  ~MEM CL_stringName CL_reservedBasisNames /\
  ~MEM CL_stringOfListName CL_reservedBasisNames /\
  ~MEM CL_listName CL_reservedBasisNames /\
  ~MEM CL_listNilName CL_reservedBasisNames /\
  ~MEM CL_listConsName CL_reservedBasisNames /\
  ~MEM CL_charName CL_reservedBasisNames /\
  ~MEM CL_charOfNatName CL_reservedBasisNames
Proof
  simp [CL_reservedBasisNames_def, CL_eqName_def, CL_eqReflName_def,
        CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
        CL_emptyName_def, CL_falseName_def, CL_quotName_def, CL_quotMkName_def,
        CL_quotLiftName_def, CL_quotIndName_def, CL_quotSoundName_def,
        CL_stringName_def, CL_stringOfListName_def, CL_listName_def,
        CL_listNilName_def, CL_listConsName_def, CL_charName_def,
        CL_charOfNatName_def, CL_Str_11]
QED
(* Lean: ConLeche.Verify.RenEnv.strLit  Verify_PinRen.lean:394 *)
Theorem CL_Verify_RenEnv_strLit:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==> (CL_strLitSupported env' <=> CL_strLitSupported env)
Proof
  rpt strip_tac >>
  drule CL_Verify_RenEnv_find_nonres >> strip_tac >>
  drule CL_Verify_RenEnv_natLit >> strip_tac >>
  simp [CL_strLitSupported_def, literal_names_nonres]
QED
(* Lean: ConLeche.Verify.RenEnv.findTable  Verify_PinRen.lean:401 *)
Theorem CL_Verify_RenEnv_findTable:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==> (!(TT:CL_Name). CL_Env_findTableQ env' TT = CL_Env_findTableQ env TT)
Proof
  rpt strip_tac >> drule CL_Verify_RenEnv_isSome >>
  strip_tac >> fs [CL_Verify_RenEnv_def, CL_Env_findTableQ_def]
QED
(* Lean: ConLeche.Verify.RenEnv.findProj  Verify_PinRen.lean:405 *)
Theorem CL_Verify_RenEnv_findProj:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==>
    (!(TT:CL_Name) (i:num). CL_Env_findProjQ env' TT i = CL_Env_findProjQ env TT i)
Proof
  rpt strip_tac >> drule CL_Verify_RenEnv_findTable >>
  strip_tac >> simp [CL_Env_findProjQ_def]
QED
(* Lean: ConLeche.Verify.LpsCopy  Verify_PinRen.lean:416 *)
Definition CL_Verify_LpsCopy_def:
  (CL_Verify_LpsCopy : CL_ConstantInfo -> CL_ConstantInfo -> bool) (c:CL_ConstantInfo) (c':CL_ConstantInfo) <=>
    c' = c \/
    ALL_DISTINCT (CL_ConstantInfo_toConstantVal c').levelParams /\
    LENGTH (CL_ConstantInfo_toConstantVal c).levelParams =
      LENGTH (CL_ConstantInfo_toConstantVal c').levelParams
End
(* Lean: ConLeche.Verify.CopyEnv  Verify_PinRen.lean:422 *)
Definition CL_Verify_CopyEnv_def:
  CL_Verify_CopyEnv (env:CL_Env) (env':CL_Env) <=>
    (!(n:CL_Name).
       CL_Env_findQ env n = NONE /\ CL_Env_findQ env' n = NONE \/
       (?(c:CL_ConstantInfo) (c':CL_ConstantInfo).
          CL_Env_findQ env n = SOME c /\ CL_Env_findQ env' n = SOME c' /\ CL_Verify_LpsCopy c c')) /\
    (CL_natLitSupported env' <=> CL_natLitSupported env) /\
    (CL_strLitSupported env' <=> CL_strLitSupported env) /\
    (!(TT:CL_Name) (i:num). CL_Env_findProjQ env' TT i = CL_Env_findProjQ env TT i)
End
(* Lean: ConLeche.Verify.ConstRen.lpsCopy  Verify_PinRen.lean:431 *)
Theorem CL_Verify_ConstRen_lpsCopy:
  !(c:CL_ConstantInfo) (c':CL_ConstantInfo). CL_Verify_ConstRen c c' ==> CL_Verify_LpsCopy c c'
Proof
  rw [CL_Verify_ConstRen_def, CL_Verify_LpsCopy_def, CL_Verify_PinCopy_def] >>
  metis_tac []
QED
(* Lean: ConLeche.Verify.RenEnv.copy  Verify_PinRen.lean:436 *)
Theorem CL_Verify_RenEnv_copy:
  !(env:CL_Env) (env':CL_Env). CL_Verify_RenEnv env env' ==> CL_Verify_CopyEnv env env'
Proof
  rpt strip_tac >>
  drule_then assume_tac CL_Verify_RenEnv_natLit >>
  drule_then assume_tac CL_Verify_RenEnv_strLit >>
  drule_then assume_tac CL_Verify_RenEnv_findProj >>
  simp [CL_Verify_CopyEnv_def] >> gen_tac >>
  drule_then (qspec_then `n` strip_assume_tac) CL_Verify_RenEnv_find >>
  simp [] >> metis_tac [CL_Verify_ConstRen_lpsCopy]
QED
(* Lean: ConLeche.Verify.natZeroOk_len  Verify_PinRen.lean:448 *)
Theorem CL_Verify_natZeroOk_len:
  !(oo:CL_ConstantInfo option).
    CL_natZeroOk oo ==>
    (?(c:CL_ConstantInfo). oo = SOME c /\ LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = 0)
Proof
  Cases_on `oo` >> simp [CL_natZeroOk_def] >>
  Cases_on `x` >> simp [CL_natZeroOk_def, CL_ConstantInfo_toConstantVal_def, NULL_EQ]
QED
