Theory CL3_Model_Inductives_BlockDatum_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_EvalLemmas
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Kernel_Env CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CL_Kernel_Name_1 CLT3_Kernel_Env CLT3_Kernel_Level
  CLT3_Kernel_Error CLT3_Kernel_Inductives_StructParts CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT_Kernel_Level
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3
  CL3_Model_Env_LfpHoleOp_4 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Inductives_BlockAssembly_1
  CL3_Model_Inductives_BlockAssembly_2 CL3_Model_Inductives_BlockAssembly_3
  CL3_Model_Inductives_BlockAssembly_4 CL3_Model_Inductives_BlockAssembly_5
  CL3_Model_Inductives_BlockAssembly_6 CL3_Model_Inductives_BlockAssembly_7
  CL3_Model_Inductives_BlockAssembly_8 CL3_Model_Inductives_BlockAssembly_9 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
  CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_TypeChecker_1
  CL3_Verify_Extend_Inversions_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_StructInstall_1
  CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockLeafH  Model_Inductives_BlockDatum.lean:111 *)
Definition CL_Model_blockLeafH_def:
  (CL_Model_blockLeafH : 'V CL_Model_BlockData -> num -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (c:num)
    (psi:CL_Name -> num) =
    CL_Semantics_blockTyG d.k (CL_Model_BlockData_w d psi) (\(c':num). d.uM c' psi)
      (\(c':num). CL_Model_BlockData_IdsM d c' psi)
      (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)
      (d.ppsM c psi)
      c
End

(* Lean: ConLeche.Model.getD_mem  Model_Inductives_BlockDatum.lean:121 *)
Theorem CL_Model_getD_mem:
  !(L:'alpha list) (j:num) (a:'alpha). j < LENGTH L ==> MEM (CL_List_getD L j a) L
Proof
  rw [CL_List_getD_def, oEL_THM, CL_Option_getD_def, MEM_EL] >>
  qexists_tac `j` >> simp []
QED

(* Lean: ConLeche.Model.getD_of_le  Model_Inductives_BlockDatum.lean:126 *)
Theorem CL_Model_getD_of_le:
  !(L:'alpha list) (j:num) (a:'alpha). LENGTH L <= j ==> CL_List_getD L j a = a
Proof
  rw [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >> fs []
QED

(* Lean: ConLeche.Model.consBlockInds_find?_none  Model_Inductives_BlockDatum.lean:133 *)
Theorem CL_Model_consBlockInds_findQ_none:
  !(p1:CL_BlockShape) (isRec:bool) (formers:CL_ConstantVal list) (i:num) (env:CL_Env) (n:CL_Name).
    CL_Env_findQ (CL_consBlockInds p1 isRec formers i env) n = NONE ==> CL_Env_findQ env n = NONE
Proof
  gen_tac >> gen_tac >> Induct >> simp [CL_consBlockInds_def] >>
  metis_tac [CL_Model_findQ_none_of_consB]
QED

(* Lean: ConLeche.Model.consBlockInds_constsResolve  Model_Inductives_BlockDatum.lean:140 *)
Theorem CL_Model_consBlockInds_constsResolve:
  !(p1:CL_BlockShape) (isRec:bool) (formers:CL_ConstantVal list) (i:num) (env:CL_Env) (e:CL_Expr).
    CL_Expr_constsResolve env e ==> CL_Expr_constsResolve (CL_consBlockInds p1 isRec formers i env) e
Proof
  gen_tac >> gen_tac >> Induct >> simp [CL_consBlockInds_def] >>
  metis_tac [CL_Expr_constsResolve_mono]
QED

(* Lean: ConLeche.Model.reservedBasisNames_str_rec  Model_Inductives_BlockDatum.lean:152 *)
Theorem CL_Model_reservedBasisNames_str_rec:
  !(TT:CL_Name).
    ~MEM TT CL_reservedBasisNames ==> ~MEM (CL_Name_str TT (CL_Str "rec")) CL_reservedBasisNames
Proof
  simp [CL_Str_11, CL_reservedBasisNames_def, CL_eqName_def, CL_eqReflName_def,
      CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
      CL_emptyName_def, CL_falseName_def, CL_quotName_def, CL_quotMkName_def,
      CL_quotLiftName_def, CL_quotIndName_def, CL_quotSoundName_def] >>
  metis_tac []
QED

Triviality blockDatum_oEL_MAP:
  !m f xs. oEL m (MAP f xs) = OPTION_MAP f (oEL m xs)
Proof
  simp [oEL_THM, EL_MAP] >> rw [] >> simp [EL_MAP]
QED

(* Lean: ConLeche.Model.blockCtorRuns_of  Model_Inductives_BlockDatum.lean:170 *)
Theorem CL_Model_blockCtorRuns_of:
  !(envI:CL_Env) (q:CL_BlockShape) (FF:num) (sortsss:CL_Level list list list).
    CL_BlockCtorsRun CL_CheckMode_verified FF envI envI q q.members sortsss ==>
    (!(m:num) (cvTa:CL_ConstantVal).
       m < CL_BlockShape_k q ==>
       oEL m (CL_BlockShape_formers q) = SOME cvTa ==>
       CL_SumCtorsRun CL_CheckMode_verified FF envI envI cvTa.name (CL_BlockShape_lps q) q.nP
         (CL_List_getD (CL_BlockShape_nIdxs q) m 0)
         q.resSort
         q.isProp
         q.large
         cvTa
         (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors
         (CL_List_getD (CL_BlockShape_memberCtors q) m [])
         (CL_List_getD sortsss m []))
Proof
  rw [CL_BlockCtorsRun_def, CL_BlockShape_k_def] >>
  `oEL m q.members = SOME (EL m q.members)` by simp [oEL_EQ_EL] >>
  first_x_assum (drule_then strip_assume_tac) >>
  fs [CL_BlockShape_formers_def, CL_BlockShape_nIdxs_def,
      CL_BlockShape_memberCtors_def, blockDatum_oEL_MAP,
      CL_List_getD_def, CL_Option_getD_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.blockCtorFacts_of  Model_Inductives_BlockDatum.lean:198 *)
Theorem CL_Model_blockCtorFacts_of:
  !(envI:CL_Env) (q:CL_BlockShape) (FF:num) (cvTa:CL_ConstantVal) (m:num) (ctorList:(CL_ConstantVal # num) list) (sortss:CL_Level list list).
    CL_SumCtorsRun CL_CheckMode_verified FF envI envI cvTa.name (CL_BlockShape_lps q) q.nP
      (CL_List_getD (CL_BlockShape_nIdxs q) m 0)
      q.resSort
      q.isProp
      q.large
      cvTa
      (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors
      ctorList
      sortss ==>
    (!(c:CL_ConstantVal # num).
       MEM c (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors ==>
       (FST c).levelParams = CL_BlockShape_lps q /\ ~MEM (FST c).name CL_reservedBasisNames) ==>
    (LENGTH ctorList = LENGTH (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors /\
     LENGTH sortss = LENGTH (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors) /\
    (!(j:num) (ctor:CL_ConstantVal # num).
       oEL j ctorList = SOME ctor ==>
       (?(c:CL_ConstantVal # num) (sorts:CL_Level list).
          oEL j (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors = SOME c /\
          (FST ctor).name = (FST c).name /\
          SND ctor = SND c /\
          (FST ctor).levelParams = CL_BlockShape_lps q /\
          CL_Env_findQ envI (FST ctor).name = NONE /\
          CL_Expr_constsResolve envI (FST ctor).type /\
          ~MEM (FST ctor).name CL_reservedBasisNames /\
          oEL j sortss = SOME sorts /\
          IS_SOME (CL_Expr_stripPis (q.nP + SND ctor) (FST ctor).type) /\
          (~CL_Expr_hasFvar (FST ctor).type /\
           (?(stype:CL_Expr).
              CL_inferTypeCore CL_CheckMode_verified F envI FF 0 (FST ctor).type = CL_Except_ok stype)) /\
          CL_SumCtorRun CL_CheckMode_verified FF envI envI cvTa.name (CL_BlockShape_lps q) q.nP
            (CL_List_getD (CL_BlockShape_nIdxs q) m 0)
            q.resSort
            q.isProp
            q.large
            (FST c)
            (SND ctor)
            cvTa
            (FST ctor)
            sorts))
Proof
  rw [CL_SumCtorsRun_def] >>
  `j < LENGTH (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors`
    by fs [oEL_EQ_EL] >>
  `?c. oEL j (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors = SOME c`
    by simp [oEL_THM] >>
  qpat_x_assum `!j c ctor. _` (drule_all_then strip_assume_tac) >>
  `MEM c (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors`
    by metis_tac [oEL_EQ_EL, MEM_EL] >>
  qpat_x_assum `!c. MEM c _ ==> _` (drule_then strip_assume_tac) >>
  qexistsl_tac [`c`, `sorts`] >>
  qpat_assum `CL_SumCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_SumCtorRun_def]) >>
  drule_then strip_assume_tac CL_checkConstantVal_inv >>
  gvs [AC ADD_ASSOC ADD_COMM] >> metis_tac []
QED

(* Lean: ConLeche.Model.find?_isSome_consB  Model_Inductives_BlockDatum.lean:247 *)
Theorem CL_Model_findQ_isSome_consB:
  !(c:CL_ConstantInfo) (env:CL_Env) (n:CL_Name).
    IS_SOME (CL_Env_findQ env n) ==>
    IS_SOME (CL_Env_findQ <| consts := (c :: env.consts) ; tables := env.tables |> n)
Proof
  rw [CL_Env_findQ_def, FIND_thm]
QED

(* Lean: ConLeche.Model.consBlockInds_find?_isSome_mono  Model_Inductives_BlockDatum.lean:256 *)
Theorem CL_Model_consBlockInds_findQ_isSome_mono:
  !(p1:CL_BlockShape) (isRec:bool) (formers:CL_ConstantVal list) (i:num) (env:CL_Env) (n:CL_Name).
    IS_SOME (CL_Env_findQ env n) ==> IS_SOME (CL_Env_findQ (CL_consBlockInds p1 isRec formers i env) n)
Proof
  gen_tac >> gen_tac >> Induct >> simp [CL_consBlockInds_def] >>
  metis_tac [CL_Model_findQ_isSome_consB]
QED
