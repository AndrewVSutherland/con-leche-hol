Theory CL3_Model_Inductives_BlockStageFormer_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_VClosed CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Kernel_Expr CLT_Kernel_CoreDefs
  CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Level CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_EnvWF CLT3_Kernel_Inductives_BlockShape
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Inductives_BlockStageFormer_1
  CL3_Model_Inductives_BlockStageFormer_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stage_former_wf:
  CL_Model_EnvModel L env ac ==> CL_EnvWF env
Proof
  simp [CL_Model_EnvModel_def]
QED

Theorem stage_former_declared:
  CL_Model_FormerDeclared L env ac cs ct ==>
  cs.name = ct.name /\ cs.levelParams = ct.levelParams /\
  CL_Expr_constsResolve env cs.type
Proof
  simp [CL_Model_FormerDeclared_def]
QED

Theorem stage_former_name[simp]:
  CL_ConstantInfo_name (CL_ConstantInfo_indInfo cs caps) = cs.name
Proof
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem stage_former_find:
  CL_Env_findQ <| consts := c :: env.consts; tables := env.tables |> n =
  if CL_ConstantInfo_name c = n then SOME c else CL_Env_findQ env n
Proof
  `<|consts := env.consts; tables := env.tables|> = env` by
     simp [CL_Env_component_equality] >>
  simp [CL_Env_findQ_cons]
QED

fun stage_specialize th groups =
  qpat_x_assum `CL_SetTheory L` (fn h => fn (g as (asl,w)) =>
    let
      val parse = Parse.parse_in_context (free_varsl (w::asl))
      fun go th [] = th
        | go th (args::rest) =
            if is_imp (concl th) then go (UNDISCH th) (args::rest)
            else go (SPECL (map parse args) th) rest
    in
      (assume_tac h >> mp_tac (DISCH_ALL (go (MATCH_MP th h) groups))) g
    end)

(* Lean: ConLeche.Model.stageBlockFormers  Model_Inductives_BlockStageFormer.lean:273 *)
Theorem CL_Model_stageBlockFormers:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(p1:CL_BlockShape) (isRec:bool) (declAll:CL_ConstantVal list) (formersAll:CL_ConstantVal list) (A:num -> (CL_Name -> num) -> CL_Term_Term) (nPOf:num -> num) (resSort:CL_Level) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list).
       LENGTH declAll = LENGTH formersAll ==>
       (!(j:num) (j':num) (c:CL_ConstantVal) (c':CL_ConstantVal).
          oEL j formersAll = SOME c ==> oEL j' formersAll = SOME c' ==> j <> j' ==> c.name <> c'.name) ==>
       (!(j:num) (cvTa:CL_ConstantVal).
          oEL j formersAll = SOME cvTa ==> ~MEM cvTa.name CL_reservedBasisNames) ==>
       (!(j:num) (cvTa:CL_ConstantVal). oEL j formersAll = SOME cvTa ==> ~CL_natOpName cvTa.name) ==>
       (!(j:num) (cvTa:CL_ConstantVal).
          oEL j formersAll = SOME cvTa ==> (!(psi:CL_Name -> num). CL_Term_Term_bvarsBelow 0 (A j psi))) ==>
       (!(j:num) (cvTa:CL_ConstantVal).
          oEL j formersAll = SOME cvTa ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(q:CL_Name). MEM q cvTa.levelParams ==> psi1 q = psi2 q) ==> A j psi1 = A j psi2)) ==>
       (!(j:num) (cvTa:CL_ConstantVal).
          oEL j formersAll = SOME cvTa ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A j psi))) ==>
       (!(j:num) (cvTa:CL_ConstantVal).
          oEL j formersAll = SOME cvTa ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             L.Mem (CL_Semantics_interp L rho (A j psi))
               (CL_Semantics_interp L rho
                  (CL_Semantics_mkPisAV (ppsOf j psi) (CL_Term_Term_sort (CL_Level_eval psi resSort)))))) ==>
       (!(j:num) (cvS:CL_ConstantVal).
          oEL j declAll = SOME cvS ==>
          (!(env':CL_Env).
             CL_EnvWF env' ==>
             CL_Expr_constsResolve env' cvS.type ==>
             CL_EnvWF
               <| consts := (CL_ConstantInfo_indInfo cvS (CL_blockCapsAt p1 j isRec) :: env'.consts) ;
                  tables := env'.tables |>)) ==>
       (!(rest:CL_ConstantVal list) (i:num) (env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
          (!(j:num). oEL j rest = oEL (i + j) declAll) ==>
          i + LENGTH rest = LENGTH declAll ==>
          (!(j:num) (cvTa:CL_ConstantVal).
             oEL j formersAll = SOME cvTa ==> CL_Expr_constsResolve env cvTa.type) ==>
          (!(j:num) (cvTa:CL_ConstantVal).
             i <= j ==> oEL j formersAll = SOME cvTa ==> CL_Env_findQ env cvTa.name = NONE) ==>
          (!(j:num) (cvTa:CL_ConstantVal).
             oEL j formersAll = SOME cvTa ==>
             CL_Model_FormerData L env (FST mp) cvTa (nPOf j) resSort (ppsOf j)) ==>
          (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
             oEL j declAll = SOME cvS ==>
             oEL j formersAll = SOME cvTa ==>
             CL_Model_FormerDeclared L env (FST mp) cvS cvTa) ==>
          (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
             j < i ==>
             oEL j declAll = SOME cvS ==>
             oEL j formersAll = SOME cvTa ==>
             CL_Env_findQ env cvTa.name = SOME (CL_ConstantInfo_indInfo cvS (CL_blockCapsAt p1 j isRec)) /\
             (!(psi:CL_Name -> num). FST mp cvTa.name psi = A j psi)) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L (CL_consBlockInds p1 isRec rest i env) (FST mp') /\
              CL_Model_EnvModelM L (CL_consBlockInds p1 isRec rest i env) (FST mp') (SND mp')) /\
             (!(j:num) (cvTa:CL_ConstantVal).
                oEL j formersAll = SOME cvTa ==>
                CL_Model_FormerData L (CL_consBlockInds p1 isRec rest i env) (FST mp') cvTa (nPOf j) resSort
                  (ppsOf j)) /\
             (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
                oEL j declAll = SOME cvS ==>
                oEL j formersAll = SOME cvTa ==>
                CL_Model_FormerDeclared L (CL_consBlockInds p1 isRec rest i env) (FST mp') cvS cvTa) /\
             (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
                oEL j declAll = SOME cvS ==>
                oEL j formersAll = SOME cvTa ==>
                CL_Env_findQ (CL_consBlockInds p1 isRec rest i env) cvTa.name =
                  SOME (CL_ConstantInfo_indInfo cvS (CL_blockCapsAt p1 j isRec)) /\
                (!(psi:CL_Name -> num). FST mp' cvTa.name psi = A j psi)) /\
             (!(n:CL_Name).
                (!(cvTb:CL_ConstantVal). MEM cvTb rest ==> n <> cvTb.name) ==> FST mp' n = FST mp n))))
Proof
  gen_tac >> disch_tac >>
  MAP_EVERY qx_gen_tac [`p1`,`isRec`,`declAll`,`formersAll`,`A`,`nPOf`,`resSort`,`ppsOf`] >>
  NTAC 9 disch_tac >> Induct_on `rest` >-
   (rpt strip_tac >> simp [CL_consBlockInds_def] >> qexists_tac `mp` >>
    asm_rewrite_tac [] >> rpt gen_tac >> strip_tac >> strip_tac >>
    `j < i` by fs [oEL_EQ_EL] >> metis_tac []) >>
  qx_gen_tac `cvS` >>
  MAP_EVERY qx_gen_tac [`i`,`env`,`mp`] >> rpt strip_tac >>
  `oEL i declAll = SOME cvS` by
    (qpat_x_assum `!j. oEL j (cvS::rest) = _` (qspec_then `0` mp_tac) >> simp [oEL_def]) >>
  `?cvTa. oEL i formersAll = SOME cvTa` by
    (`i < LENGTH formersAll` by fs [oEL_EQ_EL] >> simp [oEL_THM]) >>
  `CL_Model_FormerDeclared L env (FST mp) cvS cvTa` by metis_tac [] >>
  drule_then strip_assume_tac stage_former_declared >>
  `CL_Env_findQ env cvS.name = NONE` by metis_tac [LESS_EQ_REFL] >>
  qabbrev_tac `caps = CL_blockCapsAt p1 i isRec` >>
  qabbrev_tac `envI = <|consts := CL_ConstantInfo_indInfo cvS caps :: env.consts;
                       tables := env.tables|>` >>
  `CL_EnvWF envI` by
    (simp [Abbr`envI`, Abbr`caps`] >> metis_tac [stage_former_wf]) >>
  `?mpI. (CL_Model_EnvModel L envI (FST mpI) /\
           CL_Model_EnvModelM L envI (FST mpI) (SND mpI)) /\
          FST mpI = CL_Verify_acvalWith (FST mp) cvS.name (A i)` by
    (stage_specialize CL_Model_stageBlockFormer
       [[`env`,`mp`], [`cvS`,`cvTa`,`caps`,`A i`,`nPOf i`,`resSort`,`ppsOf i`]] >>
     simp [Abbr`envI`] >>
     metis_tac []) >>
  `!j cvTb. oEL j formersAll = SOME cvTb ==> j <> i ==> cvTb.name <> cvS.name` by
    metis_tac [] >>
  `!j cvTb. oEL j formersAll = SOME cvTb ==> CL_Expr_constsResolve envI cvTb.type` by
    (simp [Abbr`envI`] >> metis_tac [CL_Expr_constsResolve_mono]) >>
  `!j cvTb. i + 1 <= j ==> oEL j formersAll = SOME cvTb ==>
             CL_Env_findQ envI cvTb.name = NONE` by
    (rpt strip_tac >>
     `j <> i /\ i <= j` by decide_tac >>
     `cvTb.name <> cvS.name` by metis_tac [] >>
     `CL_Env_findQ env cvTb.name = NONE` by metis_tac [] >>
     simp [Abbr`envI`, stage_former_find] >> metis_tac []) >>
  `!j cvTb. oEL j formersAll = SOME cvTb ==>
             CL_Model_FormerData L envI (FST mpI) cvTb (nPOf j) resSort (ppsOf j)` by
    (rpt strip_tac >>
     `CL_Verify_ConstsBound env cvTb.type` by
       metis_tac [CL_Verify_constsBound_of_constsResolve] >>
     stage_specialize CL_Model_FormerData_cross
       [[`env`,`FST mp`], [`cvTb`,`nPOf j`,`resSort`,`ppsOf j`],
        [`CL_ConstantInfo_indInfo cvS caps`,`A i`], [`FST mpI`]] >>
     gs [Abbr`envI`]) >>
  `!j cs ct. oEL j declAll = SOME cs ==> oEL j formersAll = SOME ct ==>
              CL_Model_FormerDeclared L envI (FST mpI) cs ct` by
    (rpt strip_tac >> stage_specialize CL_Model_FormerDeclared_cross
       [[`env`,`FST mp`], [`cs`,`ct`], [`CL_ConstantInfo_indInfo cvS caps`],
        [`FST mpI`], [`A i`]] >> gs [Abbr`envI`] >>
     disch_then irule >> metis_tac []) >>
  `!j cs ct. j < i + 1 ==> oEL j declAll = SOME cs ==> oEL j formersAll = SOME ct ==>
              CL_Env_findQ envI ct.name = SOME (CL_ConstantInfo_indInfo cs (CL_blockCapsAt p1 j isRec)) /\
              (!psi. FST mpI ct.name psi = A j psi)` by
    (rpt gen_tac >> rpt disch_tac >> Cases_on `j < i` >-
       (`j <> i` by decide_tac >>
        `ct.name <> cvS.name` by metis_tac [] >>
        `CL_Env_findQ env ct.name = SOME (CL_ConstantInfo_indInfo cs (CL_blockCapsAt p1 j isRec)) /\
         (!psi. FST mp ct.name psi = A j psi)` by metis_tac [] >>
        conj_tac >-
          (simp [Abbr`envI`, stage_former_find] >> metis_tac []) >>
        gs [CL_Verify_acvalWith_ne]) >>
     `j = i` by decide_tac >>
     `cs = cvS /\ ct = cvTa` by metis_tac [optionTheory.SOME_11] >>
     gs [Abbr`envI`, Abbr`caps`, stage_former_find, CL_Verify_acvalWith_self]) >>
  `!j. oEL j rest = oEL (i + 1 + j) declAll` by
    (gen_tac >> `i + SUC j = i + 1 + j` by decide_tac >>
     qpat_x_assum `!j. oEL j (cvS::rest) = _` (qspec_then `SUC j` mp_tac) >>
     simp [oEL_def]) >>
  `i + 1 + LENGTH rest = LENGTH declAll` by (fs [] >> decide_tac) >>
  qpat_x_assum `!i env mp. (CL_Model_EnvModel _ _ _ /\ _) ==> _`
    (qspecl_then [`i + 1`,`envI`,`mpI`] mp_tac) >>
  NTAC 8 (impl_tac >- asm_rewrite_tac []) >>
  disch_then (qx_choose_then `mpOut` strip_assume_tac) >>
  `<|consts := CL_ConstantInfo_indInfo cvS (CL_blockCapsAt p1 i isRec) :: env.consts;
     tables := env.tables|> = envI` by simp [Abbr`envI`, Abbr`caps`] >>
  asm_rewrite_tac [CL_consBlockInds_def] >> qexists_tac `mpOut` >>
  asm_rewrite_tac [] >> rpt strip_tac >>
  `FST mpOut n = FST mpI n` by
    (qpat_x_assum `!n. _ ==> FST mpOut n = FST mpI n` irule >> metis_tac [MEM]) >>
  `n <> cvS.name` by metis_tac [MEM] >>
  simp [] >> irule CL_Verify_acvalWith_ne >> metis_tac []
QED
