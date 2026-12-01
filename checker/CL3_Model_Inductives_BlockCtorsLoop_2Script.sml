Theory CL3_Model_Inductives_BlockCtorsLoop_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Env CLT_Kernel_CoreDefs
  CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3
  CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6
  CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_SetModel_TaggedSum_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_FixKit_1
  CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_4
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7
  CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10
  CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13
  CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16
  CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Inductives_BlockCtorsLoop_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockCtorsLoop  Model_Inductives_BlockCtorsLoop.lean:52 *)
Theorem CL_Model_blockCtorsLoop:
  !(L:'V CL_SetTheory_ops) (F:num) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level)
    (isProp:bool) (large:bool) (env0:CL_Env) (envI:CL_Env) (cvTa:CL_ConstantVal)
    (ctors:(CL_ConstantVal # num) list) (ctorList:(CL_ConstantVal # num) list)
    (sortss:CL_Level list list) (cvS:CL_ConstantVal).
    CL_SetTheory L ==>
    CL_SumCtorsRun CL_CheckMode_verified F env0 envI TT lps nP nIdx resSort isProp large cvTa ctors ctorList sortss ==>
    ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) ctorList) ==>
    cvTa.levelParams = lps ==>
    (!(ctor:CL_ConstantVal # num). MEM ctor ctorList ==> (FST ctor).levelParams = lps) ==>
    (!(ctor:CL_ConstantVal # num). MEM ctor ctorList ==> ~MEM (FST ctor).name CL_reservedBasisNames) ==>
    (!(ppsAll:(CL_Name -> num) -> CL_Term_Term list) (idxF:num -> CL_Expr list)
      (dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list)
      (srcsF:num -> num option list).
      (!(psi1:CL_Name -> num) (psi2:CL_Name -> num). (!(q:CL_Name). MEM q lps ==> psi1 q = psi2 q) ==>
         CL_Model_fssOf nP (CL_Model_ctorDataList dsF esF psi1 ctorList 0) =
         CL_Model_fssOf nP (CL_Model_ctorDataList dsF esF psi2 ctorList 0)) ==>
      (!(psi:CL_Name -> num) (Fs:CL_Term_Term list).
         MEM Fs (CL_Model_fssOf nP (CL_Model_ctorDataList dsF esF psi ctorList 0)) ==>
         CL_Semantics_DomsBelow nP Fs) ==>
      (!(j:num) (ctor:CL_ConstantVal # num). oEL j ctorList = SOME ctor ==>
         !(psi:CL_Name -> num) (rho:num -> 'V).
           CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho <=>
           CL_Semantics_Sat L (REVERSE (TAKE nP (dsF j psi))) rho) ==>
      (!(psi:CL_Name -> num) (rho:num -> 'V).
         CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho ==>
         CL_Semantics_SumFieldsOkB L (CL_Level_eval psi resSort) rho
           (CL_Model_fssOf nP (CL_Model_ctorDataList dsF esF psi ctorList 0))) ==>
      (!(j:num) (ctor:CL_ConstantVal # num). oEL j ctorList = SOME ctor ==>
         !(psi:CL_Name -> num) (rho:num -> 'V).
           CL_Semantics_Sat L (REVERSE (TAKE nP (dsF j psi))) rho ==>
           !(bs:'V list). CL_Semantics_SpineFit L rho (DROP nP (dsF j psi)) bs ==>
             CL_Semantics_SpineFit L rho (DROP nP (ppsAll psi))
               (CL_Semantics_idxValsAt L rho (esF j psi) bs)) ==>
      (!(Inv:CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> bool).
        (!(env':CL_Env) (m':CL_Name -> (CL_Name -> num) -> CL_Term_Term) (ctor:CL_ConstantVal # num)
           (A:(CL_Name -> num) -> CL_Term_Term) (mC:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
           CL_Model_EnvModel L env' m' ==>
           CL_Model_EnvModel L
             (<| consts := CL_ConstantInfo_ctorInfo (FST ctor) nP (SND ctor) TT :: env'.consts ; tables := env'.tables |> : CL_Env) mC ==>
           MEM ctor ctorList ==>
           CL_Env_findQ env' (FST ctor).name = NONE ==>
           mC = CL_Verify_acvalWith m' (FST ctor).name A ==>
           Inv env' m' ==>
           Inv (<| consts := CL_ConstantInfo_ctorInfo (FST ctor) nP (SND ctor) TT :: env'.consts ; tables := env'.tables |> : CL_Env) mC) ==>
        (!(caps:CL_IndCaps) (leafT:(CL_Name -> num) -> CL_Term_Term).
          (!(j:num) (ctor:CL_ConstantVal # num). oEL j ctorList = SOME ctor ==>
             !(psi:CL_Name -> num) (rho:num -> 'V).
               CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho ==>
               !(bs:'V list). CL_Semantics_SpineFit L rho (DROP nP (dsF j psi)) bs ==>
                 CL_Semantics_interp L (CL_Semantics_consList bs rho)
                   (CL_Term_Term_mkAppN (leafT psi) (CL_Model_paramBvars nP (SND ctor) ++ esF j psi)) =
                 CL_SetTheory_Tower_sumSet L (CL_Level_eval psi resSort)
                   (CL_Semantics_sumFibre L (CL_Level_eval psi resSort)
                      (CL_Semantics_consList (CL_Semantics_idxValsAt L rho (esF j psi) bs) rho)
                      (CL_Semantics_rChains nIdx nIdx
                         (CL_Model_fssOf nP (CL_Model_ctorDataList dsF esF psi ctorList 0))
                         (CL_Model_essOf (CL_Model_ctorDataList dsF esF psi ctorList 0))))) ==>
          (!(rest:(CL_ConstantVal # num) list) (k:num) (env:CL_Env)
             (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (!(i:num). oEL i rest = oEL (k + i) ctorList) ==>
             k + LENGTH rest = LENGTH ctorList ==>
             CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvS caps) ==>
             CL_Expr_constsResolve env cvTa.type ==>
             CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
             CL_Model_FormerData L env (FST mp) cvTa (nP + nIdx) resSort ppsAll ==>
             (!(psi:CL_Name -> num). FST mp TT psi = leafT psi) ==>
             CL_Model_ConsedAt L env (FST mp) TT lps nP nIdx resSort isProp large idxF dsF esF srcsF ctorList k ==>
             CL_Model_PendingAt L env (FST mp) TT lps nP nIdx resSort isProp large idxF dsF esF srcsF ctorList k ==>
             Inv env (FST mp) ==>
             ?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
               CL_Model_EnvModel L (CL_consSumCtors nP TT rest env) (FST mp') /\
               CL_Model_EnvModelM L (CL_consSumCtors nP TT rest env) (FST mp') (SND mp') /\
               CL_Env_findQ (CL_consSumCtors nP TT rest env) TT = SOME (CL_ConstantInfo_indInfo cvS caps) /\
               CL_Model_FormerData L (CL_consSumCtors nP TT rest env) (FST mp') cvTa (nP + nIdx) resSort ppsAll /\
               (!(psi:CL_Name -> num). FST mp' TT psi = leafT psi) /\
               CL_Model_ConsedAt L (CL_consSumCtors nP TT rest env) (FST mp') TT lps nP nIdx resSort isProp large
                 idxF dsF esF srcsF ctorList (LENGTH ctorList) /\
               Inv (CL_consSumCtors nP TT rest env) (FST mp')))))
Proof
  rpt gen_tac >> ntac 6 disch_tac >>
  rename1 `CL_SumCtorsRun CL_CheckMode_verified fuel env0 envI TT lps
    nP nIdx resSort isProp large cvTa ctors ctorList sortss` >>
  drule CL_Model_ctorsLoopAt >>
  disch_then (qspecl_then
    [`fuel`, `CL_Model_memberShapeI TT lps nP nIdx resSort isProp large`,
     `env0`, `envI`, `cvS`, `cvTa`, `ctors`, `ctorList`, `sortss`] mp_tac) >>
  asm_simp_tac (srw_ss()) [CL_Model_memberShapeI_def, CONJ_ASSOC] >>
  disch_tac >> rpt strip_tac >>
  first_x_assum (qspecl_then
    [`ppsAll`, `idxF`, `dsF`, `esF`, `srcsF`, `Inv`, `caps`, `leafT`,
     `rest`, `k`, `env`, `mp`] mp_tac) >>
  asm_simp_tac (srw_ss()) [] >>
  impl_tac >- first_assum ACCEPT_TAC >> simp []
QED
