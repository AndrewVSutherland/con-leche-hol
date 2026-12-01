Theory CL3_Model_Inductives_BlockStageCtors_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CL_T3TeleS CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Semantics_Sat CLT_SetTheory_Derive_Tg CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_3
  CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_14
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_SetModel_Access_1 CL3_SetModel_Access_3 CL3_SetModel_Access_5
  CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_EnvWF_2 CL3_Model_Inductives_FixKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockCtorsCore  Model_Inductives_BlockStageCtors.lean:45 *)
Definition CL_Model_BlockCtorsCore_def:
  (CL_Model_BlockCtorsCore : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> 'V CL_Model_BlockData -> CL_Name list -> CL_ConstantVal list -> CL_BlockShape -> bool -> (num -> (CL_Name -> num) -> CL_Term_Term) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m':CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (lps:CL_Name list)
    (formersAll:CL_ConstantVal list)
    (p1:CL_BlockShape)
    (isRec:bool)
    (A:num -> (CL_Name -> num) -> CL_Term_Term)
    (nc:num) <=>
    (!(c:num) (cvTb:CL_ConstantVal).
       oEL c formersAll = SOME cvTb ==>
       CL_Model_FormerInEnv L env m' cvTb (CL_blockCapsAt p1 c isRec) /\
       CL_Expr_constsResolve env cvTb.type /\
       (!(psi:CL_Name -> num). m' cvTb.name psi = A c psi) /\
       CL_Model_FormerData L env m' cvTb (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort (d.ppsM c)) /\
    (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
       oEL j (d.ctorsM c) = SOME ctor ==>
       CL_Expr_constsResolve env (FST ctor).type /\
       (!(e:CL_Expr). MEM e (d.idxF c j) ==> CL_Expr_constsResolve env e) /\
       CL_Model_BlockCtorDataI L env m' (CL_Model_BlockData_memberName d c) lps (FST ctor) d.nP (SND ctor)
         (CL_Model_BlockData_nIdxAt d c)
         d.resSort
         d.isProp
         d.large
         (d.idxF c j)
         (d.dsF c j)
         (d.esF c j)
         (d.srcsF c j)
         (d.fvsPF c j)
         (d.xFvsF c j)
         (d.xrestF c j) /\
       CL_Model_BlockAbsRead L env m' d lps c j ctor) /\
    (!(c:num).
       c < nc ==>
       (!(j:num) (ctor:CL_ConstantVal # num).
          oEL j (d.ctorsM c) = SOME ctor ==>
          CL_Env_findQ env (FST ctor).name =
            SOME (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) (CL_Model_BlockData_memberName d c)) /\
          (FST ctor).levelParams = lps /\
          (!(psi:CL_Name -> num).
             m' (FST ctor).name psi =
               CL_Semantics_sumMkAV (CL_Model_BlockData_w d psi) j (d.dsF c j psi)
                 (DROP d.nP (d.dsF c j psi))
                 (CL_Semantics_uChains (CL_Model_BlockData_Fss d c psi)))))
End

(* Lean: ConLeche.Model.BlockNamesOk  Model_Inductives_BlockStageCtors.lean:74 *)
Definition CL_Model_BlockNamesOk_def:
  (CL_Model_BlockNamesOk : 'V CL_Model_BlockData -> CL_ConstantVal list -> bool) (d:'V CL_Model_BlockData)
    (formersAll:CL_ConstantVal list) <=>
    (!(c:num) (cvTb:CL_ConstantVal).
       oEL c formersAll = SOME cvTb ==> CL_Model_BlockData_memberName d c = cvTb.name) /\
    (!(c:num) (j:num) (ctor:CL_ConstantVal # num). oEL j (d.ctorsM c) = SOME ctor ==> c < LENGTH formersAll) /\
    LENGTH formersAll = d.k
End

(* Lean: ConLeche.Model.BlockCtorsCore.cons  Model_Inductives_BlockStageCtors.lean:81 *)
Theorem CL_Model_BlockCtorsCore_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(TT:CL_Name) (env:CL_Env) (m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m' ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formersAll:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term) (nc:num).
          CL_Model_BlockNamesOk d formersAll ==>
          CL_Model_BlockCtorsCore L env m' d lps formersAll p1 isRec A nc ==>
          (!(ctor:CL_ConstantVal # num) (B:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (FST ctor).name = NONE ==>
             (!(mC:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L
                  <| consts := (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) TT :: env.consts) ;
                     tables := env.tables |>
                  mC ==>
                mC = CL_Verify_acvalWith m' (FST ctor).name B ==>
                CL_Model_BlockCtorsCore L
                  <| consts := (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) TT :: env.consts) ;
                     tables := env.tables |>
                  mC
                  d
                  lps
                  formersAll
                  p1
                  isRec
                  A
                  nc))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum ‘mC = _’ SUBST_ALL_TAC >>
  qabbrev_tac ‘c0 = CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) TT’ >>
  ‘CL_ConstantInfo_name c0 = (FST ctor).name’ by
    simp [Abbr ‘c0’, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  ‘CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE’ by asm_rewrite_tac [] >>
  fs [CL_Model_BlockNamesOk_def, CL_Model_BlockCtorsCore_def] >>
  ‘!c cv. oEL c formersAll = SOME cv ==> cv.name <> (FST ctor).name’ by
    (rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs [CL_Model_FormerInEnv_def]) >>
  ‘!c j co. oEL j (d.ctorsM c) = SOME co ==> CL_Model_BlockData_memberName d c <> (FST ctor).name’ by
    (rpt gen_tac >> disch_tac >>
     ‘c < LENGTH formersAll’ by (qpat_x_assum ‘!c j ctor. _ ==> c < LENGTH _’ drule >> simp []) >>
     ‘oEL c formersAll = SOME (EL c formersAll)’ by simp [listTheory.oEL_THM] >>
     qpat_x_assum ‘!c cvTb. _ ==> CL_Model_BlockData_memberName _ _ = _’ (drule_then SUBST1_TAC) >>
     qpat_x_assum ‘!c cv. _ ==> _ <> _’ drule >> simp []) >>
  rpt conj_tac >> rpt gen_tac >> disch_tac
  >- (qpat_x_assum ‘!c cvTb. _ ==> CL_Model_FormerInEnv _ _ _ _ _ /\ _’ (drule_then strip_assume_tac) >>
      rpt conj_tac
      >- (qpat_x_assum ‘CL_ConstantInfo_name c0 = _’ (fn th => assume_tac th >> REWRITE_TAC [GSYM th]) >> irule CL_Model_FormerInEnv_cross >> rpt (first_assum (irule_at Any)) >> simp [] >>
          qexists_tac ‘B’ >> simp [])
      >- (irule CL_Expr_constsResolve_mono >> simp [])
      >- (‘cvTb.name <> (FST ctor).name’ by (qpat_x_assum ‘!c cv. _ ==> _ <> _’ drule >> simp []) >>
          simp [CL_Verify_acvalWith_ne])
      >- (qpat_x_assum ‘CL_ConstantInfo_name c0 = _’ (fn th => assume_tac th >> REWRITE_TAC [GSYM th]) >> irule CL_Model_FormerData_cross >> rpt (first_assum (irule_at Any)) >>
          simp [CL_Verify_constsBound_of_constsResolve] >> qexists_tac ‘B’ >> simp []))
  >- (qpat_x_assum ‘!c j ctor. _ ==> CL_Expr_constsResolve _ _ /\ _’ (drule_then strip_assume_tac) >>
      rpt conj_tac
      >- (irule CL_Expr_constsResolve_mono >> simp [])
      >- (rpt strip_tac >> irule CL_Expr_constsResolve_mono >> simp [])
      >- (qpat_x_assum ‘CL_ConstantInfo_name c0 = _’ (fn th => assume_tac th >> REWRITE_TAC [GSYM th]) >> irule CL_Model_BlockCtorDataI_cross >> rpt (first_assum (irule_at Any)) >>
          simp [CL_Verify_constsBound_of_constsResolve] >>
          qexists_tac ‘B’ >> simp [] >> qpat_x_assum ‘!c j co. _ ==> _ <> _’ drule >> simp [])
      >- (qpat_x_assum ‘CL_ConstantInfo_name c0 = _’ (fn th => assume_tac th >> REWRITE_TAC [GSYM th]) >> irule CL_Model_BlockAbsRead_cross >> rpt (first_assum (irule_at Any)) >>
          simp [CL_Verify_constsBound_of_constsResolve] >> qexists_tac ‘B’ >> simp []))
  >- (rpt gen_tac >> disch_tac >>
      qpat_x_assum ‘!c. c < nc ==> _’ (drule_then (drule_then strip_assume_tac)) >> rpt conj_tac
      >- (irule CL_Env_findQ_cons_of_fresh >> simp [])
      >- simp []
      >- (‘(FST ctor').name <> (FST ctor).name’ by (strip_tac >> gvs []) >>
          simp [CL_Verify_acvalWith_ne]))
QED
