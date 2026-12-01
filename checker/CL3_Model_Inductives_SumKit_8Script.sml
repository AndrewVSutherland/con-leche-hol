Theory CL3_Model_Inductives_SumKit_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_CoreDefs
  CLT_Verify_Denote_VClosed CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit
  CLT_Kernel_Level CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_EnvWF CLT_Model_Currency CLT_Verify_Denote
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_SetModel_TaggedSum_1 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Install_1 CL3_Model_Install_2
  CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Extend_Inversions_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_IndCons_1
  CL3_Model_IndCons_2 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_StructInstall_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.stageCtorGen  Model_Inductives_SumKit.lean:1000 *)
Theorem CL_Model_stageCtorGen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (TT:CL_Name) (FF:num) (lps:CL_Name list) (nP:num) (nF:num) (nIdx:num) (j:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (cvTa:CL_ConstantVal) (cvCa:CL_ConstantVal) (env0:CL_Env) (env1:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(sorts:CL_Level list).
          CL_SumCtorRun CL_CheckMode_verified FF env0 env1 TT lps nP nIdx resSort isProp large cvC nF cvTa
            cvCa
            sorts ==>
          CL_Env_findQ env cvCa.name = NONE ==>
          ~MEM cvCa.name CL_reservedBasisNames ==>
          CL_Expr_constsResolve env cvCa.type ==>
          cvTa.levelParams = lps ==>
          cvCa.levelParams = lps ==>
          (!(idxArgs:CL_Expr list) (ppsAll:(CL_Name -> num) -> CL_Term_Term list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list) (Fss:(CL_Name -> num) -> CL_Term_Term list list) (Ess:(CL_Name -> num) -> CL_Term_Term list list).
             CL_Model_FormerData L env (FST mp) cvTa (nP + nIdx) resSort ppsAll ==>
             CL_Model_CtorDataI L env (FST mp) TT lps cvCa nP nF nIdx resSort isProp large idxArgs ds Es
               srcs ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho ==>
                (!(bs:'V list).
                   CL_Semantics_SpineFit L rho (DROP nP (ds psi)) bs ==>
                   CL_Semantics_interp L (CL_Semantics_consList bs rho)
                     (CL_Model_ctorBodyAVI L env (FST mp) TT nP nF psi (Es psi)) =
                     CL_SetTheory_Tower_sumSet L (CL_Level_eval psi resSort)
                       (CL_Semantics_sumFibre L (CL_Level_eval psi resSort)
                          (CL_Semantics_consList (CL_Semantics_idxValsAt L rho (Es psi) bs) rho)
                          (CL_Semantics_rChains nIdx nIdx (Fss psi) (Ess psi))))) ==>
             (!(psi:CL_Name -> num). oEL j (Fss psi) = SOME (DROP nP (ds psi))) ==>
             (!(psi:CL_Name -> num). oEL j (Ess psi) = SOME (Es psi)) ==>
             (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                (!(q:CL_Name). MEM q lps ==> psi1 q = psi2 q) ==> Fss psi1 = Fss psi2) ==>
             (!(psi:CL_Name -> num) (Fs:CL_Term_Term list).
                MEM Fs (Fss psi) ==> CL_Semantics_DomsBelow nP Fs) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho <=>
                  CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
                CL_Semantics_SumFieldsOkB L (CL_Level_eval psi resSort) rho (Fss psi)) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
                (!(bs:'V list).
                   CL_Semantics_SpineFit L rho (DROP nP (ds psi)) bs ==>
                   CL_Semantics_SpineFit L rho (DROP nP (ppsAll psi))
                     (CL_Semantics_idxValsAt L rho (Es psi) bs))) ==>
             (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
                (CL_Model_EnvModel L
                   <| consts := (CL_ConstantInfo_ctorInfo cvCa nP nF TT :: env.consts) ;
                      tables := env.tables |>
                   (FST mp') /\
                 CL_Model_EnvModelM L
                   <| consts := (CL_ConstantInfo_ctorInfo cvCa nP nF TT :: env.consts) ;
                      tables := env.tables |>
                   (FST mp')
                   (SND mp')) /\
                FST mp' =
                  CL_Verify_acvalWith (FST mp) cvCa.name
                    (\(psi:CL_Name -> num).
                       CL_Semantics_sumMkAV (CL_Level_eval psi resSort) j (ds psi) (DROP nP (ds psi))
                         (CL_Semantics_uChains (Fss psi)))))))
Proof
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> rpt (disch_tac ORELSE gen_tac) >>
  `!psi rho. CL_Semantics_MkPreS L (CL_Level_eval psi resSort) j rho
       (DROP nP (ds psi)) (CL_Semantics_uChains (Fss psi))
       (CL_Model_ctorBodyAVI L env (FST mp) TT nP nF psi (Es psi))
       (TAKE nP (ds psi))` by
    (qpat_x_assum `CL_SetTheory L` (fn h =>
       mp_tac (Q.SPECL [`env`, `FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`] (MATCH_MP CL_Model_ctorWalksGen h))) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (mp_tac o Q.SPECL
       [`TT`, `lps`, `cvTa`, `cvCa`, `nP`, `nF`, `nIdx`, `j`, `resSort`,
        `isProp`, `large`, `idxArgs`, `ppsAll`, `ds`, `Es`, `srcs`, `Fss`, `Ess`]) >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >> simp []) >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_EnvWF <| consts := CL_ConstantInfo_ctorInfo cvCa nP nF TT :: env.consts;
               tables := env.tables |>` by
    (drule CL_SumCtorRun_envWF_cons >> disch_then (qspec_then `env` irule) >> simp []) >>
  `~CL_natOpName cvCa.name` by
    (qpat_x_assum `CL_SumCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o SIMP_RULE (srw_ss()) [CL_SumCtorRun_def]) >>
     metis_tac [CL_checkConstantVal_opName_false]) >>
  qpat_x_assum `CL_Model_CtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_CtorDataI_def]) >>
  qpat_x_assum `CL_Model_FormerData _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_FormerData_def]) >>
  qabbrev_tac `c0 = CL_ConstantInfo_ctorInfo cvCa nP nF TT` >>
  qabbrev_tac `A = \psi. CL_Semantics_sumMkAV (CL_Level_eval psi resSort) j
                         (ds psi) (DROP nP (ds psi)) (CL_Semantics_uChains (Fss psi))` >>
  `CL_ConstantInfo_name c0 = cvCa.name /\ CL_ConstantInfo_toConstantVal c0 = cvCa` by
    simp [Abbr `c0`, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  `!psi. CL_Verify_denote (CL_Verify_acvalWith (FST mp) cvCa.name A)
     <| consts := c0 :: env.consts; tables := env.tables |> psi 0 cvCa.type =
       SOME (CL_Semantics_mkPisAV (ds psi)
         (CL_Model_ctorBodyAVI L env (FST mp) TT nP nF psi (Es psi)))` by
    (gen_tac >>
     mp_tac (Q.SPECL [`env`, `FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`, `c0`, `A`] CL_Model_denote_cons_mono) >>
     simp [] >> disch_then (mp_tac o Q.SPECL [`cvCa.type`, `psi`, `0`]) >>
     simp [CL_Verify_constsBound_of_constsResolve]) >>
  qpat_assum `CL_SetTheory L` (fn h =>
    mp_tac (Q.SPECL [`env`, `mp`] (MATCH_MP CL_Model_declStep_preserves_of_ind_member_cons h))) >>
  impl_tac >- simp [] >>
  disch_then (mp_tac o Q.SPECL [`c0`, `A`]) >> simp [] >>
  impl_tac >- (disj2_tac >> qexistsl_tac [`cvCa`, `nP`, `nF`, `TT`] >> simp [Abbr `c0`]) >>
  impl_tac >-
    (sg `!psi. CL_Term_Term_Closed (A psi)` >-
       (gen_tac >>
        `CL_Semantics_DomsBelow 0 (ds psi)` by
          (qpat_assum `!p. CL_Semantics_DomsBelow 0 (ds p)`
            (ACCEPT_TAC o Q.SPEC `psi`)) >>
        `CL_Semantics_DomsBelow nP (DROP nP (ds psi))` by
          (qpat_assum `CL_Semantics_DomsBelow 0 (ds psi)`
            (fn h => ACCEPT_TAC (SIMP_RULE bool_ss [ADD_CLAUSES]
              (MATCH_MP (Q.SPECL [`0`, `ds psi`, `nP`] CL_Model_DomsBelow_drop) h)))) >>
        `!Fs'. MEM Fs' (CL_Semantics_uChains (Fss psi)) ==>
               CL_Semantics_DomsBelow nP Fs'` by
          (qpat_assum `!p Fs. MEM Fs (Fss p) ==> CL_Semantics_DomsBelow nP Fs`
             (fn h => ACCEPT_TAC (MATCH_MP
               (Q.SPECL [`nP`, `Fss psi`] CL_Semantics_uChains_below) (Q.SPEC `psi` h)))) >>
        `nP + LENGTH (DROP nP (ds psi)) = LENGTH (ds psi)` by
          (qpat_assum `!p. LENGTH (ds p) = nP + nF`
            (fn h => simp [Q.SPEC `psi` h, ADD_SUB2])) >>
        qpat_assum `CL_Semantics_DomsBelow 0 (ds psi)` (fn h0 =>
        qpat_assum `CL_Semantics_DomsBelow nP (DROP nP (ds psi))` (fn h1 =>
        qpat_assum `!Fs'. MEM Fs' (CL_Semantics_uChains (Fss psi)) ==>
                         CL_Semantics_DomsBelow nP Fs'` (fn hc =>
        qpat_assum `nP + LENGTH (DROP nP (ds psi)) = LENGTH (ds psi)` (fn hn =>
          let val th = SIMP_RULE bool_ss [ADD_CLAUSES] (Q.SPECL
            [`CL_Level_eval psi resSort`, `j`, `ds psi`, `DROP nP (ds psi)`,
             `CL_Semantics_uChains (Fss psi)`, `0`, `nP`] CL_Semantics_sumMkAV_below)
          in mp_tac (List.foldl (fn (h,t) => MATCH_MP t h) th [h0,h1,hc,hn]) end)))) >>
        simp [CL_Term_Term_Closed_def, Abbr `A`]) >>
     irule CL_Model_ConsHead_ofFresh >> simp [Abbr `c0`,
       CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
  impl_tac >-
    (rpt gen_tac >> strip_tac >>
     `ds psi1 = ds psi2` by
       (qpat_x_assum `!a b. (!q. MEM q cvCa.levelParams ==> a q = b q) ==>
                               ds a = ds b /\ Es a = Es b`
          (mp_tac o Q.SPECL [`psi1`, `psi2`]) >> simp []) >>
     `CL_Level_eval psi1 resSort = CL_Level_eval psi2 resSort` by
       (qpat_x_assum `!a b. (!q. MEM q cvTa.levelParams ==> a q = b q) ==>
                               ppsAll a = ppsAll b /\ CL_Level_eval a resSort = CL_Level_eval b resSort`
          (mp_tac o Q.SPECL [`psi1`, `psi2`]) >> simp []) >>
     `Fss psi1 = Fss psi2` by
       (qpat_x_assum `!a b. (!q. MEM q lps ==> a q = b q) ==> Fss a = Fss b`
          (mp_tac o Q.SPECL [`psi1`, `psi2`]) >> simp []) >>
     simp [Abbr `A`]) >>
  impl_tac >-
    (rpt gen_tac >>
     qpat_x_assum `!p r. CL_Semantics_MkPreS L (CL_Level_eval p resSort) j r
          (DROP nP (ds p)) (CL_Semantics_uChains (Fss p))
          (CL_Model_ctorBodyAVI L env (FST mp) TT nP nF p (Es p))
          (TAKE nP (ds p))`
       (mp_tac o Q.SPECL [`psi`, `rho`]) >>
     disch_then (fn h =>
       qpat_x_assum `CL_SetTheory L` (fn st =>
         mp_tac (MATCH_MP (MATCH_MP CL_Semantics_sumMkAV_wellDenoted st) h))) >>
     simp [Abbr `A`]) >>
  impl_tac >-
    (rpt gen_tac >>
     qpat_x_assum `!p r. CL_Semantics_MkPreS L (CL_Level_eval p resSort) j r
          (DROP nP (ds p)) (CL_Semantics_uChains (Fss p))
          (CL_Model_ctorBodyAVI L env (FST mp) TT nP nF p (Es p))
          (TAKE nP (ds p))`
       (mp_tac o Q.SPECL [`psi`, `rho`]) >>
     disch_then (fn h =>
       qpat_x_assum `CL_SetTheory L` (fn st =>
         mp_tac (MATCH_MP (MATCH_MP CL_Semantics_sumMkAV_mem st) h))) >>
     simp [Abbr `A`]) >>
  simp []
QED
