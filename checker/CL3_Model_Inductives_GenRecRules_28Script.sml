Theory CL3_Model_Inductives_GenRecRules_28
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRuleParams_2
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_GenRecRules_22
  CL3_Model_Inductives_GenRecRules_26
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genEqs_eq_R  Model_Inductives_GenRecRules.lean:2039 *)
Theorem CL_Model_genEqs_eq_R:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (fe1:CL_FEnv).
       CL_FEnv_ok fe1 ==>
       (!(env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
             CL_GenRecRun CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out (FST R)
               (FST (SND R))
               (FST (SND (SND R)))
               (FST (SND (SND (SND R))))
               (FST (SND (SND (SND (SND R)))))
               (FST (SND (SND (SND (SND (SND R))))))
               (FST (SND (SND (SND (SND (SND (SND R)))))))
               (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
               (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
             CL_ClassGenScoped
               (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
             CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
             (!(psi:CL_Name -> num).
                CL_Model_blockRecEqs (CL_Model_blockRecNCt (CL_tgtRs out)) (CL_tgtRs out)
                  (\(psi1:CL_Name -> num). CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi1)
                  (\(psi1:CL_Name -> num). CL_Model_tgtFdomsAV pp out (FST mpC) envC psi1)
                  (\(psi1:CL_Name -> num). CL_Model_tgtEsAV pp out (FST mpC) envC psi1)
                  (\(psi1:CL_Name -> num).
                     CL_Model_genIhsAV (FST mpC) envC (LENGTH (CL_tgtRs out))
                       (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out
                          R)
                       (FST (SND R))
                       psi1)
                  (\(psi1:CL_Name -> num). CL_Model_tgtMkAV pp out (FST mpC) envC psi1)
                  (\(x:CL_Name -> num).
                     CL_Model_genRbAV
                       (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out
                          R)
                       (FST (SND R)))
                  psi =
                  CL_Model_blockRecEqs (CL_Model_blockRecNCt (CL_tgtRs out)) (CL_tgtRs out)
                    (\(psi1:CL_Name -> num).
                       CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi1)
                    (\(psi1:CL_Name -> num). CL_Model_tgtFdomsAV pp out (FST mpC) envC psi1)
                    (\(psi1:CL_Name -> num). CL_Model_tgtEsAV pp out (FST mpC) envC psi1)
                    (\(psi1:CL_Name -> num).
                       CL_Model_genIhsR (FST mpC) envC (LENGTH (CL_tgtRs out)) out
                         (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block
                            out
                            R)
                         (FST (SND R))
                         psi1)
                    (\(psi1:CL_Name -> num). CL_Model_tgtMkAV pp out (FST mpC) envC psi1)
                    (\(x:CL_Name -> num).
                       CL_Model_genRbAV
                         (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block
                            out
                            R)
                         (FST (SND R)))
                    psi))))
Proof
  rpt strip_tac >> simp [CL_Model_blockRecEqs_def] >> irule CL_Model_blockIotaEqsAV_congr >> simp [] >> rpt strip_tac >> `?ctor rhs. oEL j (SND (SND (SND (EL c (CL_tgtRs out))))) = SOME ctor /\
              oEL j (FST (SND (EL c (CL_tgtRs out)))) = SOME rhs`
    by (mp_tac (CL_Model_tgtRule_exists |>
          Q.SPECL [`envC`, `FF`, `pp`, `CL_tgtRs out`] |> UNDISCH |>
          Q.SPEC `c` |> UNDISCH |> Q.SPEC `j` |> DISCH_ALL) >>
        asm_simp_tac bool_ss []) >>
  `oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))`
    by simp [oEL_EQ_EL] >>
  mp_tac (CL_Model_genIhsAV_eq_R |>
    Q.SPECL [`CL_CheckMode_verified`, `FF`, `fe1`] |> UNDISCH |>
    Q.SPECL [`env1`, `CL_mkFEnv envC`] |> UNDISCH |>
    Q.SPECL [`pp`, `nb`, `pos`, `block`, `out`, `R`] |> UNDISCH |> UNDISCH |>
    Q.SPECL [`c`, `EL c (CL_tgtRs out)`] |> UNDISCH |>
    Q.SPECL [`j`, `ctor`] |> UNDISCH |> Q.SPEC `rhs` |> UNDISCH |>
    Q.SPECL [`FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`,
              `envC`, `LENGTH (CL_tgtRs out)`, `psi`] |> DISCH_ALL) >>
  asm_simp_tac bool_ss [CL_FEnv_ok_mkFEnv]
QED

fun genrec_run_instance th =
    th |> Q.SPEC `L` |> UNDISCH |> Q.SPECL [`FF`, `fe1`] |> UNDISCH |>
    Q.SPECL [`env1`, `envC`, `pp`, `nb`, `pos`, `block`, `out`, `mpC`] |>
    UNDISCH |> Q.SPEC `R` |> UNDISCH
fun genrec_eq_at psi =
    genrec_run_instance CL_Model_genEqs_eq_R |> UNDISCH |> UNDISCH |> Q.SPEC psi

(* Lean: ConLeche.Model.genRecHeqB  Model_Inductives_GenRecRules.lean:2064 *)
Theorem CL_Model_genRecHeqB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (fe1:CL_FEnv).
       CL_FEnv_ok fe1 ==>
       (!(env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
             CL_GenRecRun CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out (FST R)
               (FST (SND R))
               (FST (SND (SND R)))
               (FST (SND (SND (SND R))))
               (FST (SND (SND (SND (SND R)))))
               (FST (SND (SND (SND (SND (SND R))))))
               (FST (SND (SND (SND (SND (SND (SND R)))))))
               (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
               (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
             CL_ClassGenScoped
               (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
             CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
             (!(psi:CL_Name -> num) (e:CL_Term_Term).
                MEM e
                  (CL_Model_blockRecEqs (CL_Model_blockRecNCt (CL_tgtRs out)) (CL_tgtRs out)
                     (\(psi1:CL_Name -> num).
                        CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi1)
                     (\(psi1:CL_Name -> num). CL_Model_tgtFdomsAV pp out (FST mpC) envC psi1)
                     (\(psi1:CL_Name -> num). CL_Model_tgtEsAV pp out (FST mpC) envC psi1)
                     (\(psi1:CL_Name -> num).
                        CL_Model_genIhsAV (FST mpC) envC (LENGTH (CL_tgtRs out))
                          (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block
                             out
                             R)
                          (FST (SND R))
                          psi1)
                     (\(psi1:CL_Name -> num). CL_Model_tgtMkAV pp out (FST mpC) envC psi1)
                     (\(x:CL_Name -> num).
                        CL_Model_genRbAV
                          (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block
                             out
                             R)
                          (FST (SND R)))
                     psi) ==>
                CL_Term_Term_bvarsBelow (LENGTH (CL_tgtRs out)) e))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  mp_tac (DISCH_ALL (genrec_eq_at `psi`)) >>
  asm_simp_tac bool_ss [] >> disch_then SUBST_ALL_TAC >>
  mp_tac (genrec_run_instance CL_Model_genRecHeqB_R |>
    UNDISCH |> UNDISCH |> Q.SPECL [`psi`, `e`] |> DISCH_ALL) >>
  asm_simp_tac bool_ss []
QED

(* Lean: ConLeche.Model.genRecHeqP  Model_Inductives_GenRecRules.lean:2079 *)
Theorem CL_Model_genRecHeqP:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (fe1:CL_FEnv).
       CL_FEnv_ok fe1 ==>
       (!(env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
             CL_GenRecRun CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out (FST R)
               (FST (SND R))
               (FST (SND (SND R)))
               (FST (SND (SND (SND R))))
               (FST (SND (SND (SND (SND R)))))
               (FST (SND (SND (SND (SND (SND R))))))
               (FST (SND (SND (SND (SND (SND (SND R)))))))
               (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
               (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
             CL_ClassGenScoped
               (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
             CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
             (!(s:(CL_Name -> num) -> num).
                (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                   oEL i (CL_tgtRs out) = SOME r ==>
                   (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                      (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==> s psi1 = s psi2)) ==>
                (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                   oEL j (CL_tgtRs out) = SOME r ==>
                   (!(i:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
                      oEL i (SND (SND (SND r))) = SOME ctor ==>
                      oEL i (FST (SND r)) = SOME rhs ==>
                      (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                         (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
                         CL_Model_tgtFdomsAV pp out (FST mpC) envC psi1 j i =
                           CL_Model_tgtFdomsAV pp out (FST mpC) envC psi2 j i /\
                         CL_Model_tgtEsAV pp out (FST mpC) envC psi1 j i =
                           CL_Model_tgtEsAV pp out (FST mpC) envC psi2 j i /\
                         CL_Model_tgtMkAV pp out (FST mpC) envC psi1 j i =
                           CL_Model_tgtMkAV pp out (FST mpC) envC psi2 j i))) ==>
                (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                   oEL i (CL_tgtRs out) = SOME r ==>
                   (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                      (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
                      s psi1 = s psi2 /\
                      CL_Model_blockRecEqs (CL_Model_blockRecNCt (CL_tgtRs out)) (CL_tgtRs out)
                        (\(psi:CL_Name -> num).
                           CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi)
                        (\(psi:CL_Name -> num). CL_Model_tgtFdomsAV pp out (FST mpC) envC psi)
                        (\(psi:CL_Name -> num). CL_Model_tgtEsAV pp out (FST mpC) envC psi)
                        (\(psi:CL_Name -> num).
                           CL_Model_genIhsAV (FST mpC) envC (LENGTH (CL_tgtRs out))
                             (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos
                                block
                                out
                                R)
                             (FST (SND R))
                             psi)
                        (\(psi:CL_Name -> num). CL_Model_tgtMkAV pp out (FST mpC) envC psi)
                        (\(x:CL_Name -> num).
                           CL_Model_genRbAV
                             (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos
                                block
                                out
                                R)
                             (FST (SND R)))
                        psi1 =
                        CL_Model_blockRecEqs (CL_Model_blockRecNCt (CL_tgtRs out)) (CL_tgtRs out)
                          (\(psi:CL_Name -> num).
                             CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi)
                          (\(psi:CL_Name -> num). CL_Model_tgtFdomsAV pp out (FST mpC) envC psi)
                          (\(psi:CL_Name -> num). CL_Model_tgtEsAV pp out (FST mpC) envC psi)
                          (\(psi:CL_Name -> num).
                             CL_Model_genIhsAV (FST mpC) envC (LENGTH (CL_tgtRs out))
                               (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos
                                  block
                                  out
                                  R)
                               (FST (SND R))
                               psi)
                          (\(psi:CL_Name -> num). CL_Model_tgtMkAV pp out (FST mpC) envC psi)
                          (\(x:CL_Name -> num).
                             CL_Model_genRbAV
                               (CL_GenRecRun_g CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos
                                  block
                                  out
                                  R)
                               (FST (SND R)))
                          psi2))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  mp_tac (DISCH_ALL (genrec_eq_at `psi1`)) >> asm_simp_tac bool_ss [] >>
  disch_then SUBST1_TAC >>
  mp_tac (DISCH_ALL (genrec_eq_at `psi2`)) >> asm_simp_tac bool_ss [] >>
  disch_then SUBST1_TAC >>
  ASSUM_LIST (fn hs =>
    let
      val th = genrec_run_instance CL_Model_genRecHeqP_R |> UNDISCH |>
        Q.SPEC `s` |> UNDISCH |> UNDISCH |> Q.SPECL [`i`, `r`] |> UNDISCH |>
        Q.SPECL [`psi1`, `psi2`] |> UNDISCH
    in
      ACCEPT_TAC (List.foldl (uncurry PROVE_HYP) th hs)
    end)
QED
