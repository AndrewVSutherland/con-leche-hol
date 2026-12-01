Theory CL3_Model_Inductives_GenRecRules_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env CLT3_Kernel_FEnv CLT_Verify_Denote
  CLT_Semantics_Tower_TowerKit CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenRuleSyn_1
  CL3_Model_Inductives_GenRuleSyn_2 CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_4
  CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_GenRecRules_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genRuleTower  Model_Inductives_GenRecRules.lean:170 *)
Theorem CL_Model_genRuleTower:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(env1:CL_Env) (fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun mode FF fe1 env1 fe p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R)))
            (FST (SND (SND (SND R))))
            (FST (SND (SND (SND (SND R)))))
            (FST (SND (SND (SND (SND (SND R))))))
            (FST (SND (SND (SND (SND (SND (SND R)))))))
            (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
            (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j (CL_tgtRs out) = SOME r ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (SND (SND (SND r))) = SOME ctor ==>
                (!(rhs:CL_Expr).
                   oEL i (FST (SND r)) = SOME rhs ==>
                   (!(acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env3:CL_Env) (psi:CL_Name -> num) (Ra:CL_Term_Term).
                      CL_Verify_denote acv env3 psi 0 rhs = SOME Ra ==>
                      (?(lds:CL_Term_Term list) (A:CL_Term_Term).
                         Ra = CL_Semantics_mkLamsAV lds A /\
                         LENGTH lds = CL_BlockShape_rulePrefixAt p j + SND ctor)))))))
Proof
  rpt strip_tac >>
  qspecl_then [`mode`, `FF`, `fe1`, `env1`, `fe`, `p`, `nb`, `pos`, `block`, `out`, `R`]
    mp_tac CL_genRuleAt >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`j`, `r`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`i`, `ctor`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `rhs` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  qpat_x_assum `CL_ClassRecTyRun _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_ClassRecTyRun_def]) >>
  qpat_x_assum `CL_ClassRuleRun _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_ClassRuleRun_def]) >>
  qpat_x_assum `CL_Expr_stripLams _ rhs = SOME _` (fn th =>
    let val j = List.nth (fst (strip_forall (concl CL_Model_openLamsM_of_stripLams)), 2)
    in strip_assume_tac (MATCH_MP (INST [j |-> ``0:num``] (SPEC_ALL CL_Model_openLamsM_of_stripLams)) th) end) >>
  drule_all CL_Model_denote_openLamsM >> strip_tac >>
  qpat_x_assum `Ra = CL_Semantics_mkLamsAV _ _` (irule_at Any) >>
  drule CL_Model_openLamsM_length >>
  simp [CL_Model_readLamBs_length, CL_BlockShape_rulePrefixAt_def,
        CL_List_getD_def, CL_Option_getD_def] >>
  metis_tac []
QED
