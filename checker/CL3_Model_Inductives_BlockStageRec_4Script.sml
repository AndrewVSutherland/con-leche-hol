Theory CL3_Model_Inductives_BlockStageRec_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Kernel_Name
  CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Names CLT_Verify_EnvWF CL3_Kernel_Inductives_BlockInstall_1
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Extend_Recs_1 CL3_Semantics_IndBlockFacts_1 CL3_Verify_EnvPreds_1
  CL3_Verify_Denote_Pinned_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.swapShList_consBlockRecsR  Model_Inductives_BlockStageRec.lean:207 *)
Theorem CL_Model_swapShList_consBlockRecsR:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envA:CL_Env) (envB:CL_Env).
    CL_SwapShList envA.consts envB.consts ==>
    CL_SwapShList (CL_consBlockRecsBare q m (CL_Model_bareOf rs) envA).consts
      (CL_consBlockRecsR R q m rs envB).consts
Proof
  gen_tac >> gen_tac >> Induct_on `rs`
  >- simp [CL_Model_bareOf_def, CL_consBlockRecsBare_def, CL_consBlockRecsR_def]
  >> rpt gen_tac >> strip_tac
  >> simp [CL_Model_bareOf_def, CL_consBlockRecsBare_def, CL_consBlockRecsR_def]
  >> first_x_assum (irule o SIMP_RULE (srw_ss()) [CL_Model_bareOf_def])
  >> simp [CL_SwapShList_cons, CL_SwapPairSh_def]
QED

(* Lean: ConLeche.Model.recSwapFacts3  Model_Inductives_BlockStageRec.lean:222 *)
Theorem CL_Model_recSwapFacts3:
  !(envSelf:CL_Env) (env3:CL_Env) (cval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    CL_RecCtorsStored envSelf ==>
    CL_Verify_BasisPinnedTT envSelf cval ==>
    CL_ProjOkT envSelf ==>
    CL_SwapShList envSelf.consts env3.consts ==>
    env3.tables = envSelf.tables ==>
    CL_Semantics_SwapNResS envSelf env3 ==>
    (!(n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       CL_Env_findQ env3 n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       CL_Env_findQ envSelf n = SOME (CL_ConstantInfo_recInfo cv mI rP F []) ==>
       cv.name = n ==>
       (!(r:CL_RecRule).
          MEM r rules ==>
          (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
             CL_Env_findQ envSelf r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)))) ==>
    CL_RecCtorsStored env3 /\ CL_Verify_BasisPinnedTT env3 cval /\ CL_ProjOkT env3
Proof
  rpt strip_tac
  >> imp_res_tac CL_swapSh_findQ_corrEnv
  >> `CL_SwapCongr envSelf env3` by metis_tac [CL_SwapShList_congrEnv]
  >> `!x ci. (!cv mI rP isK rules. ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
             CL_Env_findQ envSelf x = SOME ci ==> CL_Env_findQ env3 x = SOME ci`
       by (fs [CL_SwapCongr_def] >> metis_tac [])
  >> `!x cvj cnP cnF iT.
           CL_Env_findQ env3 x = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) <=>
           CL_Env_findQ envSelf x = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)`
       by (rpt gen_tac >> qpat_x_assum `!n. CL_Env_findQ env3 n = CL_Env_findQ envSelf n \/ _`
             (qspec_then `x` strip_assume_tac) >> simp [])
  >- (rw [CL_RecCtorsStored_def]
      >> simp []
      >> qpat_x_assum `!n. CL_Env_findQ env3 n = CL_Env_findQ envSelf n \/ _`
           (qspec_then `n` strip_assume_tac)
      >> gvs [CL_RecCtorsStored_def]
      >> metis_tac [])
  >- (fs [CL_Verify_BasisPinnedTT_def]
      >> rpt strip_tac
      >> `CL_Env_findQ envSelf n = SOME ci` by
          (qpat_x_assum `!n. CL_Env_findQ env3 n = CL_Env_findQ envSelf n \/ _`
             (qspec_then `n` strip_assume_tac)
           >> gvs [CL_Semantics_SwapNResS_def]
           >> metis_tac [])
      >> metis_tac [CL_Verify_PinLinked_mono])
  >> fs [CL_ProjOkT_def]
  >> rpt strip_tac
  >> irule CL_TableHead_mono
  >> qexists_tac `envSelf`
  >> metis_tac [CL_SwapCongr_tableEq]
QED

(* Lean: ConLeche.Model.find?_consBlockRecsBare_of_ne  Model_Inductives_BlockStageRec.lean:289 *)
Theorem CL_Model_findQ_consBlockRecsBare_of_ne:
  !(q:CL_BlockShape) (n:CL_Name) (m:num) (ls:(CL_ConstantVal # num) list) (env:CL_Env).
    (!(r:CL_ConstantVal # num). MEM r ls ==> n <> (FST r).name) ==>
    CL_Env_findQ (CL_consBlockRecsBare q m ls env) n = CL_Env_findQ env n
Proof
  gen_tac >> gen_tac >> Induct_on `ls`
  >- simp [CL_consBlockRecsBare_def]
  >> rpt gen_tac >> rename1 `CL_consBlockRecsBare _ _ (h::ls) env`
  >> PairCases_on `h` >> Cases_on `env`
  >> rw [CL_consBlockRecsBare_def]
  >> simp [CL_Env_findQ_cons, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
           EQ_SYM_EQ]
  >> `!r. MEM r ls ==> n <> (FST r).name` by metis_tac [MEM]
  >> `h0.name <> n` by metis_tac [MEM, FST]
  >> fs [CL_Env_findQ_cons, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
  >> simp [CL_Env_findQ_def]
QED

(* Lean: ConLeche.Model.find?_consBlockRecsR_keep  Model_Inductives_BlockStageRec.lean:315 *)
Theorem CL_Model_findQ_consBlockRecsR_keep:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env).
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
    (!(n:CL_Name) (c:CL_ConstantInfo).
       CL_Env_findQ envC n = SOME c ==> CL_Env_findQ (CL_consBlockRecsR R q 0 rs envC) n = SOME c)
Proof
  rpt strip_tac
  >> `!r. MEM r rs ==> n <> (FST r).name` by metis_tac [NOT_SOME_NONE]
  >> drule (Q.SPECL [`R`,`q`,`n`,`0`,`rs`,`envC`] CL_findQ_consBlockRecsR_of_ne)
  >> simp []
QED

(* Lean: ConLeche.Model.findProj?_consBlockRecsR  Model_Inductives_BlockStageRec.lean:325 *)
Theorem CL_Model_findProjQ_consBlockRecsR:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env).
    CL_EnvWF envC ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
    (!(sn:CL_Name) (i:num).
       CL_Env_findProjQ (CL_consBlockRecsR R q 0 rs envC) sn i = CL_Env_findProjQ envC sn i)
Proof
  rpt gen_tac >> strip_tac >> strip_tac
  >> irule CL_EnvWF_findProjQ_extend
  >> simp [CL_consBlockRecsR_tables]
  >> gen_tac >> Cases_on `CL_Env_findQ envC n` >> simp []
  >> metis_tac [CL_Model_findQ_consBlockRecsR_keep, IS_SOME_EXISTS]
QED

Theorem block_rec_find_cons[local]:
  !c env n.
    CL_Env_findQ <|consts := c :: env.consts; tables := env.tables|> n =
    if CL_ConstantInfo_name c = n then SOME c else CL_Env_findQ env n
Proof
  simp [CL_Env_findQ_def, FIND_thm]
QED

(* Lean: ConLeche.Model.find?_consBlockRecsR_inv  Model_Inductives_BlockStageRec.lean:343 *)
Theorem CL_Model_findQ_consBlockRecsR_inv:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env) (n:CL_Name) (ci:CL_ConstantInfo).
    CL_Env_findQ (CL_consBlockRecsR R q m rs env) n = SOME ci ==>
    CL_Env_findQ env n = SOME ci \/
    (?(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL j rs = SOME r /\
       n = (FST r).name /\
       ci =
         CL_ConstantInfo_recInfo (FST r) (CL_BlockShape_majorIdxAt q (m + j))
           (CL_BlockShape_rulePrefixAt q (m + j))
           (FST (R (m + j) r))
           (SND (R (m + j) r)))
Proof
  gen_tac >> gen_tac >> Induct_on `rs`
  >- simp [CL_consBlockRecsR_def]
  >> rpt gen_tac >> rename1 `CL_consBlockRecsR _ _ _ (h::rs) _`
  >> simp [CL_consBlockRecsR_def] >> strip_tac
  >> first_x_assum drule >> strip_tac
  >- (fs [Once block_rec_find_cons, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
      >> Cases_on `(FST h).name = n` >> gvs []
      >> disj2_tac >> qexistsl_tac [`0`,`h`]
      >> simp [Once oEL_def])
  >> disj2_tac >> qexistsl_tac [`j + 1`,`r`]
  >> fs [Once oEL_def, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Model.find?_consBlockRecsBare_keep  Model_Inductives_BlockStageRec.lean:368 *)
Theorem CL_Model_findQ_consBlockRecsBare_keep:
  !(q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env).
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
    (!(n:CL_Name) (c:CL_ConstantInfo).
       CL_Env_findQ envC n = SOME c ==>
       CL_Env_findQ (CL_consBlockRecsBare q 0 (CL_Model_bareOf rs) envC) n = SOME c)
Proof
  rpt strip_tac
  >> `!x. MEM x (CL_Model_bareOf rs) ==> n <> (FST x).name`
     by metis_tac [CL_Model_mem_bareOf, NOT_SOME_NONE]
  >> drule (Q.SPECL [`q`,`n`,`0`,`CL_Model_bareOf rs`,`envC`]
              CL_Model_findQ_consBlockRecsBare_of_ne)
  >> simp []
QED

(* Lean: ConLeche.Model.recCtorsHead_consBlockRecsR  Model_Inductives_BlockStageRec.lean:381 *)
Theorem CL_Model_recCtorsHead_consBlockRecsR:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env) (fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire).
    CL_RecRulesShape R rs fireOf ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==>
       (!(ctor:CL_ConstantVal # num).
          MEM ctor (SND (SND (SND r))) ==>
          (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
             CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)))) ==>
    (!(n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       CL_Env_findQ (CL_consBlockRecsR R q 0 rs envC) n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       CL_Env_findQ (CL_consBlockRecsBare q 0 (CL_Model_bareOf rs) envC) n =
         SOME (CL_ConstantInfo_recInfo cv mI rP F []) ==>
       cv.name = n ==>
       (!(r:CL_RecRule).
          MEM r rules ==>
          (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
             CL_Env_findQ (CL_consBlockRecsBare q 0 (CL_Model_bareOf rs) envC) r.ctor =
               SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT))))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac
  >> drule (Q.SPECL [`q`,`rs`,`envC`] CL_Model_findQ_consBlockRecsBare_keep)
  >> strip_tac >> rpt strip_tac
  >> qpat_x_assum `CL_Env_findQ (CL_consBlockRecsR _ _ _ _ _) _ = SOME _`
       (strip_assume_tac o MATCH_MP CL_Model_findQ_consBlockRecsR_inv)
  >- (`CL_Env_findQ (CL_consBlockRecsBare q 0 (CL_Model_bareOf rs) envC) n =
       SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)` by metis_tac []
      >> gvs [])
  >> gvs [CL_RecRulesShape_def]
  >> first_x_assum (drule_then drule) >> strip_tac
  >> `MEM r' rs` by metis_tac [oEL_EQ_EL, EL_MEM]
  >> `MEM ctor (SND (SND (SND r')))` by metis_tac [oEL_EQ_EL, EL_MEM]
  >> gvs [] >> metis_tac []
QED
