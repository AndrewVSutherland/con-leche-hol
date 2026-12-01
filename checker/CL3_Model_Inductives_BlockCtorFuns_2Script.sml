Theory CL3_Model_Inductives_BlockCtorFuns_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_SetTheory_Core CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_BlockCtorFuns_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockCtorFuns_of  Model_Inductives_BlockCtorFuns.lean:36 *)
Theorem CL_Model_blockCtorFuns_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal) (env1:CL_Env) (caps:CL_IndCaps) (ctorList:(CL_ConstantVal # num) list).
          CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvS caps) ==>
          cvS.levelParams = lps ==>
          (!(j:num) (ctor:CL_ConstantVal # num).
             oEL j ctorList = SOME ctor ==>
             (?(c:CL_ConstantVal # num) (sorts:CL_Level list).
                CL_SumCtorRun CL_CheckMode_verified FF env1 env TT lps nP nIdx resSort isProp large (FST c)
                  (SND ctor)
                  cvTa
                  (FST ctor)
                  sorts)) ==>
          (?(idxF:num -> CL_Expr list) (dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (srcsF:num -> num option list) (fvsPF:num -> CL_Expr list) (xFvsF:num -> CL_Expr list) (xrestF:num -> CL_Expr).
             !(j:num) (ctor:CL_ConstantVal # num).
               oEL j ctorList = SOME ctor ==>
               CL_Model_BlockCtorDataI L env (FST mp) TT lps (FST ctor) nP (SND ctor) nIdx resSort isProp
                 large
                 (idxF j)
                 (dsF j)
                 (esF j)
                 (srcsF j)
                 (fvsPF j)
                 (xFvsF j)
                 (xrestF j))))
Proof
  rpt strip_tac >>
  `!j. ?q:CL_Model_BlockCtorPick. !ctor.
     oEL j ctorList = SOME ctor ==>
     CL_Model_BlockCtorDataI L env (FST mp) TT lps (FST ctor) nP (SND ctor)
       nIdx resSort isProp large q.idxArgs q.ds q.Es q.srcs q.fvsP q.xFvs q.xrest` by
    (gen_tac >> Cases_on `oEL j ctorList` >- simp [] >>
     simp [] >>
     qpat_x_assum `!j ctor. _` (qspecl_then [`j`, `x`] mp_tac) >>
     simp [] >> rpt strip_tac >>
     mp_tac (Q.SPECL [`env`, `mp`]
       (UNDISCH (Q.SPEC `L` CL_Model_blockCtorData_of))) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`FF`, `TT`, `lps`, `nP`, `SND x`, `nIdx`,
       `resSort`, `isProp`, `large`, `FST c`, `cvS`, `cvTa`, `FST x`,
       `env1`, `caps`, `sorts`] mp_tac) >>
     simp [] >> rpt strip_tac >>
     qexists_tac `<|idxArgs := idxArgs; ds := ds; Es := Es; srcs := srcs;
                    fvsP := fvsP; xFvs := xFvs; xrest := xrest|>` >> simp []) >>
  qpat_x_assum `!j. ?q:CL_Model_BlockCtorPick. _`
    (X_CHOOSE_TAC ``pick:num -> CL_Model_BlockCtorPick`` o CONV_RULE SKOLEM_CONV) >>
  qexistsl_tac [`\j. (pick j).idxArgs`, `\j. (pick j).ds`, `\j. (pick j).Es`,
                `\j. (pick j).srcs`, `\j. (pick j).fvsP`, `\j. (pick j).xFvs`,
                `\j. (pick j).xrest`] >> simp []
QED
