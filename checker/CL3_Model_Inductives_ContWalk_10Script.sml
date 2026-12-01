Theory CL3_Model_Inductives_ContWalk_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Env CLT_Rules_Rel CLT_Kernel_Level CL_Kernel_Name_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3
  CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5 CL3_Verify_Inductives_PosDerivInv_6
  CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.grpCtors_found  Model_Inductives_ContWalk.lean:612 *)
Theorem CL_Model_grpCtors_found:
  !(env:CL_Env) (D:'V CL_Model_LfpDatum) (ctx:CL_NestCtx) (us:CL_Level list) (hi:num) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
    CL_Model_GrpWf env ctx D hi us ds grp ==>
    (!(c:num).
       c < D.k ==>
       (?(nP':num) (L:(CL_ConstantVal # num) list).
          CL_nestContainer ctx (CL_Model_LfpDatum_member D c) = SOME (nP', L) /\
          LENGTH L = D.nctors c /\
          (!(j:num).
             j < LENGTH L ==>
             (?(iT:CL_Name).
                CL_Env_findQ env (D.ctorName c j) =
                  SOME (CL_ConstantInfo_ctorInfo (FST (EL j L)) nP' (SND (EL j L)) iT))))) ==>
    (!(ctors:(CL_ConstantVal # num) list).
       CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors ==>
       (!(x:CL_ConstantVal # num).
          MEM x ctors ==>
          (?(c:num) (j:num).
             CL_Model_InGrp D grp c /\
             j < D.nctors c /\
             (?(iT:CL_Name).
                CL_Env_findQ env (D.ctorName c j) =
                  SOME (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT)))))
Proof
  rpt strip_tac
  >> drule_then (strip_assume_tac o CONJUNCT1) CL_groupCtors_spec
  >> qpat_x_assum `!x. MEM x ctors ==> _` (qspec_then `x` mp_tac)
  >> (impl_tac >- (first_assum ACCEPT_TAC))
  >> (strip_tac >| [ALL_TAC, fs []])
  >> qpat_x_assum `MEM c (MAP _ grp)`
       (qx_choose_then `p` strip_assume_tac o SIMP_RULE bool_ss [MEM_MAP, BETA_THM])
  >> qpat_x_assum `CL_Model_GrpWf _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_GrpWf_def])
  >> `?g. g < D.k /\ c = CL_Model_LfpDatum_member D g` by metis_tac []
  >> qpat_x_assum `!c. c < D.k ==> _` (qspec_then `g` mp_tac)
  >> (impl_tac >- (first_assum ACCEPT_TAC))
  >> strip_tac
  >> qpat_x_assum `MEM x L` (strip_assume_tac o REWRITE_RULE [MEM_EL])
  >> qexistsl_tac [`g`, `n`]
  >> gvs [CL_Model_InGrp_def]
  >> metis_tac [MEM_MAP]
QED

(* Lean: ConLeche.Model.grpCtor_found  Model_Inductives_ContWalk.lean:640 *)
Theorem CL_Model_grpCtor_found:
  !(env:CL_Env) (D:'V CL_Model_LfpDatum) (ctx:CL_NestCtx) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
    (!(c:num).
       c < D.k ==>
       (?(nP':num) (L:(CL_ConstantVal # num) list).
          CL_nestContainer ctx (CL_Model_LfpDatum_member D c) = SOME (nP', L) /\
          LENGTH L = D.nctors c /\
          (!(j:num).
             j < LENGTH L ==>
             (?(iT:CL_Name).
                CL_Env_findQ env (D.ctorName c j) =
                  SOME (CL_ConstantInfo_ctorInfo (FST (EL j L)) nP' (SND (EL j L)) iT))))) ==>
    (!(ctors:(CL_ConstantVal # num) list).
       CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors ==>
       (!(g:num) (j:num).
          CL_Model_InGrp D grp g ==>
          j < D.nctors g ==>
          (?(x:CL_ConstantVal # num).
             MEM x ctors /\
             (?(iT:CL_Name).
                CL_Env_findQ env (D.ctorName g j) =
                  SOME (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT)))))
Proof
  rpt strip_tac
  >> fs [CL_Model_InGrp_def]
  >> drule_then (strip_assume_tac o CONJUNCT2) CL_groupCtors_spec
  >> qpat_x_assum `!c. c < D.k ==> _` (qspec_then `g` mp_tac)
  >> (impl_tac >- (first_assum ACCEPT_TAC))
  >> strip_tac
  >> qpat_x_assum `!c. MEM c (MAP _ grp) ==> _`
       (qspec_then `CL_Model_LfpDatum_member D g` mp_tac)
  >> (impl_tac >- (first_assum ACCEPT_TAC))
  >> strip_tac
  >> qexists_tac `EL j L`
  >> gvs []
  >> metis_tac [EL_MEM]
QED
