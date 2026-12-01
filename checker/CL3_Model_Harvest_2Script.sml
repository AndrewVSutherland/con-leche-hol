Theory CL3_Model_Harvest_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Model_Env_Laws CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level
  CLT_SetModel_Ops CLT_SetTheory_Derive_TypeU CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Harvest_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natHeads_cons_fresh  Model_Harvest.lean:99 *)
Theorem CL_Model_natHeads_cons_fresh:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(cv:CL_ConstantVal) (mI:CL_IndCaps). c0 <> CL_ConstantInfo_indInfo cv mI) /\
          (!(cv:CL_ConstantVal) (a:num) (b:num) (iT:CL_Name). c0 <> CL_ConstantInfo_ctorInfo cv a b iT) ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
             (!(phi:CL_Name -> num).
                CL_Model_NatHeads L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi))))
Proof
  rpt strip_tac >> gvs [] >>
  rw [CL_Model_NatHeads_def] >>
  `CL_natLitSupported env` by metis_tac [CL_Model_natLitSupported_cons_back] >>
  `CL_natName <> CL_ConstantInfo_name c0 /\
   CL_natZeroName <> CL_ConstantInfo_name c0 /\
   CL_natSuccName <> CL_ConstantInfo_name c0` by
    (qpat_x_assum `CL_natLitSupported env` mp_tac >>
     simp [CL_natLitSupported_def] >>
     rpt strip_tac >>
     gvs [CL_natIndOk_def, CL_natZeroOk_def, CL_natSuccOk_def]) >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  qpat_x_assum `!phi. CL_Model_NatHeads _ _ _ phi` (mp_tac o Q.SPEC `phi`) >>
  simp [CL_Model_NatHeads_def, CL_Verify_acvalWith_ne]
QED
