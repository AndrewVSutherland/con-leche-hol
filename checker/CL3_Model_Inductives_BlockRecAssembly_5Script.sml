Theory CL3_Model_Inductives_BlockRecAssembly_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Inductives_BlockRecAssembly_1 CL3_Model_Inductives_BlockRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_3 CL3_Model_Inductives_BlockRecAssembly_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockRecLeafOk.stored  Model_Inductives_BlockRecAssembly.lean:195 *)
Theorem CL_Model_BlockRecLeafOk_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list).
          CL_Model_BlockRecLeafOk L envC (FST mpC) rs s eqs ==>
          ALL_DISTINCT
            (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
               rs) ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==>
             (!(psi:CL_Name -> num).
                CL_Term_Term_Closed (CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi)) /\
             (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
                CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi1 =
                  CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi2) /\
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_WellDenoted L rho
                  (CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >> gen_tac >> disch_tac >>
  qpat_x_assum ‘MEM r rs’ (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  ‘oEL n rs = SOME r’ by simp [oEL_THM] >>
  ‘!psi. CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi =
          CL_Model_blockRecLeafAV (FST mpC) envC rs s eqs psi n’ by
    metis_tac [CL_Model_blockRecAcv_at, CL_Model_blockRecLeafAV_def] >>
  asm_rewrite_tac [] >>
  fs [CL_Model_BlockRecLeafOk_def] >> metis_tac []
QED
