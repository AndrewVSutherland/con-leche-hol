Theory CL3_Model_Inductives_BlockRecAssembly_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.recStage_rhsInfer  Model_Inductives_BlockRecAssembly.lean:49 *)
Theorem CL_Model_recStage_rhsInfer:
  !(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
    CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==>
       (!(rhsA:CL_Expr).
          MEM rhsA (FST (SND r)) ==>
          (?(tyR:CL_Expr).
             CL_inferTypeCore CL_CheckMode_verified F
               (CL_consBlockRecsBare p 0
                  (MAP
                     (\(r1:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                        (FST r1, FST (SND (SND r1))))
                     rs)
                  envC)
               FF
               0
               rhsA =
               CL_Except_ok tyR)))
Proof
  rw [CL_RecStageG_def] >>
  `?c. oEL c rs = SOME r` by metis_tac [MEM_EL, oEL_EQ_EL] >>
  drule CL_RecStage_ruleOutOf >>
  disch_then (qspecl_then [`c`, `r`] mp_tac) >> simp [] >>
  disch_then (qspec_then `rhsA` mp_tac) >>
  simp [CL_RuleOutOk_def] >> metis_tac []
QED
