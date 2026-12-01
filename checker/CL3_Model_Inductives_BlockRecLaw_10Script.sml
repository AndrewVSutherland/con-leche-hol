Theory CL3_Model_Inductives_BlockRecLaw_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Env_Laws
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7
  CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.hrecP_ofR  Model_Inductives_BlockRecLaw.lean:1030 *)
Theorem CL_Model_hrecP_ofR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire).
          CL_RecRulesShape R rs fireOf ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
          (!(n:CL_Name).
             (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                MEM r rs ==> n <> (FST r).name) ==>
             acv n = FST mpC n) ==>
          (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L (CL_consBlockRecsR R q 0 rs envC) m3 ==>
             m3 = acv ==>
             (!(phi:CL_Name -> num) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j rs = SOME r ==>
                (!(i:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
                   oEL i (SND (SND (SND r))) = SOME ctor ==>
                   oEL i (FST (SND r)) = SOME rhs ==>
                   CL_Model_RecRuleLaw L (CL_consBlockRecsR R q 0 rs envC) m3 phi (FST r).name (FST r)
                     (CL_BlockShape_majorIdxAt q j)
                     (CL_BlockShape_rulePrefixAt q j)
                     (FST (R j r))
                     (<| ctor := (FST ctor).name ; nfields := SND ctor ; fire := fireOf j r ; rhs := rhs |> : CL_RecRule)))) ==>
          (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L (CL_consBlockRecsR R q 0 rs envC) m3 ==>
             m3 = acv ==>
             (!(phi:CL_Name -> num). CL_Model_RecRules L (CL_consBlockRecsR R q 0 rs envC) m3 phi))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    qspecl_then [`R`, `q`, `rs`, `envC`, `acv`, `mpC`] mp_tac
      (REWRITE_RULE [AND_IMP_INTRO]
        (MATCH_MP CL_Model_recRules_consBlockRecsR_of h))) >>
  asm_simp_tac bool_ss [] >>
  fs [CL_RecRulesShape_def] >>
  metis_tac []
QED
