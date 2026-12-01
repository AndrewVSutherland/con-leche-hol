Theory CL3_Model_Inductives_TargetNodeList_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Derive_Graphs CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT_SetTheory_Derive_LfpTuple CLT_Semantics_Sat CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_TargetNestKit_1 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_TargetNodePres_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_SetModel_UnionRec_1
  CL3_SetModel_NestRec_1 CL3_SetModel_NestRec_2 CL3_SetModel_NestRec_3 CL3_SetModel_NestRec_4
  CL3_Kernel_Inductives_RecCheck_1 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Model_Inductives_TargetNodeList_1 CL3_Model_Inductives_TargetNodeList_2
  CL3_Model_Inductives_TargetNodeList_3 CL3_Model_Inductives_TargetNodeList_4
  CL3_Model_Inductives_TargetNodeList_5 CL3_Model_Inductives_TargetNodeList_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.TgtNodeDyn  Model_Inductives_TargetNodeList.lean:182 *)
(* Structure with one data field (Adm) and proof fields: the value is Adm itself, the proof fields are this predicate. *)
Definition CL_Model_TgtNodeDyn_def:
  CL_Model_TgtNodeDyn (L:'V CL_SetTheory_ops)
    (FF:num)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ctx:CL_NestCtx)
    (d:'V CL_Model_BlockData)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (ns:CL_PosTree list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (Adm:num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) <=>
    (!(b:num). b < LENGTH ns + 1 ==>
       !(G:num -> num -> 'V -> 'V -> bool) (rho':num -> 'V). Adm b G rho' ==>
         (CL_Model_nlLive L envC mpC ctx d ns psi rho xs b) /\
         CL_Semantics_Sat L (REVERSE ((CL_Model_nlDb L envC mpC d ns b).params (CL_Model_nlpsi envC ns psi b))) rho' /\
         !(c:num). c < (CL_Model_nlDb L envC mpC d ns b).N ==>
           (CL_Model_LfpDatum_idx L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) rho') c = (CL_Model_LfpDatum_idx L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)) c) /\
    (!(b:num). b < LENGTH ns + 1 ==> (CL_Model_nlLive L envC mpC ctx d ns psi rho xs b) ==>
       !(G:num -> num -> 'V -> 'V -> bool).
         (!(b':num) (c:num) (t:'V) (y:'V).
            b' < LENGTH ns + 1 ==> (CL_Model_nlDp ns b') < (CL_Model_nlDp ns b) ==> c < (CL_Model_nlDb L envC mpC d ns b').N ==> (CL_Model_nlLive L envC mpC ctx d ns psi rho xs b') ==>
            L.Mem t ((CL_Model_LfpDatum_idx L (CL_Model_nlDb L envC mpC d ns b') (CL_Model_nlpsi envC ns psi b') (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b')) c) ==>
            L.Mem y (CL_SetTheory_app L ((CL_Model_LfpDatum_carrier L (CL_Model_nlDb L envC mpC d ns b') (CL_Model_nlpsi envC ns psi b') (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b')) c) t) ==>
            G b' c t y) ==>
         Adm b G (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)) /\
    (!(b:num). b < LENGTH ns + 1 ==>
       !(G:num -> num -> 'V -> 'V -> bool).
         (!(b':num) (c:num) (t:'V) (y:'V). G b' c t y ==>
            L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L (CL_Model_lfpSClause L (CL_Model_nlDb L envC mpC d ns b') (CL_Model_nlpsi envC ns psi b') (CL_Model_pinIdx L (CL_Model_nlDb L envC mpC d ns b') (CL_Model_nlpsi envC ns psi b') (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b') (CL_Model_nlLive L envC mpC ctx d ns psi rho xs b'))) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b') c) t)) ==>
         !(rho':num -> 'V). Adm b G rho' ==>
         !(Y:num -> 'V).
           CL_SetTheory_InTupleSpace L ((CL_Model_nlDb L envC mpC d ns b).w (CL_Model_nlpsi envC ns psi b)) (CL_Model_nlDb L envC mpC d ns b).N (CL_Model_LfpDatum_idx L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)) Y ==>
           CL_SetTheory_TupleLe L (CL_Model_nlDb L envC mpC d ns b).N (CL_Model_LfpDatum_idx L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)) Y (CL_Model_LfpDatum_carrier L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)) ==>
           !(t:'V) (c:num) (j:num) (fs:'V list). c < (CL_Model_nlDb L envC mpC d ns b).N ==>
             CL_Model_LfpDatum_HFits L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) rho' Y t c j fs ==>
             CL_Model_LfpDatum_HFits L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b) (CL_Model_LfpDatum_carrier L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)) t c j fs) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==>
       CL_Model_nlRel L (FST mpC) ctx d p out ns psi rho xs envC FF formerTys c b ==>
       CL_Model_tgtClsLive L d Dc cvc (FST mpC) envC p out psi rho xs c ==>
       !(t:'V) (j:num) (fs:'V list).
         L.Mem t ((CL_Model_LfpDatum_idx L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)) (CL_Model_tgtClsM mc p out c)) ==>
         CL_Model_LfpDatum_HFits L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b) (CL_Model_LfpDatum_carrier L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b) (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)) t (CL_Model_tgtClsM mc p out c) j fs ==>
         !(c':num) (t':'V) (y:'V). c' < LENGTH (CL_tgtRs out) ==>
           L.Mem t' (CL_Model_tgtClsIs L d Dc mc cvc (FST mpC) envC p out psi rho xs c') ==>
           L.Mem y (CL_SetTheory_app L (CL_Model_tgtClsCr L d Dc mc cvc (FST mpC) envC p out psi rho xs c') t') ==>
           call xs c j fs (CL_SetTheory_tagged L c' t' y) ==>
           ?(b':num). CL_Model_nlRel L (FST mpC) ctx d p out ns psi rho xs envC FF formerTys c' b' /\
             CL_Model_NodeLands L (LENGTH ns + 1) (CL_Model_nlDb L envC mpC d ns) (CL_Model_nlpsi envC ns psi)
               (CL_Model_nlFr L envC mpC ctx d ns psi rho xs) (CL_Model_nlDp ns) Adm b (CL_Model_tgtClsM mc p out c) t j fs b'
               (CL_Model_tgtClsM mc p out c') t' y)
End

(* Lean: ConLeche.Model.lfp_trans_self  Model_Inductives_TargetNodeList.lean:239 *)
Theorem CL_Model_lfp_trans_self:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num).
       CL_Model_LfpClause L acval D ==>
       (!(FF:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) FF ==>
          (!(Y:num -> 'V).
             CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi FF) Y ==>
             CL_SetTheory_TupleLe L D.N (CL_Model_LfpDatum_idx L D psi FF) Y
               (CL_Model_LfpDatum_carrier L D psi FF) ==>
             (!(t:'V) (c:num) (j:num) (fs:'V list).
                c < D.N ==>
                CL_Model_LfpDatum_HFits L D psi FF Y t c j fs ==>
                CL_Model_LfpDatum_HFits L D psi FF (CL_Model_LfpDatum_carrier L D psi FF) t c j fs))))
Proof
  rpt strip_tac >>
  `CL_SetTheory_InTupleSpace L (D.w psi) D.N
     (CL_Model_LfpDatum_idx L D psi FF) (CL_Model_LfpDatum_carrier L D psi FF)` by
    simp [CL_Model_LfpDatum_carrier_def, CL_SetTheory_lfpTuple_mem] >>
  metis_tac [CL_Model_LfpClause_fitsMono]
QED
