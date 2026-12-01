Theory CL3_Model_Inductives_TargetNodePres_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_Term_Syntax CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT_Semantics_Sat CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1 CLT_SetTheory_Derive_Sep CL_SetTheory_Derive_Sep_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_SetModel_NestRec_1 CL3_SetModel_NestRec_2 CL3_SetModel_NestRec_3 CL3_SetModel_NestRec_4
  CL3_Model_Inductives_TargetNestKit_1 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_SetModel_UnionRec_1 CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Kernel_Inductives_RecCheck_1 CL3_SetModel_NestRecCls_1
  CL3_Model_Inductives_BlockRecGraph_1 CL3_Model_Inductives_TargetClassRows_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.NodeLands  Model_Inductives_TargetNodePres.lean:62 *)
Definition CL_Model_NodeLands_def:
  CL_Model_NodeLands (L:'V CL_SetTheory_ops) (nC:num) (Db:num -> 'V CL_Model_LfpDatum) (psib:num -> CL_Name -> num)
    (frb:num -> num -> 'V) (dp:num -> num)
    (Adm:num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool)
    (b:num) (m:num) (t:'V) (j:num) (fs:'V list) (b':num) (m':num) (t':'V) (y:'V) <=>
    !(G:num -> num -> 'V -> 'V -> bool) (rho:num -> 'V).
      Adm b G rho ==>
      !(Y:num -> 'V).
        CL_SetTheory_InTupleSpace L ((Db b).w (psib b)) (Db b).N (CL_Model_LfpDatum_idx L (Db b) (psib b) (frb b)) Y ==>
        CL_Model_LfpDatum_HFits L (Db b) (psib b) rho Y t m j fs ==>
        ((b' = b /\ L.Mem y (CL_SetTheory_app L (Y m') t')) \/ G b' m' t' y \/
         (dp b < dp b' /\ b' < nC /\
          ?(rho':num -> 'V).
            Adm b' (CL_SetTheory_addOwn L G b (Db b).N (CL_Model_LfpDatum_idx L (Db b) (psib b) (frb b)) Y) rho' /\
            L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L (CL_Model_lfpSClause L (Db b') (psib b') (CL_Model_LfpDatum_idx L (Db b') (psib b') (frb b'))) rho' m') t')))
End

(* Lean: ConLeche.Model.TgtNodePres  Model_Inductives_TargetNodePres.lean:89 *)
Definition CL_Model_TgtNodePres_def:
  CL_Model_TgtNodePres (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)) <=>
    (!(b:num). b < (FST P) ==> (FST (SND (SND (SND (SND (SND P)))))) b < (FST (SND (SND (SND (SND (SND (SND P)))))))) /\
    (!(b:num). b < (FST P) ==> CL_Model_LfpClause L acval ((FST (SND P)) b)) /\
    (!(b:num). b < (FST P) ==>
       !(G:num -> num -> 'V -> 'V -> bool) (rho':num -> 'V). (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) b G rho' ==>
         (FST (SND (SND (SND (SND P))))) b /\
         CL_Semantics_Sat L (REVERSE (((FST (SND P)) b).params ((FST (SND (SND P))) b))) rho' /\
         !(c:num). c < ((FST (SND P)) b).N ==>
           CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) rho' c = CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) c) /\
    (!(b:num). b < (FST P) ==> (FST (SND (SND (SND (SND P))))) b ==>
       !(G:num -> num -> 'V -> 'V -> bool).
         (!(b':num) (c:num) (t:'V) (y:'V).
            b' < (FST P) ==> (FST (SND (SND (SND (SND (SND P)))))) b' < (FST (SND (SND (SND (SND (SND P)))))) b ==> c < ((FST (SND P)) b').N ==> (FST (SND (SND (SND (SND P))))) b' ==>
            L.Mem t (CL_Model_LfpDatum_idx L ((FST (SND P)) b') ((FST (SND (SND P))) b') ((FST (SND (SND (SND P)))) b') c) ==>
            L.Mem y (CL_SetTheory_app L (CL_Model_LfpDatum_carrier L ((FST (SND P)) b') ((FST (SND (SND P))) b') ((FST (SND (SND (SND P)))) b') c) t) ==>
            G b' c t y) ==>
         (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) b G ((FST (SND (SND (SND P)))) b)) /\
    (!(b:num). b < (FST P) ==>
       !(G:num -> num -> 'V -> 'V -> bool).
         (!(b':num) (c:num) (t:'V) (y:'V). G b' c t y ==>
            L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L (CL_Model_lfpSClause L ((FST (SND P)) b') ((FST (SND (SND P))) b') (CL_Model_pinIdx L ((FST (SND P)) b') ((FST (SND (SND P))) b') ((FST (SND (SND (SND P)))) b') ((FST (SND (SND (SND (SND P))))) b'))) ((FST (SND (SND (SND P)))) b') c) t)) ==>
         !(rho':num -> 'V). (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) b G rho' ==>
         !(Y:num -> 'V).
           CL_SetTheory_InTupleSpace L (((FST (SND P)) b).w ((FST (SND (SND P))) b)) ((FST (SND P)) b).N (CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) Y ==>
           CL_SetTheory_TupleLe L ((FST (SND P)) b).N (CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) Y (CL_Model_LfpDatum_carrier L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) ==>
           !(t:'V) (c:num) (j:num) (fs:'V list). c < ((FST (SND P)) b).N ==>
             CL_Model_LfpDatum_HFits L ((FST (SND P)) b) ((FST (SND (SND P))) b) rho' Y t c j fs ==>
             CL_Model_LfpDatum_HFits L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) (CL_Model_LfpDatum_carrier L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) t c j fs) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==> b < (FST P)) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==> (SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b < ((FST (SND P)) b).N) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==> CL_Model_tgtClsD d Dc out c = (FST (SND P)) b) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==> CL_Model_tgtClspsi cvc out psi c = (FST (SND (SND P))) b) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==> CL_Model_tgtClsFr L d acval envC p out psi rho xs c = (FST (SND (SND (SND P)))) b) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==> CL_Model_tgtClsM mc p out c = (SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==>
       CL_Model_tgtClsG L d acval envC p out psi rho xs c /\ CL_Model_tgtClsLive L d Dc cvc acval envC p out psi rho xs c) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==> (FST (SND (SND (SND (SND P))))) b) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==>
       !(t:'V) (j:num) (fs:'V list).
         CL_Model_LfpDatum_HFits L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) (CL_Model_LfpDatum_carrier L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) t ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) j fs ==>
         j < CL_Model_blockRecNCt (CL_tgtRs out) c) /\
    (!(c:num) (b:num). c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==>
       !(t:'V) (j:num) (fs:'V list).
         L.Mem t (CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b)) ==>
         CL_Model_LfpDatum_HFits L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) (CL_Model_LfpDatum_carrier L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) t ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) j fs ==>
         !(c':num) (t':'V) (y:'V). c' < LENGTH (CL_tgtRs out) ==>
           L.Mem t' (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs c') ==>
           L.Mem y (CL_SetTheory_app L (CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho xs c') t') ==>
           call xs c j fs (CL_SetTheory_tagged L c' t' y) ==>
           ?(b':num). (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c' b' /\
             CL_Model_NodeLands L (FST P) (FST (SND P)) (FST (SND (SND P))) (FST (SND (SND (SND P)))) (FST (SND (SND (SND (SND (SND P)))))) (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) b ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) t j fs b' ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c' b') t' y)
End

(* Lean: ConLeche.Model.TgtNodePres.cl  Model_Inductives_TargetNodePres.lean:167 *)
Definition CL_Model_TgtNodePres_cl_def:
  CL_Model_TgtNodePres_cl (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num))
    (b:num) =
    CL_Model_lfpSClause L ((FST (SND P)) b) ((FST (SND (SND P))) b) (CL_Model_pinIdx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) ((FST (SND (SND (SND (SND P))))) b))
End

(* Lean: ConLeche.Model.TgtNodePres.cl_carrier  Model_Inductives_TargetNodePres.lean:171 *)
Theorem CL_Model_TgtNodePres_cl_carrier:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool)
      (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)) (b:num).
       CL_Model_TgtNodePres L envC acval p out d Dc mc cvc psi rho xs call P ==>
       (FST (SND (SND (SND (SND P))))) b ==>
       CL_SetTheory_SClause_carrier L (CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P b) ((FST (SND (SND (SND P)))) b) = CL_Model_LfpDatum_carrier L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b))
Proof
  rw [CL_Model_TgtNodePres_cl_def, CL_Model_pinIdx_of] >>
  simp [CL_Model_lfpSClause_carrier]
QED

(* Lean: ConLeche.Model.TgtNodePres.cls_eq  Model_Inductives_TargetNodePres.lean:175 *)
Theorem CL_Model_TgtNodePres_cls_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool)
      (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)) (c:num) (b:num).
       CL_Model_TgtNodePres L envC acval p out d Dc mc cvc psi rho xs call P ==>
       c < LENGTH (CL_tgtRs out) ==>
       (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==>
       CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs c = CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) /\
       CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho xs c = CL_Model_LfpDatum_carrier L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) /\
       CL_Model_tgtClsInj d Dc mc cvc p out psi c = ((FST (SND P)) b).inj ((FST (SND (SND P))) b) ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) /\
       !(t:'V) (j:num) (fs:'V list).
         CL_Model_tgtClsFit L d Dc mc cvc acval envC p out psi rho xs c t j fs <=>
         CL_Model_LfpDatum_HFits L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) (CL_Model_LfpDatum_carrier L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) t ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) j fs)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> simp [CL_Model_TgtNodePres_def] >> rpt strip_tac >>
  qpat_x_assum `!c b. _ ==> _ ==> CL_Model_tgtClsD _ _ _ c = _` (qspecl_then [`c`,`b`] mp_tac) >>
  qpat_x_assum `!c b. _ ==> _ ==> CL_Model_tgtClspsi _ _ _ c = _` (qspecl_then [`c`,`b`] mp_tac) >>
  qpat_x_assum `!c b. _ ==> _ ==> CL_Model_tgtClsFr _ _ _ _ _ _ _ _ _ c = _` (qspecl_then [`c`,`b`] mp_tac) >>
  qpat_x_assum `!c b. _ ==> _ ==> CL_Model_tgtClsM _ _ _ c = _` (qspecl_then [`c`,`b`] mp_tac) >>
  qpat_x_assum `!c b. _ ==> _ ==> CL_Model_tgtClsG _ _ _ _ _ _ _ _ _ c /\ _` (qspecl_then [`c`,`b`] mp_tac) >>
  simp [] >> rpt strip_tac >>
  asm_simp_tac bool_ss [CL_Model_tgtClsIs_of,CL_Model_tgtClsCr_def,CL_Model_tgtClsInj_def,CL_Model_tgtClsFit_def]
QED

(* Lean: ConLeche.Model.TgtNodePres.kit0  Model_Inductives_TargetNodePres.lean:197 *)
Definition CL_Model_TgtNodePres_kit0_def:
  CL_Model_TgtNodePres_kit0 (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)) =
    CL_Model_lfpNestKit L (FST P) (FST (SND P)) (FST (SND (SND P))) (FST (SND (SND (SND P)))) (FST (SND (SND (SND (SND P))))) (FST (SND (SND (SND (SND (SND P)))))) (FST (SND (SND (SND (SND (SND (SND P))))))) (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) (\(u:'V CL_SetTheory_NDec). CL_SetTheory_empty L)
End

(* Lean: ConLeche.Model.TgtNodePres.pred  Model_Inductives_TargetNodePres.lean:204 *)
Definition CL_Model_TgtNodePres_pred_def:
  CL_Model_TgtNodePres_pred (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num))
    (e:'V CL_SetTheory_NDec) =
    CL_SetTheory_sep L (CL_SetTheory_NestKit_U L (CL_Model_TgtNodePres_kit0 L envC acval p out d Dc mc cvc psi rho xs call P))
      (\(u:'V). ?(c:num). c < LENGTH (CL_tgtRs out) /\ (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c e.cls /\ (SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c e.cls = e.c /\
         L.Mem e.t (CL_Model_LfpDatum_idx L ((FST (SND P)) e.cls) ((FST (SND (SND P))) e.cls) ((FST (SND (SND (SND P)))) e.cls) e.c) /\
         CL_Model_LfpDatum_HFits L ((FST (SND P)) e.cls) ((FST (SND (SND P))) e.cls) ((FST (SND (SND (SND P)))) e.cls)
           (CL_Model_LfpDatum_carrier L ((FST (SND P)) e.cls) ((FST (SND (SND P))) e.cls) ((FST (SND (SND (SND P)))) e.cls)) e.t e.c e.j e.fs /\
         ?(c':num) (t':'V) (y:'V) (b':num).
           c' < LENGTH (CL_tgtRs out) /\ (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c' b' /\
           L.Mem t' (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs c') /\
           L.Mem y (CL_SetTheory_app L (CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho xs c') t') /\
           call xs c e.j e.fs (CL_SetTheory_tagged L c' t' y) /\
           CL_Model_NodeLands L (FST P) (FST (SND P)) (FST (SND (SND P))) (FST (SND (SND (SND P)))) (FST (SND (SND (SND (SND (SND P)))))) (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) e.cls e.c e.t e.j e.fs b' ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c' b') t' y /\
           u = CL_SetTheory_nenc L b' ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c' b') t' y)
End

(* Lean: ConLeche.Model.TgtNodePres.kit  Model_Inductives_TargetNodePres.lean:218 *)
Definition CL_Model_TgtNodePres_kit_def:
  CL_Model_TgtNodePres_kit (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)) =
    CL_Model_lfpNestKit L (FST P) (FST (SND P)) (FST (SND (SND P))) (FST (SND (SND (SND P)))) (FST (SND (SND (SND (SND P))))) (FST (SND (SND (SND (SND (SND P)))))) (FST (SND (SND (SND (SND (SND (SND P))))))) (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) (CL_Model_TgtNodePres_pred L envC acval p out d Dc mc cvc psi rho xs call P)
End

(* Lean: ConLeche.Model.TgtNodePres.empty  Model_Inductives_TargetNodePres.lean:236 *)
Definition CL_Model_TgtNodePres_empty_def:
  CL_Model_TgtNodePres_empty (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool) =
    ((0:num),
     (Dc:num -> 'V CL_Model_LfpDatum),
     (\(b:num). psi),
     (\(b:num). rho),
     (\(b:num). F),
     (\(b:num). (0:num)),
     (0:num),
     (\(b:num) (G:num -> num -> 'V -> 'V -> bool) (r:num -> 'V). F),
     (\(c:num) (b:num). F),
     (\(c:num) (b:num). (0:num)))
End

(* Lean: ConLeche.Model.tgtClsIs_unguarded  Model_Inductives_TargetNodePres.lean:266 *)
Theorem CL_Model_tgtClsIs_unguarded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (c:num).
       ~(CL_Model_tgtClsG L d acval envC p out psi rho xs c /\
         CL_Model_tgtClsLive L d Dc cvc acval envC p out psi rho xs c) ==>
       CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs c = CL_SetTheory_empty L)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  asm_rewrite_tac [CL_Model_tgtClsIs_def]
QED

Theorem target_pin_true[local]:
  !L D psi fr. CL_Model_pinIdx L D psi fr T = CL_Model_LfpDatum_idx L D psi fr
Proof
  simp [FUN_EQ_THM, CL_Model_pinIdx_def]
QED

Theorem target_pres_clause_fields[local]:
  !(L:'V CL_SetTheory_ops) (envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool) (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)) b.
    ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).N = ((FST (SND P)) b).N /\
    ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).w = ((FST (SND P)) b).w ((FST (SND (SND P))) b) /\
    ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).Is = CL_Model_pinIdx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b) ((FST (SND (SND (SND (SND P))))) b) /\
    ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).inj = ((FST (SND P)) b).inj ((FST (SND (SND P))) b) /\
    ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).Fits = CL_Model_LfpDatum_HFits L ((FST (SND P)) b) ((FST (SND (SND P))) b)
Proof
  simp [CL_Model_TgtNodePres_cl_def, CL_Model_lfpSClause_def, FUN_EQ_THM]
QED

Theorem target_pres_kit_with[local]:
 !(L:'V CL_SetTheory_ops) (envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool) (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)) pred.
   CL_SetTheory L ==> CL_Model_TgtNodePres L envC acval p out d Dc mc cvc psi rho xs call P ==>
   (!b G r Y c t j fs u.
      b < (FST P) ==> (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) b G r ==>
      CL_SetTheory_InTupleSpace L ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).w ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).N ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).Is Y ==>
      c < ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).N ==> L.Mem t (((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).Is c) ==>
      ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).Fits r Y t c j fs ==>
      L.Mem u (pred (<| cls := b; c := c; t := t; j := j; fs := fs |>)) ==>
      ?b' c' t' y. b' < (FST P) /\ c' < ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b').N /\
        L.Mem t' (((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b').Is c') /\ u = CL_SetTheory_nenc L b' c' t' y /\
        ((b' = b /\ L.Mem y (CL_SetTheory_app L (Y c') t')) \/
         G b' c' t' y \/ (FST (SND (SND (SND (SND (SND P)))))) b < (FST (SND (SND (SND (SND (SND P)))))) b' /\
           ?r'. (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) b' (CL_SetTheory_addOwn L G b ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).N ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).Is Y) r' /\
             L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b') r' c') t'))) ==>
    CL_SetTheory_NestKit L (FST P) (CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) (FST (SND (SND (SND P)))) (FST (SND (SND (SND (SND (SND P)))))) (FST (SND (SND (SND (SND (SND (SND P))))))) (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) (pred)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  simp [CL_SetTheory_NestKit_def] >> rpt conj_tac
  >- fs [CL_Model_TgtNodePres_def]
  >- (rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  `((FST (SND (SND (SND (SND P))))) b) /\ CL_Semantics_Sat L (REVERSE (((FST (SND P)) b).params ((FST (SND (SND P))) b))) rho' /\
     (!c. c < ((FST (SND P)) b).N ==> CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) rho' c = (CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) c)`
  by (qpat_x_assum `CL_Model_TgtNodePres _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o REWRITE_RULE [CL_Model_TgtNodePres_def]) >> strip_tac >>
      first_assum (fn th =>
        let val th' = Q.SPEC `b` th
            val out = Q.SPECL [`G`,`rho'`] (UNDISCH th')
        in (MATCH_ACCEPT_TAC (PROVE_HYP (ASSUME (lhand (concl out))) (UNDISCH out))) end)) >>
      simp [CL_Model_TgtNodePres_cl_def, CL_Model_pinIdx_of] >>
      drule_then (qspec_then `acval` irule) CL_Model_lfpSClause_okAt >>
      fs [CL_Model_TgtNodePres_def] >> qexists_tac `acval` >> simp [])
  >- (rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  `((FST (SND (SND (SND (SND P))))) b) /\ CL_Semantics_Sat L (REVERSE (((FST (SND P)) b).params ((FST (SND (SND P))) b))) rho' /\
     (!c. c < ((FST (SND P)) b).N ==> CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) rho' c = (CL_Model_LfpDatum_idx L ((FST (SND P)) b) ((FST (SND (SND P))) b) ((FST (SND (SND (SND P)))) b)) c)`
  by (qpat_x_assum `CL_Model_TgtNodePres _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o REWRITE_RULE [CL_Model_TgtNodePres_def]) >> strip_tac >>
      first_assum (fn th =>
        let val th' = Q.SPEC `b` th
            val out = Q.SPECL [`G`,`rho'`] (UNDISCH th')
        in (MATCH_ACCEPT_TAC (PROVE_HYP (ASSUME (lhand (concl out))) (UNDISCH out))) end)) >>
      rpt strip_tac >>
      gvs [target_pres_clause_fields, CL_Model_pinIdx_of, target_pin_true, CL_Model_TgtNodePres_cl_carrier] >>
      fs [CL_Model_TgtNodePres_cl_def] >>
      qpat_x_assum `CL_Model_TgtNodePres _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (mp_tac o REWRITE_RULE [CL_Model_TgtNodePres_def]) >> strip_tac >>
      qpat_x_assum `!b. _ ==> !G. _ ==> !r. _` (qspec_then `b` mp_tac) >>
      simp [] >>
      disch_then (qspec_then `G` mp_tac) >> simp [] >>
      disch_then (qspec_then `rho'` mp_tac) >> simp [] >>
      disch_then (qspec_then `Y` mp_tac) >> gvs [target_pin_true, CL_Model_lfpSClause_carrier])
  >- (rpt strip_tac >> qpat_x_assum `!b G r Y c t j fs u. _`
         (qspecl_then [`b`,`G`,`rho'`,`Y`,`c`,`t`,`j`,`fs`,`u`] mp_tac) >> simp [])
  >- (simp [target_pres_clause_fields] >> rpt strip_tac >>
      `((FST (SND (SND (SND (SND P))))) b)` by (qpat_x_assum `L.Mem _ (CL_Model_pinIdx L _ _ _ _ _)`
            (mp_tac o MATCH_MP (UNDISCH (Q.SPEC `L` CL_Model_live_of_mem_pinIdx))) >> simp []) >>
      `!b' c t y. b' < (FST P) ==> (FST (SND (SND (SND (SND (SND P)))))) b' < (FST (SND (SND (SND (SND (SND P)))))) b ==> c < ((FST (SND P)) b').N ==>
         (FST (SND (SND (SND (SND P))))) b' ==> L.Mem t ((CL_Model_LfpDatum_idx L ((FST (SND P)) b') ((FST (SND (SND P))) b') ((FST (SND (SND (SND P)))) b')) c) ==>
         L.Mem y (CL_SetTheory_app L ((CL_Model_LfpDatum_carrier L ((FST (SND P)) b') ((FST (SND (SND P))) b') ((FST (SND (SND (SND P)))) b')) c) t) ==> G b' c t y`
      by (rpt strip_tac >> first_assum irule >>
          gvs [target_pin_true, CL_Model_TgtNodePres_cl_carrier]) >>
      fs [CL_Model_TgtNodePres_def] >>
      qpat_x_assum `!b. _ ==> _ ==> !G. _` (qspec_then `b` mp_tac) >>
      simp [] >> disch_then (qspec_then `G` mp_tac) >> simp [])
QED

Theorem target_pres_kit0_shape[local]:
  !(L:'V CL_SetTheory_ops) (envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool) (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)).
    CL_Model_TgtNodePres_kit0 L envC acval p out d Dc mc cvc psi rho xs call P = ((FST P), (CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P), (FST (SND (SND (SND P)))), (FST (SND (SND (SND (SND (SND P)))))), (FST (SND (SND (SND (SND (SND (SND P))))))), (FST (SND (SND (SND (SND (SND (SND (SND P)))))))), \e. CL_SetTheory_empty L)
Proof
  simp [CL_Model_TgtNodePres_kit0_def, CL_Model_lfpNestKit_def,
        CL_Model_TgtNodePres_cl_def, FUN_EQ_THM]
QED

Theorem target_pres_kit0_ok[local]:
 !(L:'V CL_SetTheory_ops) (envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool) (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)).
   CL_SetTheory L ==> CL_Model_TgtNodePres L envC acval p out d Dc mc cvc psi rho xs call P ==>
   CL_SetTheory_NestKit L (FST P) (CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) (FST (SND (SND (SND P)))) (FST (SND (SND (SND (SND (SND P)))))) (FST (SND (SND (SND (SND (SND (SND P))))))) (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) (\e. CL_SetTheory_empty L)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  irule target_pres_kit_with >> simp [CL_SetTheory_not_mem_empty] >>
  metis_tac []
QED

Theorem target_pres_kit_ok[local]:
 !(L:'V CL_SetTheory_ops) (envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool) (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)).
   CL_SetTheory L ==> CL_Model_TgtNodePres L envC acval p out d Dc mc cvc psi rho xs call P ==>
   CL_SetTheory_NestKit L (FST P) (CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) (FST (SND (SND (SND P)))) (FST (SND (SND (SND (SND (SND P)))))) (FST (SND (SND (SND (SND (SND (SND P))))))) (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) (CL_Model_TgtNodePres_pred L envC acval p out d Dc mc cvc psi rho xs call P)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  irule target_pres_kit_with >> simp [target_pres_clause_fields] >>
  map_every Q.X_GEN_TAC [`b`,`G`,`rho'`,`Y`,`i`,`t`,`j`,`fs`,`u`] >> rpt disch_tac >>
  qpat_x_assum `L.Mem u (CL_Model_TgtNodePres_pred _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)` mp_tac >>
  simp [CL_Model_TgtNodePres_pred_def, CL_SetTheory_mem_sep] >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC) strip_assume_tac) >>
  `((FST (SND (SND (SND (SND P))))) b)` by (qpat_x_assum `L.Mem _ (CL_Model_pinIdx L _ _ _ _ _)`
            (mp_tac o MATCH_MP (UNDISCH (Q.SPEC `L` CL_Model_live_of_mem_pinIdx))) >> simp []) >>
  `((FST (SND (SND (SND (SND P))))) b') /\ b' < (FST P) /\ (SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c' b' < ((FST (SND P)) b').N`
    by (fs [CL_Model_TgtNodePres_def] >> metis_tac []) >>
  qexistsl_tac [`b'`, `(SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c' b'`, `t'`, `y`] >>
  simp [CL_Model_pinIdx_of] >> conj_tac
  >- (mp_tac (Q.SPECL [`envC`,`acval`,`p`,`out`,`d`,`Dc`,`mc`,`cvc`,`psi`,`rho`,`xs`,`call`,`P`,`c'`,`b'`]
         (UNDISCH (Q.SPEC `L` CL_Model_TgtNodePres_cls_eq))) >> simp [] >> metis_tac []) >>
  qpat_x_assum `CL_Model_NodeLands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
     (mp_tac o Q.SPECL [`G`,`rho'`] o REWRITE_RULE [CL_Model_NodeLands_def]) >>
  simp [] >>
  disch_then (qspec_then `Y` mp_tac) >>
  gvs [CL_Model_pinIdx_of, target_pin_true, CL_Model_TgtNodePres_cl_def] >>
  metis_tac []
QED

Theorem target_kit_node_ind[local]:
  !L kitN. CL_SetTheory L ==>
    CL_SetTheory_NestKit L (FST kitN) (FST (SND kitN)) (FST (SND (SND kitN)))
      (FST (SND (SND (SND kitN)))) (FST (SND (SND (SND (SND kitN)))))
      (FST (SND (SND (SND (SND (SND kitN)))))) (SND (SND (SND (SND (SND (SND kitN)))))) ==>
    CL_SetTheory_NestNodeInd L (FST kitN) (FST (SND kitN)) (FST (SND (SND kitN)))
      (SND (SND (SND (SND (SND (SND kitN))))))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule_then (qspec_then `kitN` (drule_then assume_tac)) CL_SetTheory_NestKit_okT >>
  drule_then (qspec_then `kitN` (drule_then assume_tac)) CL_SetTheory_NestKit_nenc_mem_U >>
  drule_then (qspec_then `kitN` (drule_then assume_tac)) CL_SetTheory_NestKit_ind >>
  simp [CL_SetTheory_NestNodeInd_def] >> conj_tac
  >- (rpt strip_tac >> irule CL_SetTheory_SClause_OkAt_inj_mem >> simp [] >>
      first_assum irule >> simp [] >> qexists_tac `c` >> simp [] >> qexists_tac `t` >> simp []) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `!P u. _ ==> P u`
    (qspecl_then [`P`,`CL_SetTheory_nenc L b c t x`] match_mp_tac) >>
  conj_tac
  >- (simp [CL_SetTheory_NestKit_Dec_def, CL_SetTheory_NestKit_KT_def] >>
      rpt strip_tac >> gvs [] >>
      qpat_x_assum `!b c t j fs. _`
        (qspecl_then [`d.cls`,`d.c`,`d.t`,`d.j`,`d.fs`] mp_tac) >>
      `(<|cls := d.cls; c := d.c; t := d.t; j := d.j; fs := d.fs|>) = d`
        by simp [CL_SetTheory_NDec_component_equality] >>
      asm_rewrite_tac []) >>
  qpat_x_assum `!b c t x. _ ==> L.Mem (CL_SetTheory_nenc _ _ _ _ _) _`
    (qspecl_then [`b`,`c`,`t`,`x`] mp_tac) >> simp [CL_SetTheory_NestKit_KT_def]
QED

(* Specialize kit lemmas at terms parsed in the current goal. *)
fun target_specs qs tt th (asl,w) =
  let val parse = Parse.parse_in_context (free_varsl (w::asl))
  in tt (SPECL (map parse qs) th) (asl,w) end;

fun target_kit_mp split rules th lq kq (asl,w) =
  let
    val parse = Parse.parse_in_context (free_varsl (w::asl))
    val lth = ISPEC (parse lq) th
    val kth = ISPEC (parse kq) (if split then UNDISCH lth else lth)
  in mp_tac (REWRITE_RULE (pairTheory.FST :: pairTheory.SND :: rules) kth) (asl,w) end;

(* Lean: ConLeche.Model.tgtClassInd_of_pres  Model_Inductives_TargetNodePres.lean:273 *)
Theorem CL_Model_tgtClassInd_of_pres:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V) (call:'V list -> num -> num -> 'V list -> 'V -> bool).
       (!(xs:'V list). ?(P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)).
          CL_Model_TgtNodePres L envC acval p out d Dc mc cvc psi rho xs call P /\
          !(c:num). c < LENGTH (CL_tgtRs out) ==>
            CL_Model_tgtClsG L d acval envC p out psi rho xs c ==>
            CL_Model_tgtClsLive L d Dc cvc acval envC p out psi rho xs c ==>
            ?(b:num). (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) ==>
       CL_Model_TgtClassIndG L envC acval p out d Dc mc cvc psi rho call)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  simp [CL_Model_TgtClassIndG_def] >>
  map_every Q.X_GEN_TAC [`xs`,`Q`] >> disch_tac >> gen_tac >>
  simp [CL_SetTheory_mem_unionSet] >> strip_tac >>
  Cases_on `CL_Model_tgtClsG L d acval envC p out psi rho xs c /\ CL_Model_tgtClsLive L d Dc cvc acval envC p out psi rho xs c`
  >| [ALL_TAC, metis_tac [CL_Model_tgtClsIs_unguarded, CL_SetTheory_not_mem_empty]] >>
  qpat_x_assum `!xs. ?P. _` (qspec_then `xs` strip_assume_tac) >>
  `CL_SetTheory_NestKit L (FST P) (CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) (FST (SND (SND (SND P)))) (FST (SND (SND (SND (SND (SND P)))))) (FST (SND (SND (SND (SND (SND (SND P))))))) (FST (SND (SND (SND (SND (SND (SND (SND P)))))))) (CL_Model_TgtNodePres_pred L envC acval p out d Dc mc cvc psi rho xs call P)`
    by (irule target_pres_kit_ok >> simp []) >>
  target_kit_mp false [] target_kit_node_ind `L` `((FST P), (CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P), (FST (SND (SND (SND P)))), (FST (SND (SND (SND (SND (SND P)))))), (FST (SND (SND (SND (SND (SND (SND P))))))), (FST (SND (SND (SND (SND (SND (SND (SND P)))))))), CL_Model_TgtNodePres_pred L envC acval p out d Dc mc cvc psi rho xs call P)` >>
  simp [] >> strip_tac >>
  target_kit_mp true [CL_SetTheory_NestNodeInd_KT_def] CL_SetTheory_NestNodeInd_ind_recNodesOn `L` `((FST P), (CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P), (FST (SND (SND (SND P)))), CL_Model_TgtNodePres_pred L envC acval p out d Dc mc cvc psi rho xs call P)` >>
  asm_rewrite_tac [] >>
  disch_then (target_specs [`LENGTH (CL_tgtRs out)`, `\c. CL_Model_tgtClsG L d acval envC p out psi rho xs c /\ CL_Model_tgtClsLive L d Dc cvc acval envC p out psi rho xs c`,
    `(FST (SND (SND (SND (SND (SND (SND (SND (SND P)))))))))`,`(SND (SND (SND (SND (SND (SND (SND (SND (SND P)))))))))`,`CL_Model_blockRecNCt (CL_tgtRs out)`,
    `CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs`,`CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho xs`,`CL_Model_tgtClsInj d Dc mc cvc p out psi`,`CL_Model_tgtClsFit L d Dc mc cvc acval envC p out psi rho xs`,`CL_Model_graphPredG L (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho) (CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho) (LENGTH (CL_tgtRs out)) call xs`] mp_tac) >>
  asm_rewrite_tac [] >>
  `!c b. c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==> (FST (SND (SND (SND (SND P))))) b`
    by fs [CL_Model_TgtNodePres_def] >>
  `!c b. c < LENGTH (CL_tgtRs out) ==> (FST (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b ==>
     CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs c = ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).Is ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) /\
     CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho xs c = CL_SetTheory_SClause_carrier L ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b) ((FST (SND (SND (SND P)))) b) ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) /\
     CL_Model_tgtClsInj d Dc mc cvc p out psi c = ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).inj ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) /\
     (!t j fs. CL_Model_tgtClsFit L d Dc mc cvc acval envC p out psi rho xs c t j fs <=> ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b).Fits ((FST (SND (SND (SND P)))) b) (CL_SetTheory_SClause_carrier L ((CL_Model_TgtNodePres_cl L envC acval p out d Dc mc cvc psi rho xs call P) b) ((FST (SND (SND (SND P)))) b)) t ((SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c b) j fs)`
    by (map_every Q.X_GEN_TAC [`k`,`b`] >> rpt disch_tac >>
        qpat_x_assum `!c b. _ ==> _ ==> (FST (SND (SND (SND (SND P))))) b`
          (qspecl_then [`k`,`b`] mp_tac) >> simp [] >> strip_tac >>
        mp_tac (Q.SPECL [`envC`,`acval`,`p`,`out`,`d`,`Dc`,`mc`,`cvc`,`psi`,`rho`,`xs`,`call`,`P`,`k`,`b`] (UNDISCH (Q.SPEC `L` CL_Model_TgtNodePres_cls_eq))) >>
        gvs [target_pres_clause_fields, CL_Model_pinIdx_of, target_pin_true, CL_Model_TgtNodePres_cl_carrier]) >>
  impl_tac >- metis_tac [] >>
  impl_tac >- fs [CL_Model_TgtNodePres_def] >>
  impl_tac >- fs [CL_Model_TgtNodePres_def, target_pres_clause_fields] >>
  impl_tac >- metis_tac [] >>
  impl_tac >- metis_tac [] >>
  impl_tac >- metis_tac [] >>
  impl_tac >- (map_every Q.X_GEN_TAC [`k`,`b`] >> rpt disch_tac >>
    qpat_x_assum `!c b. _ ==> _ ==> (FST (SND (SND (SND (SND P))))) b`
      (qspecl_then [`k`,`b`] mp_tac) >> simp [] >> strip_tac >>
    map_every Q.X_GEN_TAC [`t0`,`j`,`fs`] >> disch_tac >>
    gvs [target_pres_clause_fields, CL_Model_TgtNodePres_cl_carrier] >>
    qpat_x_assum `CL_Model_TgtNodePres _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [CL_Model_TgtNodePres_def]) >>
    qpat_x_assum `!c b. _ ==> _ ==> !t j fs. _ ==> j < CL_Model_blockRecNCt _ c`
      (qspecl_then [`k`,`b`] mp_tac) >> simp [] >>
    disch_then (qspecl_then [`t0`,`j`,`fs`] mp_tac) >> simp []) >>
  impl_tac >- metis_tac [] >>
  impl_tac >- (
    map_every Q.X_GEN_TAC [`c0`,`b`] >> rpt disch_tac >>
    map_every Q.X_GEN_TAC [`t0`,`j`,`fs`] >> rpt disch_tac >> gen_tac >>
    simp [CL_Model_mem_graphPredG, CL_SetTheory_mem_unionSet] >> strip_tac >>
    `((FST (SND (SND (SND (SND P))))) b)` by metis_tac [] >>
    gvs [target_pres_clause_fields, CL_Model_pinIdx_of, target_pin_true, CL_Model_TgtNodePres_cl_carrier] >>
    qpat_x_assum `CL_Model_TgtNodePres _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (fn th => assume_tac th >> mp_tac (REWRITE_RULE [CL_Model_TgtNodePres_def] th)) >> strip_tac >>
    qpat_x_assum `!c b. _ ==> _ ==> !t j fs. _ ==> _ ==> !c' t' y. _`
      (qspecl_then [`c0`,`b`] mp_tac) >>
    simp [] >> disch_then (qspecl_then [`t0`,`j`,`fs`] mp_tac) >> simp [] >>
    disch_then (qspecl_then [`c'`,`i'`,`x'`] mp_tac) >> simp [] >> strip_tac >>
    qexistsl_tac [`c'`,`i'`,`x'`] >> simp [] >> qexists_tac `b'` >> simp [] >>
    simp [CL_Model_TgtNodePres_pred_def, CL_SetTheory_mem_sep] >> conj_tac
    >- (target_kit_mp true [target_pres_kit0_shape, CL_SetTheory_NestKit_KT_def] CL_SetTheory_NestKit_nenc_mem_U `L` `CL_Model_TgtNodePres_kit0 L envC acval p out d Dc mc cvc psi rho xs call P` >>
        simp [target_pres_kit0_shape, CL_SetTheory_NestKit_KT_def] >>
        simp [target_pres_kit0_ok] >>
        disch_then (qspecl_then [`b'`,`(SND (SND (SND (SND (SND (SND (SND (SND (SND P))))))))) c' b'`,`i'`,`x'`] mp_tac) >>
        simp [target_pres_clause_fields] >> metis_tac []) >>
    qexists_tac `c0` >> simp [] >> qexistsl_tac [`c'`,`i'`,`x'`,`b'`] >> simp []) >>
  disch_then (qspec_then `Q` mp_tac) >>
  fs [CL_Model_graphDecG_def] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `c` mp_tac) >> simp [] >>
  disch_then (qspec_then `i` mp_tac) >> simp [] >>
  disch_then (qspec_then `x` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.TgtNodeHex  Model_Inductives_TargetNodePres.lean:342 *)
Definition CL_Model_TgtNodeHex_def:
  (CL_Model_TgtNodeHex : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> 'V CL_Model_BlockData -> (num -> 'V CL_Model_LfpDatum) -> (num -> num) -> (num -> CL_ConstantVal) -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> ('V list -> num -> num -> 'V list -> 'V -> bool) -> num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num) -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)) <=>
    !(c:num).
      c < LENGTH (CL_tgtRs out) ==>
      CL_Model_tgtClsG L d acval envC p out psi rho xs c ==>
      CL_Model_tgtClsLive L d Dc cvc acval envC p out psi rho xs c ==>
      (?(b:num). FST (SND (SND (SND (SND (SND (SND (SND (SND P)))))))) c b)
End
