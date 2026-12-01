Theory CLT_SetModel_Value
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetModel_Ops CLT_SetModel_TupleTower CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Univ CLT_Term_Const CLT_Term_Syntax
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.quotInvSpace  ConLeche/SetModel/Value.lean:270-273 *)
Definition CL_SetModel_quotInvSpace_def:
  CL_SetModel_quotInvSpace L A R f =
    CL_SetModel_piV L A
      (\a.
         CL_SetModel_piV L A
           (\b.
              CL_SetModel_piV L (CL_SetTheory_app L (CL_SetTheory_app L R a) b)
                (\x. CL_SetTheory_eqv L (CL_SetTheory_app L f a) (CL_SetTheory_app L f b))))
End

(* Lean: ConLeche.SetModel.dnegSpace  ConLeche/SetModel/Value.lean:322-324 *)
Definition CL_SetModel_dnegSpace_def:
  CL_SetModel_dnegSpace L A =
    CL_SetModel_piR L 0 (CL_SetModel_piR L 0 A (\x. CL_SetTheory_empty L)) (\x. CL_SetTheory_empty L)
End

(* Lean: ConLeche.SetModel.natSuccV  ConLeche/SetModel/Value.lean:52-53 *)
Definition CL_SetModel_natSuccV_def:
  CL_SetModel_natSuccV L = CL_SetModel_lamV L (CL_SetTheory_omega L) (CL_SetTheory_natsucc L)
End

(* Lean: ConLeche.SetModel.natStepSpace  ConLeche/SetModel/Value.lean:77-79 *)
Definition CL_SetModel_natStepSpace_def:
  CL_SetModel_natStepSpace L M =
    CL_SetModel_piV L (CL_SetTheory_omega L)
      (\n. CL_SetModel_piV L (CL_SetTheory_app L M n) (\x. CL_SetTheory_app L M (CL_SetTheory_natsucc L n)))
End

(* Lean: ConLeche.SetModel.quotLiftR  ConLeche/SetModel/Value.lean:254-257 *)
Definition CL_SetModel_quotLiftR_def:
  CL_SetModel_quotLiftR L u A R f =
    CL_SetModel_lamV L (CL_SetTheory_quotSet L u A R)
      (\q. CL_SetTheory_app L f (CL_SetTheory_qrep L u A R q))
End

(* Lean: ConLeche.SetModel.tupleOpV  ConLeche/SetModel/Value.lean:559-563 *)
Definition CL_SetModel_tupleOpV_def:
  CL_SetModel_tupleOpV L k FF X m =
    CL_SetTheory_Tower_projS L m
      (CL_SetTheory_app L FF (CL_SetTheory_Tower_mkTower L (MAP X (COUNT_LIST k))))
End

(* Lean: ConLeche.SetModel.ndTowerSet  ConLeche/SetModel/Value.lean:467-471 *)
Definition CL_SetModel_ndTowerSet_def:
  CL_SetModel_ndTowerSet L r FF _ 0 = CL_SetTheory_unitSetAt L r /\
  CL_SetModel_ndTowerSet L r FF s (SUC n) =
    CL_SetTheory_sigmaSet L r (FF s) (\x. CL_SetModel_ndTowerSet L r FF (s + 1) n)
End

(* Lean: ConLeche.SetModel.natMotiveSpace  ConLeche/SetModel/Value.lean:74-75 *)
Definition CL_SetModel_natMotiveSpace_def:
  CL_SetModel_natMotiveSpace L u = CL_SetModel_piV L (CL_SetTheory_omega L) (\x. CL_SetTheory_univ L u)
End

(* Lean: ConLeche.SetModel.natRecV  ConLeche/SetModel/Value.lean:81-86 *)
Definition CL_SetModel_natRecV_def:
  CL_SetModel_natRecV L u =
    CL_SetModel_lamV L (CL_SetModel_natMotiveSpace L u)
      (\M.
         CL_SetModel_lamV L (CL_SetTheory_app L M (CL_SetTheory_natzero L))
           (\z.
              CL_SetModel_lamV L (CL_SetModel_natStepSpace L M)
                (\s. CL_SetModel_lamV L (CL_SetTheory_omega L) (\n. CL_SetTheory_natrec L z s n))))
End

(* Lean: ConLeche.SetModel.psigmaFibreSpace  ConLeche/SetModel/Value.lean:125-128 *)
Definition CL_SetModel_psigmaFibreSpace_def:
  CL_SetModel_psigmaFibreSpace L v A = CL_SetModel_piV L A (\x. CL_SetTheory_univ L v)
End

(* Lean: ConLeche.SetModel.psigmaV  ConLeche/SetModel/Value.lean:152-156 *)
Definition CL_SetModel_psigmaV_def:
  CL_SetModel_psigmaV L u v =
    CL_SetModel_lamV L (CL_SetTheory_univ L u)
      (\A.
         CL_SetModel_lamV L (CL_SetModel_psigmaFibreSpace L v A)
           (\B. CL_SetTheory_sigmaSet L (MAX u v) A (\x. CL_SetTheory_app L B x)))
End

(* Lean: ConLeche.SetModel.psigmaMkV  ConLeche/SetModel/Value.lean:188-195 *)
Definition CL_SetModel_psigmaMkV_def:
  CL_SetModel_psigmaMkV L u v =
    CL_SetModel_lamV L (CL_SetTheory_univ L u)
      (\A.
         CL_SetModel_lamV L (CL_SetModel_psigmaFibreSpace L v A)
           (\B.
              CL_SetModel_lamV L A
                (\a.
                   CL_SetModel_lamV L (CL_SetTheory_app L B a)
                     (\b. if MAX u v = 0 then CL_SetTheory_pt L else CL_SetTheory_spair L a b))))
End

(* Lean: ConLeche.SetModel.relSpace  ConLeche/SetModel/Value.lean:227-231 *)
Definition CL_SetModel_relSpace_def:
  CL_SetModel_relSpace L A = CL_SetModel_piV L A (\x. CL_SetModel_piV L A (\x1. CL_SetTheory_univ L 0))
End

(* Lean: ConLeche.SetModel.quotV  ConLeche/SetModel/Value.lean:233-236 *)
Definition CL_SetModel_quotV_def:
  CL_SetModel_quotV L u =
    CL_SetModel_lamV L (CL_SetTheory_univ L u)
      (\A. CL_SetModel_lamV L (CL_SetModel_relSpace L A) (\R. CL_SetTheory_quotSet L u A R))
End

(* Lean: ConLeche.SetModel.quotMkV  ConLeche/SetModel/Value.lean:243-247 *)
Definition CL_SetModel_quotMkV_def:
  CL_SetModel_quotMkV L u =
    CL_SetModel_lamV L (CL_SetTheory_univ L u)
      (\A.
         CL_SetModel_lamV L (CL_SetModel_relSpace L A)
           (\R. CL_SetModel_lamV L A (\a. CL_SetTheory_quotClass L u A R a)))
End

(* Lean: ConLeche.SetModel.quotLiftV  ConLeche/SetModel/Value.lean:290-296 *)
Definition CL_SetModel_quotLiftV_def:
  CL_SetModel_quotLiftV L u v =
    CL_SetModel_lamV L (CL_SetTheory_univ L u)
      (\A.
         CL_SetModel_lamV L (CL_SetModel_relSpace L A)
           (\R.
              CL_SetModel_lamV L (CL_SetTheory_univ L v)
                (\B.
                   CL_SetModel_lamV L (CL_SetModel_piV L A (\x. B))
                     (\f.
                        CL_SetModel_lamV L (CL_SetModel_quotInvSpace L A R f)
                          (\x. CL_SetModel_quotLiftR L u A R f)))))
End

(* Lean: ConLeche.SetModel.choiceV  ConLeche/SetModel/Value.lean:353-355 *)
Definition CL_SetModel_choiceV_def:
  CL_SetModel_choiceV L u =
    CL_SetModel_lamV L (CL_SetTheory_univ L u)
      (\A. CL_SetModel_lamV L (CL_SetModel_dnegSpace L A) (\x. CL_SetTheory_schoice L A))
End

(* Lean: ConLeche.SetModel.emptyMotiveSpace  ConLeche/SetModel/Value.lean:369-371 *)
Definition CL_SetModel_emptyMotiveSpace_def:
  CL_SetModel_emptyMotiveSpace L v = CL_SetModel_piV L (CL_SetTheory_empty L) (\x. CL_SetTheory_univ L v)
End

(* Lean: ConLeche.SetModel.emptyRecV  ConLeche/SetModel/Value.lean:373-376 *)
Definition CL_SetModel_emptyRecV_def:
  CL_SetModel_emptyRecV L v =
    CL_SetModel_lamV L (CL_SetModel_emptyMotiveSpace L v)
      (\x. CL_SetModel_lamV L (CL_SetTheory_empty L) (\x1. CL_SetTheory_empty L))
End

(* Lean: ConLeche.SetModel.lfpFamSpace  ConLeche/SetModel/Value.lean:387-388 *)
Definition CL_SetModel_lfpFamSpace_def:
  CL_SetModel_lfpFamSpace L w II = CL_SetModel_piV L II (\x. CL_SetTheory_univ L w)
End

(* Lean: ConLeche.SetModel.lfpFamFunSpace  ConLeche/SetModel/Value.lean:427-429 *)
Definition CL_SetModel_lfpFamFunSpace_def:
  CL_SetModel_lfpFamFunSpace L w II =
    CL_SetModel_piV L (CL_SetModel_lfpFamSpace L w II) (\x. CL_SetModel_lfpFamSpace L w II)
End

(* Lean: ConLeche.SetModel.lfpFamV  ConLeche/SetModel/Value.lean:431-434 *)
Definition CL_SetModel_lfpFamV_def:
  CL_SetModel_lfpFamV L u w =
    CL_SetModel_lamV L (CL_SetTheory_univ L u)
      (\II. CL_SetModel_lamV L (CL_SetModel_lfpFamFunSpace L w II) (\FF. CL_SetTheory_lfpFamSet L w II FF))
End

(* Lean: ConLeche.SetModel.tupleSortsSpace  ConLeche/SetModel/Value.lean:550-552 *)
Definition CL_SetModel_tupleSortsSpace_def:
  CL_SetModel_tupleSortsSpace L k us =
    CL_SetModel_ndTowerSet L (CL_Term_tupleIdxSort us) (\m. CL_SetTheory_univ L (CL_Term_lv us m)) 0 k
End

(* Lean: ConLeche.SetModel.tupleFamsSpace  ConLeche/SetModel/Value.lean:554-557 *)
Definition CL_SetModel_tupleFamsSpace_def:
  CL_SetModel_tupleFamsSpace L k us Is =
    CL_SetModel_ndTowerSet L (CL_Term_tupleFamSort k us)
      (\m. CL_SetModel_lfpFamSpace L (CL_Term_lv us k) (CL_SetTheory_Tower_projS L m Is))
      0
      k
End

(* Lean: ConLeche.SetModel.lfpTupleV  ConLeche/SetModel/Value.lean:565-570 *)
Definition CL_SetModel_lfpTupleV_def:
  CL_SetModel_lfpTupleV L k us =
    CL_SetModel_lamV L (CL_SetModel_tupleSortsSpace L k us)
      (\Is.
         CL_SetModel_lamV L
           (CL_SetModel_piV L (CL_SetModel_tupleFamsSpace L k us Is)
              (\x. CL_SetModel_tupleFamsSpace L k us Is))
           (\FF.
              CL_SetTheory_Tower_mkTower L
                (MAP
                   (\m.
                      CL_SetTheory_lfpTuple L (CL_Term_lv us k) k (\c. CL_SetTheory_Tower_projS L c Is)
                        (CL_SetModel_tupleOpV L k FF)
                        m)
                   (COUNT_LIST k))))
End

(* Lean: ConLeche.SetModel.bval  ConLeche/SetModel/Value.lean:619-644 *)
Definition CL_SetModel_bval_def:
  CL_SetModel_bval L CL_Term_BConst_nat _ = CL_SetTheory_omega L /\
  CL_SetModel_bval L CL_Term_BConst_natZero _ = CL_SetTheory_natzero L /\
  CL_SetModel_bval L CL_Term_BConst_natSucc _ = CL_SetModel_natSuccV L /\
  CL_SetModel_bval L CL_Term_BConst_natRec us = CL_SetModel_natRecV L (CL_Term_lv us 0) /\
  CL_SetModel_bval L CL_Term_BConst_punit us = CL_SetTheory_unitSetAt L (CL_Term_lv us 0) /\
  CL_SetModel_bval L CL_Term_BConst_punitUnit us = CL_SetTheory_unitAt L (CL_Term_lv us 0) /\
  CL_SetModel_bval L CL_Term_BConst_psigma us = CL_SetModel_psigmaV L (CL_Term_lv us 0) (CL_Term_lv us 1) /\
  CL_SetModel_bval L CL_Term_BConst_psigmaMk us =
    CL_SetModel_psigmaMkV L (CL_Term_lv us 0) (CL_Term_lv us 1) /\
  CL_SetModel_bval L CL_Term_BConst_empty _ = CL_SetTheory_empty L /\
  CL_SetModel_bval L CL_Term_BConst_emptyRec us = CL_SetModel_emptyRecV L (CL_Term_lv us 1) /\
  CL_SetModel_bval L CL_Term_BConst_quot us = CL_SetModel_quotV L (CL_Term_lv us 0) /\
  CL_SetModel_bval L CL_Term_BConst_quotMk us = CL_SetModel_quotMkV L (CL_Term_lv us 0) /\
  CL_SetModel_bval L CL_Term_BConst_quotLift us =
    CL_SetModel_quotLiftV L (CL_Term_lv us 0) (CL_Term_lv us 1) /\
  CL_SetModel_bval L CL_Term_BConst_quotInd _ = CL_SetTheory_pt L /\
  CL_SetModel_bval L CL_Term_BConst_quotSound _ = CL_SetTheory_pt L /\
  CL_SetModel_bval L CL_Term_BConst_propext _ = CL_SetTheory_pt L /\
  CL_SetModel_bval L CL_Term_BConst_choice us = CL_SetModel_choiceV L (CL_Term_lv us 0) /\
  CL_SetModel_bval L CL_Term_BConst_lfpFam us = CL_SetModel_lfpFamV L (CL_Term_lv us 0) (CL_Term_lv us 1) /\
  CL_SetModel_bval L (CL_Term_BConst_lfpTuple k) us = CL_SetModel_lfpTupleV L k us
End
