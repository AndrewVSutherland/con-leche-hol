Theory CLT_Model_Rules_Motive
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Tower CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas CLT_Verify_InferLeaves CLT_Verify_Shift
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.LeavesSub  ConLeche/Model/Rules/Motive.lean:74-76 *)
Definition CL_Model_Rules_LeavesSub_def:
  CL_Model_Rules_LeavesSub e' e <=> !l. MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e)
End

(* Lean: ConLeche.Model.Rules.Graded  ConLeche/Model/Rules/Motive.lean:59-62 *)
Definition CL_Model_Rules_Graded_def:
  CL_Model_Rules_Graded L Deltaa ea <=>
    !rho. CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho ea
End

(* Lean: ConLeche.Model.Rules.GradedTy  ConLeche/Model/Rules/Motive.lean:64-68 *)
Definition CL_Model_Rules_GradedTy_def:
  CL_Model_Rules_GradedTy L Deltaa ta <=>
    !rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho ta
End

(* Lean: ConLeche.Model.Rules.ProjGuardSem  ConLeche/Model/Rules/Motive.lean:226-234 *)
Definition CL_Model_Rules_ProjGuardSem_def:
  CL_Model_Rules_ProjGuardSem L env m phi (entry:CL_ProjEntry) us <=>
    !(cvC:CL_ConstantVal) nP nF iT.
      CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cvC nP nF iT) ==>
      LENGTH us = LENGTH cvC.levelParams ==>
      (!(cvT:CL_ConstantVal) caps.
         CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
         LENGTH us = LENGTH cvT.levelParams) ==>
      CL_Model_TowerGuardAt L env m phi entry us cvC
End

(* Lean: ConLeche.Model.Rules.IotaCaseSem  ConLeche/Model/Rules/Motive.lean:248-252 *)
Definition CL_Model_Rules_IotaCaseSem_def:
  CL_Model_Rules_IotaCaseSem L env m phi isK (cvj:CL_ConstantVal) us c3 <=>
    ~c3 ==> ~isK ==> CL_Model_FamNZ L m env phi cvj us
End

(* Lean: ConLeche.Model.Rules.Frame  ConLeche/Model/Rules/Motive.lean:54-57 *)
Definition CL_Model_Rules_Frame_def:
  CL_Model_Rules_Frame d e <=>
    CL_Expr_WScoped d e /\ CL_Expr_looseBVarsBounded 0 e /\ CL_Expr_LeavesBounded e
End

(* Lean: ConLeche.Model.Rules.RedSem  ConLeche/Model/Rules/Motive.lean:98-112 *)
Definition CL_Model_Rules_RedSem_def:
  CL_Model_Rules_RedSem L env m phi d e e' <=>
    CL_Model_Rules_Frame d e ==>
    (!Deltaa ea.
       CL_Model_CtxOkS L env m phi d Deltaa e ==>
       CL_Verify_denote m env phi d e = SOME ea ==>
       CL_Model_Rules_Frame d e' /\
       CL_Model_Rules_LeavesSub e' e /\
       (?ea'.
          CL_Verify_denote m env phi d e' = SOME ea' /\
          (!rho.
             CL_Semantics_Sat L Deltaa rho ==>
             CL_Model_LeavesGr L env m phi d e rho ==>
             CL_Semantics_WellDenoted L rho ea ==>
             CL_Semantics_interp L rho ea <> CL_SetTheory_pt L ==>
             CL_Semantics_WellDenoted L rho ea' /\
             CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea')))
End

(* Lean: ConLeche.Model.Rules.DefEqSem  ConLeche/Model/Rules/Motive.lean:127-139 *)
Definition CL_Model_Rules_DefEqSem_def:
  CL_Model_Rules_DefEqSem L env m phi d a b <=>
    CL_Model_Rules_Frame d a ==>
    CL_Model_Rules_Frame d b ==>
    (!Deltaa aa ba.
       CL_Model_CtxOkS L env m phi d Deltaa a ==>
       CL_Model_CtxOkS L env m phi d Deltaa b ==>
       CL_Verify_denote m env phi d a = SOME aa ==>
       CL_Verify_denote m env phi d b = SOME ba ==>
       (!rho.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d a rho ==>
          CL_Model_LeavesGr L env m phi d b rho ==>
          CL_Semantics_WellDenoted L rho aa ==>
          CL_Semantics_WellDenoted L rho ba ==>
          CL_Semantics_interp L rho aa <> CL_SetTheory_pt L ==>
          CL_Semantics_interp L rho ba <> CL_SetTheory_pt L ==>
          CL_Semantics_interp L rho aa = CL_Semantics_interp L rho ba))
End

(* Lean: ConLeche.Model.Rules.DefEqLamsSem  ConLeche/Model/Rules/Motive.lean:153-169 *)
Definition CL_Model_Rules_DefEqLamsSem_def:
  CL_Model_Rules_DefEqLamsSem L env m phi d a b <=>
    CL_Model_Rules_Frame d a ==>
    CL_Model_Rules_Frame d b ==>
    (!Deltaa aa ba.
       CL_Model_CtxOkS L env m phi d Deltaa a ==>
       CL_Model_CtxOkS L env m phi d Deltaa b ==>
       CL_Verify_denote m env phi d a = SOME aa ==>
       CL_Verify_denote m env phi d b = SOME ba ==>
       (!rho.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d a rho ==>
          CL_Model_LeavesGr L env m phi d b rho ==>
          CL_Semantics_WellDenoted L rho aa ==>
          CL_Semantics_WellDenoted L rho ba ==>
          CL_Semantics_interp L rho aa = CL_Semantics_interp L rho ba))
End

(* Lean: ConLeche.Model.Rules.InferSemFull  ConLeche/Model/Rules/Motive.lean:171-184 *)
Definition CL_Model_Rules_InferSemFull_def:
  CL_Model_Rules_InferSemFull L env m phi d e t <=>
    CL_Model_Rules_Frame d e ==>
    (!Deltaa ea.
       CL_Model_CtxOkS L env m phi d Deltaa e ==>
       CL_Verify_denote m env phi d e = SOME ea ==>
       CL_Model_Rules_Frame d t /\
       CL_Model_Rules_LeavesSub t e /\
       (?ta.
          CL_Verify_denote m env phi d t = SOME ta /\
          (!rho.
             CL_Semantics_Sat L Deltaa rho ==>
             CL_Model_LeavesGr L env m phi d e rho ==>
             CL_Semantics_WellDenoted L rho ea /\
             CL_Model_WellDenotedTy L rho ta /\
             L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))))
End

(* Lean: ConLeche.Model.Rules.InferSemIO  ConLeche/Model/Rules/Motive.lean:186-202 *)
Definition CL_Model_Rules_InferSemIO_def:
  CL_Model_Rules_InferSemIO L env m phi d e t <=>
    CL_Model_Rules_Frame d e ==>
    (!Deltaa ea.
       CL_Model_CtxOkS L env m phi d Deltaa e ==>
       CL_Verify_denote m env phi d e = SOME ea ==>
       CL_Model_Rules_Frame d t /\
       CL_Model_Rules_LeavesSub t e /\
       (?ta.
          CL_Verify_denote m env phi d t = SOME ta /\
          (!rho.
             CL_Semantics_Sat L Deltaa rho ==>
             CL_Model_LeavesGr L env m phi d e rho ==>
             CL_Semantics_WellDenoted L rho ea ==>
             CL_Model_Rules_IORelN L env m phi d e t rho (CL_Semantics_interp L rho ea))))
End

(* Lean: ConLeche.Model.Rules.PropPt  ConLeche/Model/Rules/Motive.lean:204-217 *)
Definition CL_Model_Rules_PropPt_def:
  CL_Model_Rules_PropPt L env m phi d TT <=>
    CL_Model_Rules_Frame d TT ==>
    (!Deltaa ta.
       CL_Model_CtxOkS L env m phi d Deltaa TT ==>
       CL_Verify_denote m env phi d TT = SOME ta ==>
       (!rho v.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d TT rho ==>
          CL_Model_Rules_IORel L env m phi d TT rho v ==>
          v = CL_SetTheory_pt L))
End

(* Lean: ConLeche.Model.Rules.GuardRowsSem  ConLeche/Model/Rules/Motive.lean:219-224 *)
Definition CL_Model_Rules_GuardRowsSem_def:
  CL_Model_Rules_GuardRowsSem L env m phi guardSort rows <=>
    !p.
      MEM p rows ==>
      (?t u.
         CL_Model_Rules_InferSemIO L env m phi (FST p) (SND p) t /\
         CL_Model_Rules_RedSem L env m phi (FST p) t (CL_Expr_sort u) /\
         CL_Rules_Red env (FST p) t (CL_Expr_sort u) /\
         CL_Level_zeroWhereZero guardSort u)
End

(* Lean: ConLeche.Model.Rules.FormerSortSem  ConLeche/Model/Rules/Motive.lean:236-246 *)
Definition CL_Model_Rules_FormerSortSem_def:
  CL_Model_Rules_FormerSortSem L env m phi d n e s <=>
    CL_Model_Rules_Frame d e ==>
    (!Deltaa ea.
       CL_Model_CtxOkS L env m phi d Deltaa e ==>
       CL_Verify_denote m env phi d e = SOME ea ==>
       (!rho.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d e rho ==>
          CL_Semantics_WellDenoted L rho ea ==>
          CL_SetModel_TowerEndsPt L n (CL_Semantics_interp L rho ea) (CL_Level_eval phi s)))
End

(* Lean: ConLeche.Model.Rules.InferSem  ConLeche/Model/Rules/Motive.lean:254-258 *)
Definition CL_Model_Rules_InferSem_def:
  (CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full d e t <=>
     CL_Model_Rules_InferSemFull L env m phi d e t) /\
  (CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_io d e t <=>
     CL_Model_Rules_InferSemIO L env m phi d e t)
End

(* Lean: ConLeche.Model.Rules.CertsFSem  ConLeche/Model/Rules/Motive.lean:283-300 *)
Definition CL_Model_Rules_CertsFSem_def:
  CL_Model_Rules_CertsFSem L env m phi d ty args <=>
    CL_Model_Rules_Frame d ty ==>
    (!Deltaa Ta vs.
       CL_Model_CtxOkS L env m phi d Deltaa ty ==>
       CL_Verify_denote m env phi d ty = SOME Ta ==>
       (!x. MEM x args ==> CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x) ==>
       CL_Verify_DenoteSpine m env phi d args vs ==>
       (?resta.
          !rho.
            CL_Semantics_Sat L Deltaa rho ==>
            CL_Model_LeavesGr L env m phi d ty rho ==>
            (!x. MEM x args ==> CL_Model_LeavesGr L env m phi d x rho) ==>
            CL_Semantics_WellDenoted L rho Ta ==>
            (!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x) /\
            CL_Model_TeleFitPA L rho Ta vs resta /\
            CL_Semantics_WellDenoted L rho resta))
End

(* Lean: ConLeche.Model.Rules.DefEqListSem  ConLeche/Model/Rules/Motive.lean:302-320 *)
Definition CL_Model_Rules_DefEqListSem_def:
  CL_Model_Rules_DefEqListSem L env m phi d ass bs <=>
    LENGTH ass = LENGTH bs /\
    (!Deltaa asa bsa.
       (!x. MEM x ass ==> CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x) ==>
       (!x. MEM x bs ==> CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x) ==>
       CL_Verify_DenoteSpine m env phi d ass asa ==>
       CL_Verify_DenoteSpine m env phi d bs bsa ==>
       (!rho.
          CL_Semantics_Sat L Deltaa rho ==>
          (!x. MEM x ass ==> CL_Model_LeavesGr L env m phi d x rho) ==>
          (!x. MEM x bs ==> CL_Model_LeavesGr L env m phi d x rho) ==>
          (!x. MEM x asa ==> CL_Semantics_WellDenoted L rho x) ==>
          (!x. MEM x bsa ==> CL_Semantics_WellDenoted L rho x) ==>
          (!p.
             MEM p (ZIP (MAP (CL_Semantics_interp L rho) asa, MAP (CL_Semantics_interp L rho) bsa)) ==>
             FST p <> CL_SetTheory_pt L ==>
             SND p <> CL_SetTheory_pt L ==>
             FST p = SND p)))
End

(* Lean: ConLeche.Model.Rules.UnitLikeSem  ConLeche/Model/Rules/Motive.lean:322-331 *)
Definition CL_Model_Rules_UnitLikeSem_def:
  CL_Model_Rules_UnitLikeSem L env m phi d TT <=>
    CL_Model_Rules_Frame d TT ==>
    (!Deltaa Ta.
       CL_Model_CtxOkS L env m phi d Deltaa TT ==>
       CL_Verify_denote m env phi d TT = SOME Ta ==>
       (!rho.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d TT rho ==>
          CL_Model_WellDenotedTy L rho Ta ==>
          (!x y.
             L.Mem x (CL_Semantics_interp L rho Ta) ==> L.Mem y (CL_Semantics_interp L rho Ta) ==> x = y)))
End

(* Lean: ConLeche.Model.Rules.UnitFieldsSem  ConLeche/Model/Rules/Motive.lean:333-343 *)
Definition CL_Model_Rules_UnitFieldsSem_def:
  CL_Model_Rules_UnitFieldsSem L env m phi d tele n <=>
    CL_Model_Rules_Frame d tele ==>
    (!Deltaa telea.
       CL_Model_CtxOkS L env m phi d Deltaa tele ==>
       CL_Verify_denote m env phi d tele = SOME telea ==>
       (!rho.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d tele rho ==>
          CL_Semantics_WellDenoted L rho telea ==>
          (!xs ys rx ry.
             LENGTH xs = n ==>
             LENGTH ys = n ==>
             CL_Model_TeleFit L rho telea xs rx ==>
             CL_Model_TeleFit L rho telea ys ry ==>
             xs = ys)))
End

(* Lean: ConLeche.Model.Rules.DefEqExpandSem  ConLeche/Model/Rules/Motive.lean:345-359 *)
Definition CL_Model_Rules_DefEqExpandSem_def:
  CL_Model_Rules_DefEqExpandSem L env m phi d a b TT <=>
    CL_Model_Rules_Frame d a ==>
    CL_Model_Rules_Frame d b ==>
    CL_Model_Rules_Frame d TT ==>
    (!Deltaa aa ba Ta.
       CL_Model_CtxOkS L env m phi d Deltaa a ==>
       CL_Model_CtxOkS L env m phi d Deltaa b ==>
       CL_Model_CtxOkS L env m phi d Deltaa TT ==>
       CL_Verify_denote m env phi d a = SOME aa ==>
       CL_Verify_denote m env phi d b = SOME ba ==>
       CL_Verify_denote m env phi d TT = SOME Ta ==>
       (!rho.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d a rho ==>
          CL_Model_LeavesGr L env m phi d b rho ==>
          CL_Model_LeavesGr L env m phi d TT rho ==>
          CL_Semantics_WellDenoted L rho aa ==>
          CL_Semantics_WellDenoted L rho ba ==>
          CL_Model_WellDenotedTy L rho Ta ==>
          L.Mem (CL_Semantics_interp L rho aa) (CL_Semantics_interp L rho Ta) ==>
          L.Mem (CL_Semantics_interp L rho ba) (CL_Semantics_interp L rho Ta) ==>
          CL_Semantics_interp L rho aa = CL_Semantics_interp L rho ba))
End
