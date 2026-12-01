Theory CL_Top
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set
  pair CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty
  CLT_Kernel_Basis_Eq CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat
  CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash
  CLT_Kernel_PropRead CLT_Kernel_PropWhen CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_Model_Rules_IORel CLT_Model_Rules_Inputs CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetModel_Ops CLT_SetModel_Tower CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic
  CLT_SetTheory_Core CLT_SetTheory_Derive_Choice CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot
  CLT_SetTheory_Derive_Sep CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU
  CLT_SetTheory_Derive_Univ CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed
  CLT_Verify_EnvPreds CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves
  CLT_Verify_Level CLT_Verify_ProjTele CLT_Verify_Shift CL_Model_Rules_Sound_1 CL_Model_Rules_Sound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


(* Umbrella theory of T2: each theorem below has EXACTLY the frozen statement of trusted_t2/TOP_STATEMENTS.txt
   (pasted verbatim) and is proved from the theorem of the same name. *)


Theorem CL_Model_Rules_iotaNoCert_sem:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi isK (cvj:CL_ConstantVal) TT us0 us.
        CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us0 ==>
        CL_iotaNoCert (CL_Env_findQ env) isK TT (LENGTH us) ==>
        CL_Model_Rules_IotaCaseSem L env m phi isK cvj us F))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_iotaNoCert_sem
QED

Theorem CL_Model_Rules_InferSemFull_global:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi d e t.
        CL_Model_Rules_InferSemFull L env m phi d e t ==>
        CL_Model_Rules_Frame d e ==>
        (!Deltaa ea.
           CL_Model_CtxOk L env m phi d Deltaa e ==>
           CL_Verify_denote m env phi d e = SOME ea ==>
           CL_Model_Rules_Frame d t /\
           CL_Model_Rules_LeavesSub t e /\
           (?ta.
              CL_Verify_denote m env phi d t = SOME ta /\
              CL_Model_Rules_Graded L Deltaa ea /\
              CL_Model_Rules_GradedTy L Deltaa ta /\
              (!rho.
                 CL_Semantics_Sat L Deltaa rho ==>
                 L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))))))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_2Theory.CL_Model_Rules_InferSemFull_global
QED

Theorem CL_Model_Rules_red_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d e e'. CL_Rules_Red env d e e' ==> CL_Model_Rules_RedSem L env m phi d e e')))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_red_sound
QED

Theorem CL_Model_Rules_defeq_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d a b. CL_Rules_DefEq env d a b ==> CL_Model_Rules_DefEqSem L env m phi d a b)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_defeq_sound
QED

Theorem CL_Model_Rules_defEqExpand_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d a b TT.
           CL_Rules_DefEqExpand env d a b TT ==> CL_Model_Rules_DefEqExpandSem L env m phi d a b TT)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_defEqExpand_sound
QED

Theorem CL_Model_Rules_unitLike_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d TT. CL_Rules_UnitLike env d TT ==> CL_Model_Rules_UnitLikeSem L env m phi d TT)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_unitLike_sound
QED

Theorem CL_Model_Rules_unitFields_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d tele n. CL_Rules_UnitFields env d tele n ==> CL_Model_Rules_UnitFieldsSem L env m phi d tele n)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_unitFields_sound
QED

Theorem CL_Model_Rules_defEqLams_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d a b. CL_Rules_DefEqLams env d a b ==> CL_Model_Rules_DefEqLamsSem L env m phi d a b)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_defEqLams_sound
QED

Theorem CL_Model_Rules_infer_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!g d e t. CL_Rules_Infer env g d e t ==> CL_Model_Rules_InferSem L env m phi g d e t)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_infer_sound
QED

Theorem CL_Model_Rules_prop_pt_io:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!g d TT tt.
           CL_Rules_Infer env g d TT tt ==>
           g = CL_Rules_Grade_io ==>
           CL_Model_Rules_InferSem L env m phi g d TT tt ==>
           (!w.
              CL_Rules_Red env d tt (CL_Expr_sort w) ==>
              CL_Model_Rules_RedSem L env m phi d tt (CL_Expr_sort w) ==>
              CL_Level_eval phi w = 0 ==>
              CL_Model_Rules_PropPt L env m phi d TT))))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_prop_pt_io
QED

Theorem CL_Model_Rules_formerSort_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d n e s. CL_Rules_FormerSort env d n e s ==> CL_Model_Rules_FormerSortSem L env m phi d n e s)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_formerSort_sound
QED

Theorem CL_Model_Rules_iotaCase_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!(cvj:CL_ConstantVal) TT us0.
           CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us0 ==>
           (!isK us c3.
              CL_Rules_IotaCase env isK TT us c3 ==> CL_Model_Rules_IotaCaseSem L env m phi isK cvj us c3))))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_iotaCase_sound
QED

Theorem CL_Model_Rules_iotaCaseS_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!(cvj:CL_ConstantVal) TT us0.
           CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us0 ==>
           (!isK us c3.
              CL_Rules_IotaCaseS env isK TT us c3 ==> CL_Model_Rules_IotaCaseSem L env m phi isK cvj us c3))))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_iotaCaseS_sound
QED

Theorem CL_Model_Rules_projGuard_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!(entry:CL_ProjEntry) us.
           CL_Rules_ProjGuard env entry us ==> CL_Model_Rules_ProjGuardSem L env m phi entry us)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_projGuard_sound
QED

Theorem CL_Model_Rules_guardRows_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!guardSort rows.
           CL_Rules_GuardRows env guardSort rows ==> CL_Model_Rules_GuardRowsSem L env m phi guardSort rows)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_1Theory.CL_Model_Rules_guardRows_sound
QED

Theorem CL_Model_Rules_certsF_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d ty args. CL_Rules_CertsF env d ty args ==> CL_Model_Rules_CertsFSem L env m phi d ty args)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_2Theory.CL_Model_Rules_certsF_sound
QED

Theorem CL_Model_Rules_defEqList_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d ass bs. CL_Rules_DefEqList env d ass bs ==> CL_Model_Rules_DefEqListSem L env m phi d ass bs)))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_2Theory.CL_Model_Rules_defEqList_sound
QED

Theorem CL_Model_Rules_red_sound_ty:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d e e'.
           CL_Rules_Red env d e e' ==>
           CL_Model_Rules_Frame d e ==>
           (!Deltaa ea.
              CL_Model_CtxOk L env m phi d Deltaa e ==>
              CL_Verify_denote m env phi d e = SOME ea ==>
              CL_Model_Rules_GradedTy L Deltaa ea ==>
              CL_Model_Rules_Frame d e' /\
              CL_Model_Rules_LeavesSub e' e /\
              (?ea'.
                 CL_Verify_denote m env phi d e' = SOME ea' /\
                 CL_Model_Rules_GradedTy L Deltaa ea' /\
                 (!rho.
                    CL_Semantics_Sat L Deltaa rho ==>
                    CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea'))))))
Proof
  ACCEPT_TAC CL_Model_Rules_Sound_2Theory.CL_Model_Rules_red_sound_ty
QED
