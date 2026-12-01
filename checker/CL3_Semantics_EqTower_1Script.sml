Theory CL3_Semantics_EqTower_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote_VClosed
  CLT_Verify_EnvPreds CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Verify_EnvPreds_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.eqValT  Semantics_EqTower.lean:20 *)
Definition CL_Semantics_eqValT_def:
  (CL_Semantics_eqValT : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_lam (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_lam (CL_Term_Term_bvar 0)
         (CL_Term_Term_lam (CL_Term_Term_bvar 1)
            (CL_Term_Term_eqE (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))))
End
(* Lean: ConLeche.Semantics.eqReflValT  Semantics_EqTower.lean:25 *)
Definition CL_Semantics_eqReflValT_def:
  (CL_Semantics_eqReflValT : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_lam (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_lam (CL_Term_Term_bvar 0) CL_Term_Term_prf)
End
(* Lean: ConLeche.Semantics.eqRecValT  Semantics_EqTower.lean:29 *)
Definition CL_Semantics_eqRecValT_def:
  (CL_Semantics_eqRecValT : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_lam (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_lam (CL_Term_Term_bvar 0)
         (CL_Term_Term_lam
            (CL_Term_Term_pi (CL_Term_Term_bvar 1)
               (CL_Term_Term_pi
                  (CL_Term_Term_mkAppN (CL_Semantics_eqValT psi)
                     [CL_Term_Term_bvar 2; CL_Term_Term_bvar 1; CL_Term_Term_bvar 0])
                  (CL_Term_Term_sort (psi CL_u1N))))
            (CL_Term_Term_lam
               (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_bvar 1))
                  (CL_Term_Term_mkAppN (CL_Semantics_eqReflValT psi)
                     [CL_Term_Term_bvar 2; CL_Term_Term_bvar 1]))
               (CL_Term_Term_lam (CL_Term_Term_bvar 3)
                  (CL_Term_Term_lam
                     (CL_Term_Term_mkAppN (CL_Semantics_eqValT psi)
                        [CL_Term_Term_bvar 4; CL_Term_Term_bvar 3; CL_Term_Term_bvar 0])
                     (CL_Term_Term_bvar 2))))))
End
(* Lean: ConLeche.Semantics.eqValT_closed  Semantics_EqTower.lean:47 *)
Theorem CL_Semantics_eqValT_closed:
  !(psi:CL_Name -> num). CL_Term_Term_Closed (CL_Semantics_eqValT psi)
Proof
  simp [CL_Semantics_eqValT_def, CL_Term_Term_Closed_def,
        CL_Term_Term_bvarsBelow_def]
QED
(* Lean: ConLeche.Semantics.eqReflValT_closed  Semantics_EqTower.lean:53 *)
Theorem CL_Semantics_eqReflValT_closed:
  !(psi:CL_Name -> num). CL_Term_Term_Closed (CL_Semantics_eqReflValT psi)
Proof
  simp [CL_Semantics_eqReflValT_def, CL_Term_Term_Closed_def,
        CL_Term_Term_bvarsBelow_def]
QED
(* Lean: ConLeche.Semantics.eqRecValT_closed  Semantics_EqTower.lean:59 *)
Theorem CL_Semantics_eqRecValT_closed:
  !(psi:CL_Name -> num). CL_Term_Term_Closed (CL_Semantics_eqRecValT psi)
Proof
  simp [CL_Semantics_eqRecValT_def, CL_Semantics_eqValT_def,
        CL_Semantics_eqReflValT_def, CL_Term_Term_mkAppN_def,
        CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def]
QED
