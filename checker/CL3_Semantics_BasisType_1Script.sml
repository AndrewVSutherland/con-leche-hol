Theory CL3_Semantics_BasisType_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CLT3_Cached_CheckerC CLT3_Cached_CoreC CLT3_Cached_Decls CLT3_Cached_ExprNodes
  CLT3_Cached_ExprOpsC CLT3_Cached_IndBlock CLT3_Cached_IndPass CLT3_Cached_IndPositivity CLT3_Cached_IndRec
  CLT3_Cached_IndTail CLT3_Cached_IotaReadC CLT3_Cached_Justify CLT3_Cached_Needs CLT3_Cached_ParsedC
  CLT3_Cached_StateC CLT3_IsModel CLT3_Kernel_Basis CLT3_Kernel_Basis_And CLT3_Kernel_Basis_Empty
  CLT3_Kernel_Basis_Eq CLT3_Kernel_Basis_False CLT3_Kernel_Basis_Names CLT3_Kernel_Basis_Nat
  CLT3_Kernel_Basis_Quot CLT3_Kernel_Canon CLT3_Kernel_Checker CLT3_Kernel_CheckerBase CLT3_Kernel_Core
  CLT3_Kernel_CoreDefs CLT3_Kernel_DeclCheck CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_Expr
  CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockRec
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_IotaEq
  CLT3_Kernel_Inductives_IotaRead CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_Install CLT3_Kernel_Level CLT3_Kernel_Name CLT3_Kernel_NatOpPinSet CLT3_Kernel_PropRead
  CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms CLT3_Kernel_TrustPins CLT3_Prelude CL_EvalLemmas
  CL_Kernel_CoreDefs_1 CL_Kernel_ExprOps_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_Name_1
  CL_Kernel_PropWhen_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Env_EnvModel_1
  CL_Model_Env_Laws_1 CL_Model_OpenedCtx_1 CL_Model_OpenedCtx_2 CL_Model_Reading_Levels_1
  CL_Model_Reading_Levels_2 CL_Model_Rules_CertsSound_1 CL_Model_Rules_DefEqSoundKit_1
  CL_Model_Rules_DefEqSoundKit_2 CL_Model_Rules_DefEqSound_1 CL_Model_Rules_DefEqSound_2
  CL_Model_Rules_DefEqSound_3 CL_Model_Rules_DefEqSound_4 CL_Model_Rules_DefEqSound_5
  CL_Model_Rules_EtaSoundKit_1 CL_Model_Rules_FormerSound_1 CL_Model_Rules_GuardSound_1
  CL_Model_Rules_GuardSound_2 CL_Model_Rules_IORel_1 CL_Model_Rules_InferSoundKit_1
  CL_Model_Rules_InferSoundKit_2 CL_Model_Rules_InferSoundKit_3 CL_Model_Rules_InferSoundKit_4
  CL_Model_Rules_InferSound_1 CL_Model_Rules_InferSound_10 CL_Model_Rules_InferSound_11
  CL_Model_Rules_InferSound_12 CL_Model_Rules_InferSound_2 CL_Model_Rules_InferSound_3
  CL_Model_Rules_InferSound_4 CL_Model_Rules_InferSound_5 CL_Model_Rules_InferSound_6
  CL_Model_Rules_InferSound_7 CL_Model_Rules_InferSound_8 CL_Model_Rules_InferSound_9
  CL_Model_Rules_IotaSoundKit_1 CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3
  CL_Model_Rules_IotaSound_1 CL_Model_Rules_IotaSound_2 CL_Model_Rules_IotaSound_3 CL_Model_Rules_IotaSound_4
  CL_Model_Rules_Motive_1 CL_Model_Rules_ProofFastSound_1 CL_Model_Rules_ProofFastSound_2
  CL_Model_Rules_ProofFastSound_3 CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2
  CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_RedSound_1 CL_Model_Rules_RedSound_2
  CL_Model_Rules_RedSound_3 CL_Model_Rules_Sound_1 CL_Model_Rules_Sound_2 CL_Model_Rules_UnitSound_1
  CL_Model_Rules_UnitSound_2 CL_Model_Rules_UnitSound_3 CL_Model_Rules_UnitSound_4
  CL_Model_WellDenotedTransport_1 CL_Rules_Rigid_1 CL_Semantics_BasisOk_1 CL_Semantics_DefEqList_1
  CL_Semantics_DefEqStep_1 CL_Semantics_Frame_1 CL_Semantics_Interp_1 CL_Semantics_Kit_1
  CL_Semantics_LitParams_1 CL_Semantics_LitStep_1 CL_Semantics_Sat_1 CL_Semantics_Skeleton_1
  CL_Semantics_Tower_TowerKit_1 CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_SetModel_Ops_1
  CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetModel_TupleTower_1 CL_SetTheory_Basic_1 CL_SetTheory_Core_1
  CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2
  CL_SetTheory_Derive_Pair_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Sep_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_Tg_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2
  CL_SetTheory_Derive_Univ_1 CL_SetTheory_Derive_Universe_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Term_Syntax_1
  CL_Verify_Abstract_1 CL_Verify_Denote_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_IndFrame_1
  CL_Verify_Denote_IndFrame_2 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3
  CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1
  CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_Pinned_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2
  CL_Verify_Denote_Shift_3 CL_Verify_Denote_StrLit_1 CL_Verify_Denote_TeleOpen_1 CL_Verify_Denote_VClosed_1
  CL_Verify_EnvGuards_1 CL_Verify_EnvGuards_2 CL_Verify_EnvPreds_1 CL_Verify_EnvWF_1 CL_Verify_InferLeaves_1
  CL_Verify_InferLeaves_2 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_Verify_InstLevels_1
  CL_Verify_InstList_1 CL_Verify_InstSpine_1 CL_Verify_IotaReduct_1 CL_Verify_Leaves_1 CL_Verify_Level_1
  CL_Verify_Level_2 CL_Verify_LooseBVar_1 CL_Verify_ProjGuard_1 CL_Verify_ProjGuard_2 CL_Verify_ProjGuard_3
  CL_Verify_ProjTele_1 CL_Verify_PropReadInst_1 CL_Verify_PropReadInst_2 CL_Verify_PropReadInst_3
  CL_Verify_PropRead_1 CL_Verify_PropWhen_1 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Verify_StrLitExpr_1
  CL_Verify_Subst_1 CL_Verify_Subst_2 CL_T3FEnvOk CL_T3Instances CL_T3InstancesPairM CL_T3Lemmas CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Term_Const_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.natTyAV  Semantics_BasisType.lean:49 *)
Definition CL_Semantics_natTyAV_def:
  (CL_Semantics_natTyAV : CL_Term_Term) = CL_Term_Term_const CL_Term_BConst_nat []
End

(* Lean: ConLeche.Semantics.natZeroAV  Semantics_BasisType.lean:51 *)
Definition CL_Semantics_natZeroAV_def:
  (CL_Semantics_natZeroAV : CL_Term_Term) = CL_Term_Term_const CL_Term_BConst_natZero []
End

(* Lean: ConLeche.Semantics.natSuccAV  Semantics_BasisType.lean:53 *)
Definition CL_Semantics_natSuccAV_def:
  (CL_Semantics_natSuccAV : CL_Term_Term -> CL_Term_Term) (e:CL_Term_Term) =
    CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_natSucc []) e
End

(* Lean: ConLeche.Semantics.punitAV  Semantics_BasisType.lean:55 *)
Definition CL_Semantics_punitAV_def:
  (CL_Semantics_punitAV : num -> CL_Term_Term) (u:num) = CL_Term_Term_const CL_Term_BConst_punit [u]
End

(* Lean: ConLeche.Semantics.psigmaAV  Semantics_BasisType.lean:57 *)
Definition CL_Semantics_psigmaAV_def:
  (CL_Semantics_psigmaAV : num -> num -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term) (u:num) (v:num)
    (A:CL_Term_Term)
    (B:CL_Term_Term) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_psigma [u; v]) [A; B]
End

(* Lean: ConLeche.Semantics.quotAV  Semantics_BasisType.lean:60 *)
Definition CL_Semantics_quotAV_def:
  (CL_Semantics_quotAV : num -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term) (u:num) (A:CL_Term_Term)
    (r:CL_Term_Term) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_quot [u]) [A; r]
End

(* Lean: ConLeche.Semantics.quotMkAV  Semantics_BasisType.lean:63 *)
Definition CL_Semantics_quotMkAV_def:
  (CL_Semantics_quotMkAV : num -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term) (u:num)
    (A:CL_Term_Term)
    (r:CL_Term_Term)
    (a:CL_Term_Term) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_quotMk [u]) [A; r; a]
End

(* Lean: ConLeche.Semantics.arrowA  Semantics_BasisType.lean:67 *)
Definition CL_Semantics_arrowA_def:
  (CL_Semantics_arrowA : CL_Term_Term -> CL_Term_Term -> CL_Term_Term) (A:CL_Term_Term) (B:CL_Term_Term) =
    CL_Term_Term_pi A (CL_Term_Term_lift B)
End

(* Lean: ConLeche.Semantics.relAV  Semantics_BasisType.lean:70 *)
Definition CL_Semantics_relAV_def:
  (CL_Semantics_relAV : CL_Term_Term -> CL_Term_Term) (A:CL_Term_Term) =
    CL_Term_Term_pi A (CL_Term_Term_pi (CL_Term_Term_lift A) (CL_Term_Term_sort 0))
End

(* Lean: ConLeche.Semantics.negTyAV  Semantics_BasisType.lean:76 *)
Definition CL_Semantics_negTyAV_def:
  (CL_Semantics_negTyAV : CL_Term_Term -> CL_Term_Term) (A:CL_Term_Term) =
    CL_Semantics_arrowA A (CL_Term_emptyT 0)
End

(* Lean: ConLeche.Semantics.ndTowerAV  Semantics_BasisType.lean:97 *)
Definition CL_Semantics_ndTowerAV_def:
  (CL_Semantics_ndTowerAV : num -> (num -> CL_Term_Term) -> num -> num -> num -> CL_Term_Term) (r:num)
    (G:num -> CL_Term_Term)
    _
    _
    0 =
    CL_Term_Term_const CL_Term_BConst_punit [r] /\
  (CL_Semantics_ndTowerAV : num -> (num -> CL_Term_Term) -> num -> num -> num -> CL_Term_Term) (r:num)
    (G:num -> CL_Term_Term)
    (s:num)
    (d:num)
    (SUC (n:num)) =
    CL_Term_Term_app
      (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_psigma [r; r]) (CL_Term_Term_liftN d (G s) 0))
      (CL_Term_Term_lam (CL_Term_Term_liftN d (G s) 0) (CL_Semantics_ndTowerAV r G (s + 1) (d + 1) n))
End

(* Lean: ConLeche.Semantics.tupleSortsAV  Semantics_BasisType.lean:107 *)
Definition CL_Semantics_tupleSortsAV_def:
  (CL_Semantics_tupleSortsAV : num -> num list -> CL_Term_Term) (k:num) (us:num list) =
    CL_Semantics_ndTowerAV (CL_Term_tupleIdxSort us) (\(m:num). CL_Term_Term_sort (CL_Term_lv us m)) 0 0 k
End

(* Lean: ConLeche.Semantics.tupleFamsAV  Semantics_BasisType.lean:111 *)
Definition CL_Semantics_tupleFamsAV_def:
  (CL_Semantics_tupleFamsAV : num -> num list -> num -> CL_Term_Term) (k:num) (us:num list) (j:num) =
    CL_Semantics_ndTowerAV (CL_Term_tupleFamSort k us)
      (\(m:num).
         CL_Term_Term_pi (CL_Verify_projNV m (CL_Term_Term_bvar j)) (CL_Term_Term_sort (CL_Term_lv us k)))
      0
      0
      k
End

(* Lean: ConLeche.Semantics.BConst.typeAV  Semantics_BasisType.lean:119 *)
Definition CL_Semantics_BConst_typeAV_def:
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_nat _ =
    CL_Term_Term_sort 1 /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_natZero _ =
    CL_Semantics_natTyAV /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_natSucc _ =
    CL_Semantics_arrowA CL_Semantics_natTyAV CL_Semantics_natTyAV /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_natRec
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     CL_Term_Term_pi (CL_Semantics_arrowA CL_Semantics_natTyAV (CL_Term_Term_sort u))
       (CL_Term_Term_pi (CL_Term_Term_app (CL_Term_Term_bvar 0) CL_Semantics_natZeroAV)
          (CL_Term_Term_pi
             (CL_Term_Term_pi CL_Semantics_natTyAV
                (CL_Term_Term_pi (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0))
                   (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Semantics_natSuccAV (CL_Term_Term_bvar 1)))))
             (CL_Term_Term_pi CL_Semantics_natTyAV
                (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0)))))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_punit
    (us:num list) =
    CL_Term_Term_sort (CL_Term_lv us 0) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_punitUnit
    (us:num list) =
    CL_Semantics_punitAV (CL_Term_lv us 0) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_psigma
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     let v = CL_Term_lv us 1 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi (CL_Semantics_arrowA (CL_Term_Term_bvar 0) (CL_Term_Term_sort v))
          (CL_Term_Term_sort (MAX u v)))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_psigmaMk
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     let v = CL_Term_lv us 1 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi (CL_Semantics_arrowA (CL_Term_Term_bvar 0) (CL_Term_Term_sort v))
          (CL_Term_Term_pi (CL_Term_Term_bvar 1)
             (CL_Term_Term_pi (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))
                (CL_Semantics_psigmaAV u v (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 2)))))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_empty
    (us:num list) =
    CL_Term_Term_sort (CL_Term_lv us 0) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_emptyRec
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     let v = CL_Term_lv us 1 in
     CL_Term_Term_pi (CL_Semantics_arrowA (CL_Term_emptyT u) (CL_Term_Term_sort v))
       (CL_Term_Term_pi (CL_Term_emptyT u) (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0)))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_quot
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi (CL_Semantics_relAV (CL_Term_Term_bvar 0)) (CL_Term_Term_sort u))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_quotMk
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi (CL_Semantics_relAV (CL_Term_Term_bvar 0))
          (CL_Term_Term_pi (CL_Term_Term_bvar 1)
             (CL_Semantics_quotAV u (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1))))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_quotLift
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     let v = CL_Term_lv us 1 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi (CL_Semantics_relAV (CL_Term_Term_bvar 0))
          (CL_Term_Term_pi (CL_Term_Term_sort v)
             (CL_Term_Term_pi (CL_Term_Term_pi (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1))
                (CL_Term_Term_pi
                   (CL_Term_Term_pi (CL_Term_Term_bvar 3)
                      (CL_Term_Term_pi (CL_Term_Term_bvar 4)
                         (CL_Term_Term_pi
                            (CL_Term_Term_mkAppN (CL_Term_Term_bvar 4)
                               [CL_Term_Term_bvar 1; CL_Term_Term_bvar 0])
                            (CL_Term_Term_eqE (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 2))
                               (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 1))))))
                   (CL_Term_Term_pi (CL_Semantics_quotAV u (CL_Term_Term_bvar 4) (CL_Term_Term_bvar 3))
                      (CL_Term_Term_bvar 3))))))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_quotInd
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi (CL_Semantics_relAV (CL_Term_Term_bvar 0))
          (CL_Term_Term_pi
             (CL_Term_Term_pi (CL_Semantics_quotAV u (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))
                (CL_Term_Term_sort 0))
             (CL_Term_Term_pi
                (CL_Term_Term_pi (CL_Term_Term_bvar 2)
                   (CL_Term_Term_app (CL_Term_Term_bvar 1)
                      (CL_Semantics_quotMkAV u (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 2)
                         (CL_Term_Term_bvar 0))))
                (CL_Term_Term_pi (CL_Semantics_quotAV u (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 2))
                   (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0))))))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_quotSound
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi (CL_Semantics_relAV (CL_Term_Term_bvar 0))
          (CL_Term_Term_pi (CL_Term_Term_bvar 1)
             (CL_Term_Term_pi (CL_Term_Term_bvar 2)
                (CL_Term_Term_pi
                   (CL_Term_Term_mkAppN (CL_Term_Term_bvar 2) [CL_Term_Term_bvar 1; CL_Term_Term_bvar 0])
                   (CL_Term_Term_eqE
                      (CL_Semantics_quotMkAV u (CL_Term_Term_bvar 4) (CL_Term_Term_bvar 3)
                         (CL_Term_Term_bvar 2))
                      (CL_Semantics_quotMkAV u (CL_Term_Term_bvar 4) (CL_Term_Term_bvar 3)
                         (CL_Term_Term_bvar 1)))))))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_propext _ =
    CL_Term_Term_pi (CL_Term_Term_sort 0)
      (CL_Term_Term_pi (CL_Term_Term_sort 0)
         (CL_Term_Term_pi (CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 1))
            (CL_Term_Term_pi (CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 3))
               (CL_Term_Term_eqE (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 2))))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_choice
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi (CL_Semantics_negTyAV (CL_Semantics_negTyAV (CL_Term_Term_bvar 0)))
          (CL_Term_Term_bvar 1))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) CL_Term_BConst_lfpFam
    (us:num list) =
    (let u = CL_Term_lv us 0 in
     let w = CL_Term_lv us 1 in
     CL_Term_Term_pi (CL_Term_Term_sort u)
       (CL_Term_Term_pi
          (CL_Semantics_arrowA (CL_Semantics_arrowA (CL_Term_Term_bvar 0) (CL_Term_Term_sort w))
             (CL_Semantics_arrowA (CL_Term_Term_bvar 0) (CL_Term_Term_sort w)))
          (CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Term_Term_sort w)))) /\
  (CL_Semantics_BConst_typeAV : CL_Term_BConst -> num list -> CL_Term_Term) (CL_Term_BConst_lfpTuple k)
    (us:num list) =
    CL_Term_Term_pi (CL_Semantics_tupleSortsAV k us)
      (CL_Term_Term_pi (CL_Term_Term_pi (CL_Semantics_tupleFamsAV k us 0) (CL_Semantics_tupleFamsAV k us 1))
         (CL_Semantics_tupleFamsAV k us 1))
End
