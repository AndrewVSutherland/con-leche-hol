Theory CL3_Model_Env_CanonCrest_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.constsBound_instPisWith  Model_Env_CanonCrest.lean:31 *)
Theorem CL_Model_constsBound_instPisWith:
  !(env0:CL_Env) (ass:CL_Expr list) (e:CL_Expr) (r:CL_Expr).
    (!(a:CL_Expr). MEM a ass ==> CL_Verify_ConstsBound env0 a) ==>
    CL_Verify_ConstsBound env0 e ==>
    CL_instPisWith ass e = SOME r ==>
    CL_Verify_ConstsBound env0 r
Proof
  gen_tac >> Induct_on `ass`
  >- simp [CL_instPisWith_def]
  >> Cases_on `e`
  >> simp [CL_instPisWith_def, CL_Verify_ConstsBound_def]
  >> rpt strip_tac
  >> metis_tac [CL_Verify_ConstsBound_instantiate1]
QED

Theorem constsBound_appHole_getD[local]:
  !env0 f b n e fallback.
    (!c us r. f c us = SOME r ==> CL_Verify_ConstsBound env0 r) ==>
    CL_Verify_ConstsBound env0 fallback ==>
    CL_Verify_ConstsBound env0 (CL_Option_getD (CL_Expr_appHoleQ f b n e) fallback)
Proof
  rpt gen_tac >> Cases_on `CL_Expr_appHoleQ f b n e`
  >> simp [CL_Option_getD_def]
  >> metis_tac [CL_Expr_appHoleQ_some]
QED

(* Lean: ConLeche.Model.constsBound_replaceApps  Model_Env_CanonCrest.lean:46 *)
Theorem CL_Model_constsBound_replaceApps:
  !(env0:CL_Env) (f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num).
    (!(c:CL_Name) (us:CL_Level list) (e:CL_Expr). f c us = SOME e ==> CL_Verify_ConstsBound env0 e) ==>
    (!(e:CL_Expr).
       CL_Verify_ConstsBound env0 e ==> CL_Verify_ConstsBound env0 (CL_Expr_replaceApps f b n e))
Proof
  rpt gen_tac >> strip_tac >> Induct
  >> simp [CL_Expr_replaceApps_def, CL_Verify_ConstsBound_def]
  >> rpt gen_tac >> strip_tac
  >> irule constsBound_appHole_getD
  >> fs [CL_Verify_ConstsBound_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.mem_canonParams  Model_Env_CanonCrest.lean:91 *)
Theorem CL_Model_mem_canonParams:
  !(nP:num) (x:CL_Expr).
    MEM x (CL_Model_canonParams nP) ==>
    (?(i:num). i < nP /\ x = CL_Expr_fvar i (CL_Expr_sort CL_Level_zero))
Proof
  simp [CL_Model_canonParams_def, CL_nestPhs_def, MEM_MAP, MEM_COUNT_LIST]
  >> metis_tac []
QED

(* Lean: ConLeche.Model.canonOf_constsBound  Model_Env_CanonCrest.lean:96 *)
Theorem CL_Model_canonOf_constsBound:
  !(env0:CL_Env) (ty:CL_Expr) (A:CL_Expr).
    CL_Verify_ConstsBound env0 ty ==> CL_Model_CanonOf ty A ==> CL_Verify_ConstsBound env0 A
Proof
  simp [CL_Model_CanonOf_def, CL_nestCanonCrest_def, OPTION_MAP_EQ_SOME]
  >> rpt strip_tac >> gvs []
  >> qmatch_goalsub_rename_tac `CL_Expr_replaceApps (CL_nestCanonSub names us n) 0 n t`
  >> `!c v h. CL_nestCanonSub names us n c v = SOME h ==>
              CL_Verify_ConstsBound env0 h` by
     (rpt strip_tac >> drule CL_nestCanonSub_some
      >> strip_tac >> gvs [CL_Verify_ConstsBound_def])
  >> `!a. MEM a (CL_nestPhs n) ==> CL_Verify_ConstsBound env0 a` by
     (rpt strip_tac
      >> drule (REWRITE_RULE [CL_Model_canonParams_def] CL_Model_mem_canonParams)
      >> strip_tac >> gvs [CL_Verify_ConstsBound_def])
  >> `CL_Verify_ConstsBound env0 t` by metis_tac [CL_Model_constsBound_instPisWith]
  >> metis_tac [CL_Model_constsBound_replaceApps]
QED

(* Lean: ConLeche.Model.canonParams_getElem?  Model_Env_CanonCrest.lean:108 *)
Theorem CL_Model_canonParams_getElemQ:
  !(nP:num) (i:num) (x:CL_Expr).
    oEL i (CL_Model_canonParams nP) = SOME x ==> x = CL_Expr_fvar i (CL_Expr_sort CL_Level_zero)
Proof
  rw [CL_Model_canonParams_def, CL_nestPhs_def, oEL_THM,
      LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]
QED

(* Lean: ConLeche.Model.canonParams_length  Model_Env_CanonCrest.lean:115 *)
Theorem CL_Model_canonParams_length:
  !(nP:num). LENGTH (CL_Model_canonParams nP) = nP
Proof
  simp [CL_Model_canonParams_def, CL_nestPhs_def, LENGTH_COUNT_LIST]
QED
