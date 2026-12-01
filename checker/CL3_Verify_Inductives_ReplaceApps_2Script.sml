Theory CL3_Verify_Inductives_ReplaceApps_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Inductives_Positivity CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Subst_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem replaceApps_related_hole_defaults:
  !f f' b n e e' a a'.
    (!(c:CL_Name) (us:CL_Level list).
       case (f c us, f' c us) of
         (NONE, NONE) => T
       | (SOME x, SOME y) => CL_Expr_ErasedEq x y
       | _ => F) /\
    CL_Expr_ErasedEq e e' /\ CL_Expr_ErasedEq a a' ==>
    CL_Expr_ErasedEq
      (CL_Option_getD (CL_Expr_appHoleQ f b n e) a)
      (CL_Option_getD (CL_Expr_appHoleQ f' b n e') a')
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Expr_appHoleQ_def] >>
  `CL_Expr_phAppQ b e n = CL_Expr_phAppQ b e' n` by
    metis_tac [CL_Expr_phAppQ_erasedEq] >>
  pop_assum SUBST1_TAC >>
  Cases_on `CL_Expr_phAppQ b e' n` >> simp [CL_Option_getD_def] >>
  qpat_x_assum `!c us. _` (qspecl_then [`FST x`, `SND x`] mp_tac) >>
  Cases_on `f (FST x) (SND x)` >> Cases_on `f' (FST x) (SND x)` >>
  simp [CL_Option_getD_def]
QED

(* Lean: ConLeche.Expr.replaceApps_erasedEq  Verify_Inductives_ReplaceApps.lean:172 *)
(* Option.Rel CL_Expr_ErasedEq x y is unfolded: none/none, or some/some related *)
Theorem CL_Expr_replaceApps_erasedEq:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (f':CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num).
    (!(c:CL_Name) (us:CL_Level list).
       case (f c us, f' c us) of
         (NONE, NONE) => T
       | (SOME x, SOME y) => CL_Expr_ErasedEq x y
       | _ => F) ==>
    !(e:CL_Expr) (e':CL_Expr).
      CL_Expr_ErasedEq e e' ==>
      CL_Expr_ErasedEq (CL_Expr_replaceApps f b n e) (CL_Expr_replaceApps f' b n e')
Proof
  rpt gen_tac >> strip_tac >>
  Induct >> rpt gen_tac >> rename1 `CL_Expr_ErasedEq _ other ==> _` >>
  Cases_on `other` >> strip_tac >>
  gvs [CL_Expr_ErasedEq_def, CL_Expr_replaceApps_def] >>
  irule replaceApps_related_hole_defaults >>
  gvs [CL_Expr_ErasedEq_def]
QED
