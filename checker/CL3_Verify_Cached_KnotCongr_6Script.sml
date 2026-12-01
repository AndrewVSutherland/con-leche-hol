Theory CL3_Verify_Cached_KnotCongr_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT3_Kernel_FEnv CLT_Kernel_Env CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Kernel_Error CLT_Kernel_Name CL3_Verify_Cached_KnotCongr_1 CL3_Verify_Cached_KnotCongr_2
  CL3_Verify_Cached_KnotCongr_3 CL3_Verify_Cached_KnotCongr_4 CL3_Verify_Cached_KnotCongr_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val slots_unfold =
  simp [Once CL_Cached_whnfCoreI_def, Once CL_Cached_whnfI_def,
        Once CL_Cached_inferI_def, Once CL_Cached_defeqI_def,
        Once CL_Cached_defeqEI_def];

(* Lean: ConLeche.Cached.slotsEq  Verify_Cached_KnotCongr.lean:681 *)
Theorem CL_Cached_slotsEq:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
       (!(lv:num). CL_Cached_SlotsEq mode fe1 fe2 lv))
Proof
  rpt strip_tac >>
  Induct_on `lv` >-
    (simp [CL_Cached_SlotsEq_def, FUN_EQ_THM] >> slots_unfold >> slots_unfold) >>
  `!eager. CL_Cached_whnfCoreBodyI mode fe1 eager lv =
           CL_Cached_whnfCoreBodyI mode fe2 eager lv` by
    metis_tac [CL_Cached_whnfCoreBodyI_congr] >>
  `!eager. CL_Cached_whnfBodyI mode fe1 eager lv =
           CL_Cached_whnfBodyI mode fe2 eager lv` by
    metis_tac [CL_Cached_whnfBodyI_congr] >>
  `!eager. CL_Cached_inferBodyI mode fe1 eager lv =
           CL_Cached_inferBodyI mode fe2 eager lv` by
    metis_tac [CL_Cached_inferBodyI_congr] >>
  `!eager. CL_Cached_inferBodyIOI mode fe1 eager lv =
           CL_Cached_inferBodyIOI mode fe2 eager lv` by
    metis_tac [CL_Cached_inferBodyIOI_congr] >>
  `!eager. CL_Cached_defeqBodyI mode fe1 eager lv =
           CL_Cached_defeqBodyI mode fe2 eager lv` by
    metis_tac [CL_Cached_defeqBodyI_congr] >>
  simp [CL_Cached_SlotsEq_def, FUN_EQ_THM] >> slots_unfold >> slots_unfold
QED

(* Lean: ConLeche.Cached.knotI_congr  Verify_Cached_KnotCongr.lean:704 *)
Theorem CL_Cached_knotI_congr:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
       CL_Cached_whnfCoreI mode fe1 = CL_Cached_whnfCoreI mode fe2 /\
       CL_Cached_whnfI mode fe1 = CL_Cached_whnfI mode fe2 /\
       CL_Cached_inferI mode fe1 = CL_Cached_inferI mode fe2 /\
       CL_Cached_defeqI mode fe1 = CL_Cached_defeqI mode fe2 /\
       CL_Cached_defeqEI mode fe1 = CL_Cached_defeqEI mode fe2 /\
       CL_Cached_ensureSortI mode fe1 = CL_Cached_ensureSortI mode fe2)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `!lv. CL_Cached_SlotsEq mode fe1 fe2 lv` by metis_tac [CL_Cached_slotsEq] >>
  rpt conj_tac >> ntac 2 (irule EQ_EXT >> gen_tac) >|
  [metis_tac [CL_Cached_SlotsEq_def],
   metis_tac [CL_Cached_SlotsEq_def],
   metis_tac [CL_Cached_SlotsEq_def],
   metis_tac [CL_Cached_SlotsEq_def],
   metis_tac [CL_Cached_SlotsEq_def],
   metis_tac [CL_Cached_ensureSortI_congr]]
QED
