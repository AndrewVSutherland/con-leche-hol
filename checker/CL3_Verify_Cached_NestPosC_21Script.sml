Theory CL3_Verify_Cached_NestPosC_21
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
  CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17
  CL3_Verify_Cached_NestPosC_18 CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.SeedWS  Verify_Cached_NestPosC.lean:645 *)
Definition CL_Cached_SeedWS_def:
  (CL_Cached_SeedWS : num -> CL_NestKey # num -> bool) (d:num) (k:CL_NestKey # num) <=>
    CL_Cached_AllWS d (FST k).ds
End

(* Lean: ConLeche.Cached.SeedWS.eq  Verify_Cached_NestPosC.lean:648 *)
Theorem CL_Cached_SeedWS_eq:
  !(d:num) (key:CL_NestKey) (n:num). CL_Cached_SeedWS d (key, n) <=> CL_Cached_AllWS d key.ds
Proof
  simp [CL_Cached_SeedWS_def]
QED
