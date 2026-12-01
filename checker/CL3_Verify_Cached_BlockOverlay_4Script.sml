Theory CL3_Verify_Cached_BlockOverlay_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_FEnv CLT_Kernel_Name CL3_Verify_Cached_BlockOverlay_1 CL3_Verify_Cached_BlockOverlay_2
  CL3_Verify_Cached_BlockOverlay_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem find_append_option[local]:
  !xs ys P. FIND P (xs ++ ys) =
    (case FIND P xs of NONE => FIND P ys | SOME x => SOME x)
Proof
  Induct >> simp [FIND_thm] >> rw []
QED

(* Lean: ConLeche.Cached.pushAll_shape  Verify_Cached_BlockOverlay.lean:73 *)
(* The Lean proof uses the proof fields of fe: CL_FEnv_ok fe added (guide). Option.or a b = case a of SOME => a | NONE => b *)
Theorem CL_Cached_pushAll_shape:
  !(cis:CL_ConstantInfo list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (CL_FEnv_pushAll cis fe).ovl = [] /\
    (CL_FEnv_pushAll cis fe).env =
      (<| consts := REVERSE cis ++ fe.env.consts ; tables := fe.env.tables |> : CL_Env) /\
    (!(n:CL_Name).
       CL_FEnv_findQ (CL_FEnv_pushAll cis fe) n =
         (case FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) (REVERSE cis) of
            SOME (ci:CL_ConstantInfo) => SOME ci
          | NONE => CL_Cached_bnd fe.idx fe.base n))
Proof
  Induct_on `cis`
  >- (rpt strip_tac >> Cases_on `fe.idx = FEMPTY` >>
      simp [CL_FEnv_pushAll_def, CL_Env_component_equality, FIND_thm,
            CL_FEnv_findQ_def, CL_findIn_def, CL_lookupIn_def,
            CL_Cached_bnd_def, FLOOKUP_EMPTY]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `CL_FEnv_ok (CL_FEnv_push fe h)` by metis_tac [CL_FEnv_ok_push] >>
  `(CL_FEnv_push fe h).ovl = []` by simp [CL_FEnv_push_def] >>
  first_x_assum (qspec_then `CL_FEnv_push fe h` mp_tac) >>
  simp [CL_FEnv_pushAll_def] >> strip_tac >>
  simp [CL_FEnv_push_def, REVERSE_DEF, SNOC_APPEND, APPEND_ASSOC,
        find_append_option, FIND_thm] >>
  gen_tac >> Cases_on `FIND (\x. CL_ConstantInfo_name x = n) (REVERSE cis)` >>
  rw [CL_Cached_bnd_def, FLOOKUP_UPDATE]
QED
