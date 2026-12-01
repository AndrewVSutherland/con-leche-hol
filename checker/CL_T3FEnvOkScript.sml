(* UNTRUSTED shared theory: `CL_FEnv_ok` is preserved by `FEnv.push` (Lean: the proof fields natLit_eq, strLit_eq of the
   structure literal in ConLeche.FEnv.push, Kernel/FEnv.lean:352-371, by push_flags_of_strLit / push_flags_of_name). *)
Theory CL_T3FEnvOk
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_FEnv CL_T3Lemmas CL_T3Instances
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_findIn_eq:
  CL_findIn idx base ovl n =
    case FIND (\x. CL_ConstantInfo_name x = n) ovl of SOME ci => SOME ci | NONE => CL_lookupIn idx base n
Proof
  Cases_on ‘ovl’ >> simp [CL_findIn_def, FIND_thm]
QED

Theorem CL_findIn_insert_other:
  k <> n ==> CL_findIn (idx |+ (k, v)) base ovl n = CL_findIn idx base ovl n
Proof
  strip_tac >> simp [CL_findIn_eq, CL_lookupIn_def, FLOOKUP_UPDATE] >>
  Cases_on ‘idx = FEMPTY’ >> gvs []
QED

Theorem CL_findIn_insert_mono:
  IS_SOME (CL_findIn idx base ovl n) ==> IS_SOME (CL_findIn (idx |+ (k, v)) base ovl n)
Proof
  Cases_on ‘k = n’ >- (rw [CL_findIn_eq, CL_lookupIn_def, FLOOKUP_UPDATE] >> BasicProvers.every_case_tac >> gvs []) >>
  simp [CL_findIn_insert_other]
QED

Theorem CL_FEnv_ok_push:
  CL_FEnv_ok fe ==> CL_FEnv_ok (CL_FEnv_push fe ci)
Proof
  simp [CL_FEnv_ok_def, CL_FEnv_push_def] >> strip_tac >>
  Cases_on ‘~fe.strLit /\ CL_litName (CL_ConstantInfo_name ci)’ >- (pop_assum mp_tac >> simp []) >>
  Cases_on ‘fe.strLit’
  >- (gvs [CL_strLitStoredBy_def, CL_natLitStoredBy_def] >> metis_tac [CL_findIn_insert_mono]) >>
  gvs [CL_litName_def, CL_strLitStoredBy_def, CL_natLitStoredBy_def, CL_findIn_insert_other]
QED

Theorem CL_FEnv_ok_pushAll:
  !rest fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_FEnv_pushAll rest fe)
Proof
  Induct >> simp [CL_FEnv_pushAll_def, CL_FEnv_ok_push]
QED

Theorem CL_FEnv_ok_pushTables:
  !ts fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_FEnv_pushTables ts fe)
Proof
  Induct >> simp [CL_FEnv_pushTables_def, CL_FEnv_ok_pushTable]
QED

Theorem CL_FEnv_ok_pushDelta:
  CL_FEnv_ok fe ==> CL_FEnv_ok (CL_FEnv_pushDelta LL QQ fe)
Proof
  simp [CL_FEnv_pushDelta_def, CL_FEnv_ok_pushTables, CL_FEnv_ok_pushAll]
QED

Theorem CL_FEnv_ok_overlay:
  CL_FEnv_ok (CL_FEnv_overlay fe new)
Proof
  simp [CL_FEnv_overlay_def, CL_FEnv_ok_ofParts]
QED

Theorem CL_FEnv_ok_mkFEnv:
  CL_FEnv_ok (CL_mkFEnv env)
Proof
  simp [CL_mkFEnv_def, CL_FEnv_ok_ofParts]
QED
