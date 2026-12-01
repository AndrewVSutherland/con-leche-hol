Theory CL3_Verify_Inductives_BlockShapeInv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Error CLT_Kernel_Level CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT3_Kernel_Name
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Kernel_Name_1 CL3_Verify_Inductives_BlockShapeInv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem block_find_none:
  !xs (P:'a -> bool). FIND P xs = NONE <=> !x. MEM x xs ==> ~P x
Proof
  Induct >> simp [FIND_thm] >> rw [] >> metis_tac []
QED

(* Lean: ConLeche.readBlock_inv  Verify_Inductives_BlockShapeInv.lean:229 *)
Theorem CL_readBlock_inv:
  !(nPd:num) (block:CL_ConstantInfo list) (p:CL_BlockShape).
    CL_readBlock nPd block = CL_Except_ok p ==> CL_BlockShapeOk nPd block p
Proof
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `CL_readBlock _ _ = _` mp_tac >>
  simp [Once CL_readBlock_def, LET_THM] >>
  Cases_on `CL_blockSplit block` >> simp [] >>
  PairCases_on `x` >> simp [] >>
  Cases_on `x0` >> simp [] >>
  Cases_on `x2` >> simp [] >>
  PairCases_on `h'` >> simp [FIND_thm] >>
  Cases_on `CL_blockMemberCounts nPd (SUC (LENGTH t)) (LENGTH x1)
      (h.name :: MAP (\(x:CL_ConstantVal). x.name) t)
      ((h'0,h'1,h'2,h'3,h'4)::t') 0 (h::t)` >> simp [] >>
  Cases_on `FIND (\(c:CL_ConstantVal). c.levelParams <> h.levelParams) t` >> simp [FIND_thm] >>
  Cases_on `FIND (\c:CL_ConstantVal # (num # num). FST (SND c) <> nPd) x1` >> simp [] >>
  Cases_on `FIND (\c:CL_ConstantVal # (num # num). (FST c).levelParams <> h.levelParams) x1` >> simp [] >>
  Cases_on `h'0.levelParams` >> simp [] >>
  TRY (IF_CASES_TAC >> simp []) >>
  disch_tac >> gvs [] >>
  irule (MP_CANON CL_readBlock_inv_aux) >> simp [] >>
  fs [block_find_none] >> metis_tac []
QED
