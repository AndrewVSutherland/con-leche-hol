Theory CL3_Model_Inductives_BlockRecTyping_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Semantics_Sat_1 CLT_Semantics_Sat CLT_SetTheory_Core CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Kernel_ExprOps_1 CLT_Verify_InferLeaves CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockFrame_spineFit_sat[local]:
  !L. CL_SetTheory L ==>
    !Ds ass Delta0 rho.
      CL_Semantics_Sat L Delta0 rho ==>
      CL_Semantics_SpineFit L rho Ds ass ==>
      CL_Semantics_Sat L (REVERSE Ds ++ Delta0) (CL_Semantics_consList ass rho)
Proof
  rpt gen_tac >> disch_tac >> Induct_on `Ds` >>
  Cases_on `ass` >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
  rpt strip_tac >> ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  first_x_assum irule >>
  simp [CL_Semantics_Sat_cons]
QED

(* Lean: ConLeche.Model.sat_blockFrame  Model_Inductives_BlockRecTyping.lean:51 *)
Theorem CL_Model_sat_blockFrame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho0:num -> 'V) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list) (xs:'V list) (fs:'V list) (ihvals:'V list).
       CL_Semantics_SpineFit L rho0 (pdoms ++ fdoms) (xs ++ fs) ==>
       CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho0) ihdoms ihvals ==>
       CL_Semantics_Sat L (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms))
         (CL_Semantics_consList ihvals (CL_Semantics_consList (xs ++ fs) rho0)))
Proof
  rpt strip_tac >>
  irule blockFrame_spineFit_sat >> simp [] >>
  mp_tac (Q.SPECL [`pdoms ++ fdoms`, `xs ++ fs`, `[]`, `rho0`]
    (MATCH_MP (Q.SPEC `L` blockFrame_spineFit_sat)
      (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  simp [CL_Semantics_Sat_nil]
QED

(* Lean: ConLeche.Model.sat_blockFrame_length  Model_Inductives_BlockRecTyping.lean:69 *)
Theorem CL_Model_sat_blockFrame_length:
  !(pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list) (rP:num) (nF:num) (nR:num).
    LENGTH pdoms = rP ==>
    LENGTH fdoms = nF ==>
    LENGTH ihdoms = nR ==>
    LENGTH (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) = rP + nF + nR
Proof
  simp [] >> decide_tac
QED

(* Lean: ConLeche.Model.leavesBounded_of_openers  Model_Inductives_BlockRecTyping.lean:80 *)
Theorem CL_Model_leavesBounded_of_openers:
  !(fvs:CL_Expr list) (e:CL_Expr).
    (!(x:CL_Expr). MEM x fvs ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)) ==>
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs) ==>
    CL_Expr_LeavesBounded e
Proof
  rw [CL_Expr_LeavesBounded_def] >>
  first_x_assum (drule_then assume_tac) >>
  qpat_x_assum `!x. MEM x fvs ==> _` (drule_then mp_tac) >>
  simp [CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.list_eq_singleton  Model_Inductives_BlockRecTyping.lean:150 *)
Theorem CL_Model_list_eq_singleton:
  !(l:'alpha list). LENGTH l = 1 ==> (?(z:'alpha). l = [z])
Proof
  Cases_on `l` >> simp [] >> Cases_on `t` >> simp []
QED
