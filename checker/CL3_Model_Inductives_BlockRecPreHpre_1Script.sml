Theory CL3_Model_Inductives_BlockRecPreHpre_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.flatMap_congr_mem  Model_Inductives_BlockRecPreHpre.lean:63 *)
Theorem CL_Model_flatMap_congr_mem:
  !(l:'alpha list) (f:'alpha -> 'beta list) (g:'alpha -> 'beta list).
    (!(a:'alpha). MEM a l ==> f a = g a) ==> FLAT (MAP f l) = FLAT (MAP g l)
Proof
  rpt strip_tac >> AP_TERM_TAC >> irule MAP_CONG >> simp []
QED

(* Lean: ConLeche.Model.iotaEqsAV_congr  Model_Inductives_BlockRecPreHpre.lean:73 *)
Theorem CL_Model_iotaEqsAV_congr:
  !(KK:num) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (pdoms':num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (ihs:num -> num -> CL_Term_Term list) (Rb:num -> num -> CL_Term_Term) (Rb':num -> num -> CL_Term_Term).
    (!(c:num). c < KK ==> pdoms c = pdoms' c) ==>
    (!(c:num). c < KK ==> (!(j:num). j < nCt c ==> Rb c j = Rb' c j)) ==>
    CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb =
      CL_Semantics_iotaEqsAV KK nCt pdoms' fdoms es mk ihs Rb'
Proof
  rpt strip_tac >> simp [CL_Semantics_iotaEqsAV_def] >>
  irule CL_Model_flatMap_congr_mem >> simp [MEM_COUNT_LIST] >>
  rpt strip_tac >> irule MAP_CONG >> simp [MEM_COUNT_LIST] >>
  rw [] >> simp []
QED

(* Lean: ConLeche.Model.numCtorsOf_ge_of_mem  Model_Inductives_BlockRecPreHpre.lean:117 *)
Theorem CL_Model_numCtorsOf_ge_of_mem:
  !(ms:CL_MemberShape) (l:CL_MemberShape list). MEM ms l ==> LENGTH ms.ctors <= CL_numCtorsOf l
Proof
  gen_tac >> Induct_on `l` >> simp [CL_numCtorsOf_def] >>
  rw [] >> res_tac >> decide_tac
QED
