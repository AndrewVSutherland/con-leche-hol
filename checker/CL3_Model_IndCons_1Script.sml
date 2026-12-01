Theory CL3_Model_IndCons_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Kernel_Basis_Names
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ne_of_notReserved  Model_IndCons.lean:55 *)
Theorem CL_Model_ne_of_notReserved:
  !(n:CL_Name) (m:CL_Name). ~MEM n CL_reservedBasisNames ==> MEM m CL_reservedBasisNames ==> n <> m
Proof
  metis_tac []
QED

(* Lean: ConLeche.Model.reserved_natName  Model_IndCons.lean:66 *)
Theorem CL_Model_reserved_natName:
  MEM CL_natName CL_reservedBasisNames
Proof
  simp [CL_reservedBasisNames_def]
QED

(* Lean: ConLeche.Model.reserved_natZeroName  Model_IndCons.lean:69 *)
Theorem CL_Model_reserved_natZeroName:
  MEM CL_natZeroName CL_reservedBasisNames
Proof
  simp [CL_reservedBasisNames_def]
QED

(* Lean: ConLeche.Model.reserved_natSuccName  Model_IndCons.lean:72 *)
Theorem CL_Model_reserved_natSuccName:
  MEM CL_natSuccName CL_reservedBasisNames
Proof
  simp [CL_reservedBasisNames_def]
QED

(* Lean: ConLeche.Model.reserved_eqName  Model_IndCons.lean:75 *)
Theorem CL_Model_reserved_eqName:
  MEM CL_eqName CL_reservedBasisNames
Proof
  simp [CL_reservedBasisNames_def]
QED
