Theory CL3_Model_Inductives_RunEnv_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT_Kernel_Name CLT_Kernel_Env CL_Kernel_Name_1 CL3_Model_Inductives_RunEnv_1
  CL3_Model_Inductives_RunEnv_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nat_names_of_unreserved  Model_Inductives_RunEnv.lean:120 *)
Theorem CL_Model_nat_names_of_unreserved:
  !(n:CL_Name).
    ~MEM n CL_reservedBasisNames ==> n <> CL_natName /\ n <> CL_natZeroName /\ n <> CL_natSuccName
Proof
  simp [CL_reservedBasisNames_def]
QED

Theorem find_append_no_match[local]:
  !xs ys (P:'a -> bool).
    (!x. MEM x xs ==> ~P x) ==> FIND P (xs ++ ys) = FIND P ys
Proof
  Induct >> simp [FIND_thm] >> metis_tac []
QED

(* Lean: ConLeche.Model.NatFacts.append  Model_Inductives_RunEnv.lean:126 *)
Theorem CL_Model_NatFacts_append:
  !(env:CL_Env) (env2:CL_Env) (new:CL_ConstantInfo list).
    CL_Model_NatFacts env ==>
    env2.consts = new ++ env.consts ==>
    (!(c:CL_ConstantInfo).
       MEM c new ==>
       CL_ConstantInfo_name c <> CL_natName /\
       CL_ConstantInfo_name c <> CL_natZeroName /\
       CL_ConstantInfo_name c <> CL_natSuccName) ==>
    CL_Model_NatFacts env2
Proof
  rpt strip_tac >>
  `!n. (!c. MEM c new ==> CL_ConstantInfo_name c <> n) ==>
       CL_Env_findQ env2 n = CL_Env_findQ env n` by
    (rpt strip_tac >> asm_simp_tac (srw_ss()) [CL_Env_findQ_def] >>
     irule find_append_no_match >> simp []) >>
  `CL_Env_findQ env2 CL_natName = CL_Env_findQ env CL_natName` by metis_tac [] >>
  `CL_Env_findQ env2 CL_natZeroName = CL_Env_findQ env CL_natZeroName` by metis_tac [] >>
  `CL_Env_findQ env2 CL_natSuccName = CL_Env_findQ env CL_natSuccName` by metis_tac [] >>
  fs [CL_Model_NatFacts_def] >> metis_tac []
QED
