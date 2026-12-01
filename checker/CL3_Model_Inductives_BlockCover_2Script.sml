Theory CL3_Model_Inductives_BlockCover_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CL_Kernel_Name_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.find?_append_none  Model_Inductives_BlockCover.lean:43 *)
Theorem CL_Model_findQ_append_none:
  !(new:CL_ConstantInfo list) (n:CL_Name).
    (!(c:CL_ConstantInfo). MEM c new ==> CL_ConstantInfo_name c <> n) ==>
    FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) new = NONE
Proof
  Induct_on `new` >> simp [FIND_thm] >> metis_tac []
QED

Theorem find_append_left_none[local]:
  !xs ys P. FIND P xs = NONE ==> FIND P (xs ++ ys) = FIND P ys
Proof
  Induct_on `xs` >> simp [FIND_thm] >> rw [] >> gvs []
QED

(* Lean: ConLeche.Model.find?_append_of_fresh  Model_Inductives_BlockCover.lean:49 *)
Theorem CL_Model_findQ_append_of_fresh:
  !(new:CL_ConstantInfo list) (env:CL_Env).
    (!(c:CL_ConstantInfo). MEM c new ==> CL_Env_findQ env (CL_ConstantInfo_name c) = NONE) ==>
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==>
       CL_Env_findQ <| consts := (new ++ env.consts) ; tables := env.tables |> n = SOME ci)
Proof
  rpt strip_tac >>
  `FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) new = NONE` by
    (irule CL_Model_findQ_append_none >> metis_tac [optionTheory.NOT_NONE_SOME]) >>
  fs [CL_Env_findQ_def, find_append_left_none]
QED
