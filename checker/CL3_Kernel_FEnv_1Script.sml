Theory CL3_Kernel_FEnv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_FEnv CLT_Kernel_Basis_Names CLT_Kernel_Env
  CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_Name_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.natLitNames  Kernel_FEnv.lean:54 *)
Definition CL_natLitNames_def:
  (CL_natLitNames : CL_Name list) = [CL_natName; CL_natZeroName; CL_natSuccName]
End
(* Lean: ConLeche.strLitNames  Kernel_FEnv.lean:57 *)
Definition CL_strLitNames_def:
  (CL_strLitNames : CL_Name list) =
    CL_natLitNames ++
      [CL_stringName;
       CL_stringOfListName;
       CL_listName;
       CL_listNilName;
       CL_listConsName;
       CL_charName;
       CL_charOfNatName]
End
(* Lean: ConLeche.strLitStoredBy_all  Kernel_FEnv.lean:140 *)
Theorem CL_strLitStoredBy_all:
  !(f:CL_Name -> CL_ConstantInfo option).
    CL_strLitStoredBy f <=> EVERY (\(n:CL_Name). IS_SOME (f n)) CL_strLitNames
Proof
  simp [CL_strLitStoredBy_def, CL_natLitStoredBy_def, CL_strLitNames_def,
        CL_natLitNames_def, CONJ_ASSOC]
QED
(* Lean: ConLeche.natLitStoredBy_congr  Kernel_FEnv.lean:150 *)
Theorem CL_natLitStoredBy_congr:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name). CL_litName n ==> f n = g n) ==> (CL_natLitStoredBy f <=> CL_natLitStoredBy g)
Proof
  rpt strip_tac >> simp [CL_natLitStoredBy_def] >>
  `f CL_natName = g CL_natName /\ f CL_natZeroName = g CL_natZeroName /\
   f CL_natSuccName = g CL_natSuccName` by (rpt conj_tac >> first_x_assum irule >> simp [CL_litName_def]) >> simp []
QED
(* Lean: ConLeche.strLitStoredBy_congr  Kernel_FEnv.lean:157 *)
Theorem CL_strLitStoredBy_congr:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name). CL_litName n ==> f n = g n) ==> (CL_strLitStoredBy f <=> CL_strLitStoredBy g)
Proof
  rpt strip_tac >>
  `!n. MEM n CL_strLitNames ==> CL_litName n` by
    simp [CL_strLitNames_def, CL_natLitNames_def, CL_litName_def, DISJ_ASSOC] >>
  simp [CL_strLitStoredBy_all, EVERY_MEM] >> metis_tac []
QED
(* Lean: ConLeche.lookupIn_eq  Kernel_FEnv.lean:165 *)
Theorem CL_lookupIn_eq:
  !(idx:(CL_Name |-> CL_ConstantInfo)) (base:CL_FBase) (n:CL_Name).
    CL_lookupIn idx base n =
      (case FLOOKUP idx n of SOME (ci:CL_ConstantInfo) => SOME ci | NONE => CL_FBase_findQ base n)
Proof
  rw [CL_lookupIn_def, FLOOKUP_EMPTY]
QED
(* Lean: ConLeche.findIn_insert_ne  Kernel_FEnv.lean:176 *)
Theorem CL_findIn_insert_ne:
  !(idx:(CL_Name |-> CL_ConstantInfo)) (base:CL_FBase) (ovl:CL_ConstantInfo list) (ci:CL_ConstantInfo) (n:CL_Name).
    CL_ConstantInfo_name ci <> n ==>
    CL_findIn (idx |+ (CL_ConstantInfo_name ci, ci)) base ovl n = CL_findIn idx base ovl n
Proof
  rpt strip_tac >>
  `CL_lookupIn (idx |+ (CL_ConstantInfo_name ci,ci)) base n = CL_lookupIn idx base n` by
    simp [CL_lookupIn_eq, FLOOKUP_UPDATE] >>
  Cases_on `ovl` >> simp [CL_findIn_def]
QED
(* Lean: ConLeche.FEnv.ext_parts  Kernel_FEnv.lean:257 *)
Theorem CL_FEnv_ext_parts:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       fe1.env = fe2.env ==>
       fe1.idx = fe2.idx ==>
       fe1.base = fe2.base ==>
       fe1.ovl = fe2.ovl ==>
       fe1.tbls = fe2.tbls ==>
       fe1 = fe2)
Proof
  rw [CL_FEnv_component_equality] >> fs [CL_FEnv_ok_def]
QED
(* Lean: ConLeche.FEnv.lookup  Kernel_FEnv.lean:267 *)
Definition CL_FEnv_lookup_def:
  (CL_FEnv_lookup : CL_FEnv -> CL_Name -> CL_ConstantInfo option) (fe:CL_FEnv) (n:CL_Name) =
    CL_lookupIn fe.idx fe.base n
End
(* Lean: ConLeche.FEnv.lookup_eq  Kernel_FEnv.lean:271 *)
Theorem CL_FEnv_lookup_eq:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(n:CL_Name).
       CL_FEnv_lookup fe n =
         (case FLOOKUP fe.idx n of SOME (ci:CL_ConstantInfo) => SOME ci | NONE => CL_FBase_findQ fe.base n))
Proof
  simp [CL_FEnv_lookup_def, CL_lookupIn_eq]
QED

Theorem CL_FEnv_findQ_parts[local]:
  CL_FEnv_findQ fe = CL_findIn fe.idx fe.base fe.ovl
Proof
  simp [FUN_EQ_THM, CL_FEnv_findQ_def]
QED
(* Lean: ConLeche.FEnv.natLit_congr  Kernel_FEnv.lean:285 *)
Theorem CL_FEnv_natLit_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==> CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==> (fe1.natLit <=> fe2.natLit))
Proof
  simp [CL_FEnv_ok_def, CL_FEnv_findQ_parts] >> metis_tac []
QED
(* Lean: ConLeche.FEnv.strLit_congr  Kernel_FEnv.lean:290 *)
Theorem CL_FEnv_strLit_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==> CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==> (fe1.strLit <=> fe2.strLit))
Proof
  simp [CL_FEnv_ok_def, CL_FEnv_findQ_parts] >> metis_tac []
QED
(* Lean: ConLeche.FEnv.findIn_insert_isSome  Kernel_FEnv.lean:295 *)
Theorem CL_FEnv_findIn_insert_isSome:
  !(idx:(CL_Name |-> CL_ConstantInfo)) (base:CL_FBase) (ovl:CL_ConstantInfo list) (ci:CL_ConstantInfo) (n:CL_Name).
    IS_SOME (CL_findIn idx base ovl n) ==>
    IS_SOME (CL_findIn (idx |+ (CL_ConstantInfo_name ci, ci)) base ovl n)
Proof
  rpt strip_tac >> Cases_on `CL_ConstantInfo_name ci = n` >|
  [ `CL_lookupIn (idx |+ (CL_ConstantInfo_name ci,ci)) base n = SOME ci` by
      simp [CL_lookupIn_eq, FLOOKUP_UPDATE] >>
    Cases_on `ovl` >> simp [CL_findIn_def] >> TRY CASE_TAC >> simp [],
    metis_tac [CL_findIn_insert_ne] ]
QED
(* Lean: ConLeche.FEnv.push_flags_of_strLit  Kernel_FEnv.lean:315 *)
Theorem CL_FEnv_push_flags_of_strLit:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ci:CL_ConstantInfo).
       fe.strLit ==>
       (fe.natLit <=>
          CL_natLitStoredBy (CL_findIn (fe.idx |+ (CL_ConstantInfo_name ci, ci)) fe.base fe.ovl)) /\
       (fe.strLit <=>
          CL_strLitStoredBy (CL_findIn (fe.idx |+ (CL_ConstantInfo_name ci, ci)) fe.base fe.ovl)))
Proof
  rpt strip_tac >>
  `CL_strLitStoredBy (CL_findIn fe.idx fe.base fe.ovl)` by fs [CL_FEnv_ok_def] >>
  `CL_strLitStoredBy (CL_findIn (fe.idx |+ (CL_ConstantInfo_name ci,ci)) fe.base fe.ovl)` by
    (fs [CL_strLitStoredBy_all, EVERY_MEM] >> metis_tac [CL_FEnv_findIn_insert_isSome]) >>
  fs [CL_FEnv_ok_def, CL_strLitStoredBy_def]
QED
(* Lean: ConLeche.FEnv.push_flags_of_name  Kernel_FEnv.lean:333 *)
Theorem CL_FEnv_push_flags_of_name:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ci:CL_ConstantInfo).
       ~CL_litName (CL_ConstantInfo_name ci) ==>
       (fe.natLit <=>
          CL_natLitStoredBy (CL_findIn (fe.idx |+ (CL_ConstantInfo_name ci, ci)) fe.base fe.ovl)) /\
       (fe.strLit <=>
          CL_strLitStoredBy (CL_findIn (fe.idx |+ (CL_ConstantInfo_name ci, ci)) fe.base fe.ovl)))
Proof
  rpt strip_tac >>
  `!n. CL_litName n ==> CL_findIn fe.idx fe.base fe.ovl n =
       CL_findIn (fe.idx |+ (CL_ConstantInfo_name ci,ci)) fe.base fe.ovl n` by
    (rpt strip_tac >> sym_tac >> irule CL_findIn_insert_ne >> metis_tac []) >>
  fs [CL_FEnv_ok_def] >> metis_tac [CL_natLitStoredBy_congr, CL_strLitStoredBy_congr]
QED
(* Lean: ConLeche.FEnv.push_flags  Kernel_FEnv.lean:342 *)
Theorem CL_FEnv_push_flags:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ci:CL_ConstantInfo).
       ~(~fe.strLit /\ CL_litName (CL_ConstantInfo_name ci)) ==>
       (fe.natLit <=>
          CL_natLitStoredBy (CL_findIn (fe.idx |+ (CL_ConstantInfo_name ci, ci)) fe.base fe.ovl)) /\
       (fe.strLit <=>
          CL_strLitStoredBy (CL_findIn (fe.idx |+ (CL_ConstantInfo_name ci, ci)) fe.base fe.ovl)))
Proof
  rpt strip_tac >> metis_tac [CL_FEnv_push_flags_of_strLit, CL_FEnv_push_flags_of_name]
QED
