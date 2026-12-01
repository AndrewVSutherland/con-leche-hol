Theory CL3_Model_Inductives_StructEntryKit_3
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Core CL_Semantics_Kit_1
  CLT_SetTheory_Derive_Graphs CLT_SetModel_Ops CL_Semantics_WellDenoted_1 CLT_Verify_Denote_VClosed
  CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_TypeU
  CLT_Verify_Denote CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_Verify_Denote_Lemmas
  CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_1 CLT_SetModel_TupleTower CL_Semantics_BasisOk_1
  CL_Kernel_CoreDefs_1 CLT_Kernel_ExprOps CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_prefix_next  Model_Inductives_StructEntryKit.lean:211 *)
Theorem CL_Model_spineFit_prefix_next:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho Fs ass ==>
       (!(i:num).
          i < LENGTH Fs ==>
          CL_Semantics_SpineFit L rho (TAKE i Fs) (TAKE i ass) /\
          L.Mem (CL_List_getD ass i (CL_SetTheory_pt L))
            (CL_Semantics_interp L (CL_Semantics_consList (TAKE i ass) rho)
               (CL_List_getD Fs i CL_Term_instInhabitedTerm))))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `Fs` >- simp [] >>
  rpt gen_tac >> Cases_on `ass` >> simp [CL_Semantics_SpineFit_def] >>
  strip_tac >> Cases_on `i` >>
  fs [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
      CL_List_getD_def, CL_Option_getD_def, TAKE_def, oEL_def]
QED

(* Lean: ConLeche.Model.interp_mkAppN_foldl  Model_Inductives_StructEntryKit.lean:235 *)
Theorem CL_Model_interp_mkAppN_foldl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ass:CL_Term_Term list) (f:CL_Term_Term).
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ass) =
         FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho f) (MAP (CL_Semantics_interp L rho) ass))
Proof
  rpt strip_tac >> simp [CL_Semantics_interp_mkAppN, FOLDL_MAP]
QED

(* Lean: ConLeche.Model.cons_agree_below  Model_Inductives_StructEntryKit.lean:258 *)
Theorem CL_Model_cons_agree_below:
  !(k:num) (rho:num -> 'V) (rho':num -> 'V).
    (!(i:num). i < k ==> rho i = rho' i) ==>
    (!(x:'V) (i:num). i < k + 1 ==> CL_Semantics_cons x rho i = CL_Semantics_cons x rho' i)
Proof
  rpt strip_tac >> Cases_on `i` >> fs [CL_Semantics_cons_def, GSYM ADD1]
QED

(* Lean: ConLeche.Model.WellDenoted_congr_below  Model_Inductives_StructEntryKit.lean:265 *)
Theorem CL_Model_WellDenoted_congr_below:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (k:num) (rho:num -> 'V) (rho':num -> 'V).
       CL_Term_Term_bvarsBelow k e ==>
       (!(i:num). i < k ==> rho i = rho' i) ==>
       (CL_Semantics_WellDenoted L rho e <=> CL_Semantics_WellDenoted L rho' e))
Proof
  gen_tac >> disch_tac >> Induct_on `e` >>
  simp [CL_Term_Term_bvarsBelow_def, CL_Semantics_WellDenoted_def] >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  `!x. !i. i < k + 1 ==> CL_Semantics_cons x rho i = CL_Semantics_cons x rho' i`
    by metis_tac [CL_Model_cons_agree_below] >>
  (let
     fun wd_interp (asl,w) =
       let
         val bvs = List.mapPartial
           (fn a => case strip_comb a of (f,[n,t]) =>
                if same_const f ``CL_Term_Term_bvarsBelow`` then SOME (n,t) else NONE
                | _ => NONE) asl
         fun add (n,t) =
           if aconv n ``k:num`` then
             sg `CL_Semantics_interp L rho ^t = CL_Semantics_interp L rho' ^t`
             >- metis_tac [CL_Semantics_interp_congr_below]
           else
             sg `!x. CL_Semantics_interp L (CL_Semantics_cons x rho) ^t =
                      CL_Semantics_interp L (CL_Semantics_cons x rho') ^t`
             >- (gen_tac >> metis_tac [CL_Semantics_interp_congr_below])
       in (EVERY (map add bvs)) (asl,w) end
   in wd_interp end) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.fieldsOkB_getD  Model_Inductives_StructEntryKit.lean:319 *)
Theorem CL_Model_fieldsOkB_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsOkB L w rho Fs ==>
       (!(j:num).
          j < LENGTH Fs ==>
          (!(bs:'V list).
             CL_Semantics_SpineFit L rho (TAKE j Fs) bs ==>
             CL_Semantics_WellDenoted L (CL_Semantics_consList bs rho)
               (CL_List_getD Fs j CL_Term_instInhabitedTerm))))
Proof
  rpt strip_tac >>
  `CL_Semantics_FieldsOkB L w rho (TAKE j Fs ++ DROP j Fs)` by simp [TAKE_DROP] >>
  `CL_Semantics_FieldsOkB L w (CL_Semantics_consList bs rho) (DROP j Fs)` by
    metis_tac [CL_Semantics_FieldsOkB_drop] >>
  qpat_x_assum `CL_Semantics_FieldsOkB L w _ (DROP j Fs)` mp_tac >>
  simp [DROP_EL_CONS, CL_List_getD_def, oEL_THM, CL_Option_getD_def,
      CL_Semantics_FieldsOkB_def]
QED

(* Lean: ConLeche.Model.entryParamBvars  Model_Inductives_StructEntryKit.lean:333 *)
Definition CL_Model_entryParamBvars_def:
  (CL_Model_entryParamBvars : num -> CL_Term_Term list) (nP:num) =
    MAP (\(k:num). CL_Term_Term_bvar (nP - k)) (COUNT_LIST nP)
End

(* Lean: ConLeche.Model.entryProjAVs  Model_Inductives_StructEntryKit.lean:337 *)
Definition CL_Model_entryProjAVs_def:
  (CL_Model_entryProjAVs : num -> CL_Term_Term list) (i:num) =
    MAP (\(j:num). CL_Verify_projNV (j + 1) (CL_Term_Term_bvar 0)) (COUNT_LIST i)
End

(* Lean: ConLeche.Model.entryParamBvars_length  Model_Inductives_StructEntryKit.lean:344 *)
Theorem CL_Model_entryParamBvars_length:
  !(nP:num). LENGTH (CL_Model_entryParamBvars nP) = nP
Proof
  simp [CL_Model_entryParamBvars_def, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.Model.entryProjAVs_length  Model_Inductives_StructEntryKit.lean:348 *)
Theorem CL_Model_entryProjAVs_length:
  !(i:num). LENGTH (CL_Model_entryProjAVs i) = i
Proof
  simp [CL_Model_entryProjAVs_def, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.Model.denoteSpine_entryParams  Model_Inductives_StructEntryKit.lean:351 *)
Theorem CL_Model_denoteSpine_entryParams:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (nP:num) (fvsP:CL_Expr list).
    (!(k:num) (x:CL_Expr). oEL k fvsP = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar k ty)) ==>
    LENGTH fvsP = nP ==>
    CL_Verify_DenoteSpine acval env phi (nP + 1) fvsP (CL_Model_entryParamBvars nP)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  mp_tac (Q.SPECL [`env`,`phi`,`acval`,`nP+1`,`fvsP`,`0`] CL_Model_denoteSpine_fvars) >>
  asm_simp_tac bool_ss [CL_Model_entryParamBvars_def, ADD_CLAUSES, ADD_SUB]
QED

(* Lean: ConLeche.Model.denoteSpine_entryProjs  Model_Inductives_StructEntryKit.lean:370 *)
Theorem CL_Model_denoteSpine_entryProjs:
  !(i:num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (nP:num) (TT:CL_Name) (sdom:CL_Expr).
    (!(j:num). j < i ==> (?(entry:CL_ProjEntry). CL_Env_findProjQ env TT j = SOME entry)) ==>
    CL_Verify_DenoteSpine acval env phi (nP + 1)
      (MAP (\(j:num). CL_Expr_proj TT j (CL_Expr_fvar nP sdom)) (COUNT_LIST i))
      (CL_Model_entryProjAVs i)
Proof
  rpt gen_tac >> disch_tac >> simp [CL_Model_entryProjAVs_def] >>
  `!js. EVERY (\j. j < i) js ==>
     CL_Verify_DenoteSpine acval env phi (nP + 1)
       (MAP (\j. CL_Expr_proj TT j (CL_Expr_fvar nP sdom)) js)
       (MAP (\j. CL_Verify_projNV (j + 1) (CL_Term_Term_bvar 0)) js)` by
   (Induct >> simp [CL_Verify_DenoteSpine_nil] >> rpt strip_tac >>
    irule CL_Verify_DenoteSpine_cons >> simp [] >>
    `?entry. CL_Env_findProjQ env TT h = SOME entry` by metis_tac [] >>
    pop_assum strip_assume_tac >>
    drule CL_Verify_denote_proj_tower >> disch_then irule >>
    simp [CL_Verify_denote_fvar]) >>
  first_x_assum irule >> simp [EVERY_MEM, MEM_COUNT_LIST]
QED

(* Lean: ConLeche.Model.chain_entry_agree  Model_Inductives_StructEntryKit.lean:394 *)
Theorem CL_Model_chain_entry_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (i:num) (rho:num -> 'V) (n:num).
       n < nP + i ==>
       CL_Model_chain L rho (CL_Model_entryParamBvars nP ++ CL_Model_entryProjAVs i) n =
         CL_Semantics_consList (CL_SetTheory_Tower_projList L i (CL_SetTheory_Tower_dropS L 1 (rho 0)))
           (\(j:num). rho (j + 1))
           n)
Proof
  rpt strip_tac >>
  `n < LENGTH (CL_Model_entryParamBvars nP ++ CL_Model_entryProjAVs i)` by
    simp [CL_Model_entryParamBvars_length, CL_Model_entryProjAVs_length] >>
  simp [CL_Model_chain_lt, CL_Model_entryParamBvars_length, CL_Model_entryProjAVs_length] >>
  Cases_on `n < i` >-
   (`nP + i - 1 - n >= nP /\ nP + i - 1 - n - nP = i - 1 - n /\ i - 1 - n < i`
       by decide_tac >>
    `n < LENGTH (CL_SetTheory_Tower_projList L i (CL_SetTheory_Tower_dropS L 1 (rho 0)))` by
       simp [CL_SetTheory_Tower_projList_length] >>
    simp [CL_Model_consList_apply_lt, CL_Semantics_projList_eq_map_range,
          CL_Model_entryProjAVs_def, CL_Model_entryParamBvars_def,
          CL_List_getD_def, oEL_THM, CL_Option_getD_def, LENGTH_COUNT_LIST,
          EL_APPEND2, EL_MAP, EL_COUNT_LIST, CL_Semantics_projNV_interp,
          CL_Semantics_interp_def] >>
    `(i - (n + 1)) + 1 = i - n` by decide_tac >>
    metis_tac [CL_SetTheory_Tower_projS_add_dropS]) >>
  `nP + i - 1 - n < nP /\ nP - (nP + i - 1 - n) = n - i + 1 /\ n - i + i = n`
    by decide_tac >>
  qspecl_then [`CL_SetTheory_Tower_projList L i (CL_SetTheory_Tower_dropS L 1 (rho 0))`,
    `\j. rho (j + 1)`, `n - i`] mp_tac CL_Semantics_consList_apply_add >>
  simp [CL_SetTheory_Tower_projList_length, CL_Model_entryParamBvars_def,
        CL_Model_entryProjAVs_def, CL_List_getD_def, oEL_THM, CL_Option_getD_def,
        LENGTH_COUNT_LIST, EL_APPEND1, EL_MAP, EL_COUNT_LIST, CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Model.hasLooseBVar_instantiate1_lt  Model_Inductives_StructEntryKit.lean:454 *)
Theorem CL_Model_hasLooseBVar_instantiate1_lt:
  !(v:CL_Expr).
    (!(i:num). ~CL_Expr_hasLooseBVar i v) ==>
    (!(e:CL_Expr) (i:num) (k:num).
       i < k ==> (CL_Expr_hasLooseBVar i (CL_Expr_instantiate1 e v k) <=> CL_Expr_hasLooseBVar i e))
Proof
  gen_tac >> disch_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiate1_def, CL_Expr_hasLooseBVar_def] >>
  rpt strip_tac >> rw [CL_Expr_hasLooseBVar_def] >>
  fs [] >> decide_tac
QED
