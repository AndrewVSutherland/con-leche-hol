Theory CL3_Model_Inductives_BlockHoleGrade_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetTheory_Derive_TypeU CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Hoist_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fieldsOkB_of_prefix  Model_Inductives_BlockHoleGrade.lean:56 *)
Theorem CL_Model_fieldsOkB_of_prefix:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (sigma:num -> 'V).
       (!(i:num).
          i < LENGTH Fs ==>
          (!(ass:'V list).
             CL_Semantics_SpineFit L sigma (TAKE i Fs) ass ==>
             CL_Semantics_WellDenoted L (CL_Semantics_consList ass sigma)
               (CL_List_getD Fs i CL_Term_instInhabitedTerm) /\
             CL_SetTheory_IsTy L
               (CL_Semantics_interp L (CL_Semantics_consList ass sigma)
                  (CL_List_getD Fs i CL_Term_instInhabitedTerm)) /\
             (w <> 0 ==>
              L.Mem
                (CL_Semantics_interp L (CL_Semantics_consList ass sigma)
                   (CL_List_getD Fs i CL_Term_instInhabitedTerm))
                (CL_SetTheory_univ L w)))) ==>
       CL_Semantics_FieldsOkB L w sigma Fs)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `Fs`
  >- simp [CL_Semantics_FieldsOkB_def]
  >> qx_genl_tac [`h`, `sigma`] >> disch_tac
  >> qpat_assum `!(i:num). i < LENGTH _ ==> _` (qspec_then `0` mp_tac)
  >> impl_tac >- simp []
  >> disch_then (qspec_then `[]` mp_tac)
  >> disch_then (fn th =>
       SIMP_TAC (srw_ss ()) [CL_Semantics_FieldsOkB_def,
         SIMP_RULE (srw_ss ())
           [TAKE_def, CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
            CL_List_getD_def, CL_Option_getD_def, oEL_def] th])
  >> qx_gen_tac `a` >> disch_tac
  >> first_x_assum (fn th => match_mp_tac (Q.SPEC `CL_Semantics_cons a sigma` th))
  >> qx_gen_tac `i` >> disch_tac >> qx_gen_tac `ass` >> disch_tac
  >> qpat_x_assum `!(j:num). j < LENGTH _ ==> _` (qspec_then `SUC i` mp_tac)
  >> impl_tac >- simp []
  >> disch_then (qspec_then `a::ass` mp_tac)
  >> simp [TAKE_def, CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
           CL_List_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.gradedV_mkPisAV_body  Model_Inductives_BlockHoleGrade.lean:72 *)
Theorem CL_Model_gradedV_mkPisAV_body:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ab:CL_Term_Term list) (Deltaa:CL_Term_Term list) (B:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV ab B)) ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE ab ++ Deltaa) rho ==> CL_Semantics_WellDenoted L rho B))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `ab`
  >- simp [CL_Semantics_mkPisAV_def]
  >> rpt gen_tac >> PURE_REWRITE_TAC [CL_Semantics_mkPisAV_def]
  >> disch_tac
  >> qspecl_then [`Deltaa`, `h`, `CL_Semantics_mkPisAV ab B`] mp_tac
       (MATCH_MP CL_Semantics_WellDenoted_hoist_pi (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))
  >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> PURE_REWRITE_TAC [REVERSE_DEF, GSYM APPEND_ASSOC, APPEND]
  >> qpat_x_assum `!Da B. _`
       (qspecl_then [`h::Deltaa`, `B`] match_mp_tac)
  >> first_assum ACCEPT_TAC
QED
