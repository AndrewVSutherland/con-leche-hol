Theory CL3_Model_Inductives_GenRecClasses_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_FEnv CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_GenRecClasses_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The shape of the successful output follows from the list traversal alone. *)
Theorem classRecsRulesOk_major_at[local]:
  !cvs cs out j t.
    CL_classRecsRulesOk_CheckM ops feT feR g recOf cvs cs = CL_Except_ok out /\
    oEL j out = SOME t ==>
    ?c. oEL j cs = SOME c /\
        FST (SND t) = CL_List_getD g.cls c CL_instInhabitedTargetMajor
Proof
  Induct_on `cvs` >> Cases_on `cs` >>
  simp [Once CL_classRecsRulesOk_CheckM_def] >>
  simp [CL_Except_bind_ok] >> rpt strip_tac >>
  Cases_on `j` >> gvs [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.genRecClassAt  Model_Inductives_GenRecClasses.lean:106 *)
Theorem CL_genRecClassAt:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (fe:CL_FEnv) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF fe1 env1 fe p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (!(j:num) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL j out = SOME t ==>
       (?(key:CL_ClassKey) (M0:CL_TargetMajor) (nfs:CL_NestCtorNf list).
          FST (SND t) =
            (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
          (?(x:unit). CL_ClassMajorRun mode FF fe p ((FST (SND (SND R))).params) key M0 x /\ T)))
Proof
  rpt gen_tac >> PairCases_on `R` >>
  simp [CL_GenRecRun_def] >> rpt strip_tac >>
  drule_all classRecsRulesOk_major_at >> simp [CL_genRecGen_def] >>
  strip_tac >>
  `MEM c R1.recCls` by fs [oEL_EQ_EL, EL_MEM] >>
  drule CL_classRead_recCls_lt >> disch_then drule >> strip_tac >>
  qpat_x_assum `CL_List_mapM_exc _ _ = CL_Except_ok R4`
    (assume_tac o MATCH_MP CL_mapM_ok_length) >>
  `?key. oEL c R4 = SOME key` by (simp [oEL_EQ_EL] >> fs []) >>
  qpat_x_assum `!i key. _ ==> _` (drule_then strip_assume_tac) >>
  drule CL_classesNfs_run >> strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  qexistsl_tac [`key`, `M`, `nfs`] >>
  fs [CL_List_getD_def, CL_Option_getD_def] >> metis_tac []
QED
