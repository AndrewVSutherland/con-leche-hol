Theory Frag_NestRec_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestRec_1

(* Lean: Fragment.IndSpec.RecGraphN_elim  NestRec.lean:433 *)
Theorem IndSpec_RecGraphN_elim:
  IndLib L ==>
  IndSpec_RecGraphN L SS M ls N ps ex tgt x v ==>
  IndSpec_rstepN L SS M ls N (IndSpec_RecGraphN L SS M ls N) ps ex tgt x v
Proof
  strip_tac >> disch_tac >>
  `Mono (IndSpec_rstepTN L SS M ls N)` by simp[IndSpec_rstepTN_mono] >>
  drule (SPEC_ALL Lfp_unfold) >>
  disch_then (qspec_then `(ps,ex,tgt,x,v)` mp_tac) >>
  simp[IndSpec_rstepTN_def, GSYM IndSpec_RecGraphN_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

(* Lean: Fragment.IndSpec.RecGraphN_ind  NestRec.lean:438 *)
Theorem IndSpec_RecGraphN_ind:
  IndLib L ==>
  (!ps ex tgt x v. IndSpec_rstepN L SS M ls N
    (\ps ex tgt x v. IndSpec_RecGraphN L SS M ls N ps ex tgt x v /\ P ps ex tgt x v) ps ex tgt x v ==>
    P ps ex tgt x v) ==>
  !ps ex tgt x v. IndSpec_RecGraphN L SS M ls N ps ex tgt x v ==> P ps ex tgt x v
Proof
  strip_tac >> disch_tac >>
  `Mono (IndSpec_rstepTN L SS M ls N)` by simp[IndSpec_rstepTN_mono] >>
  drule (SPEC_ALL Lfp_induction) >>
  disch_then (qspec_then `\(ps,ex,tgt,x,v). P ps ex tgt x v` mp_tac) >>
  simp[FORALL_PROD, IndSpec_rstepTN_def, GSYM IndSpec_RecGraphN_def]
QED

Theorem NestRec_setlib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Theorem NestRec_tag_eq:
  IndLib L ==>
  (L.tag j (L.tuple (REVERSE fs)) = L.tag k (L.tuple (REVERSE gs)) <=> j = k /\ fs = gs)
Proof
  rw[IndLib_def] >> eq_tac >> rw[] >> metis_tac[REVERSE_REVERSE]
QED

Theorem NestRec_IhOkN_unique:
  IndLib L ==>
  IndSpec_IhOkN L SS M ls (\ps ex tgt x v. R ps ex tgt x v /\
    !w. R ps ex tgt x w ==> v = w) ps ex fs kf a ==>
  IndSpec_IhOkN L SS M ls R ps ex fs kf b ==> a = b
Proof
  strip_tac >> Cases_on `kf` >> Cases_on `r` >>
  simp[IndSpec_IhOkN_def] >> rpt strip_tac >> gvs[] >>
  irule lamCtx_congr >> metis_tac[NestRec_setlib]
QED

Theorem NestRec_IhOkN_lists_unique:
  IndLib L ==>
  ListRel (IndSpec_IhOkN L SS M ls (\ps ex tgt x v. R ps ex tgt x v /\
    !w. R ps ex tgt x w ==> v = w) ps ex fs) ks as1 ==>
  ListRel (IndSpec_IhOkN L SS M ls R ps ex fs) ks as2 ==> as1 = as2
Proof
  rpt disch_tac >>
  `!kf a b. IndSpec_IhOkN L SS M ls (\ps ex tgt x v. R ps ex tgt x v /\
      !w. R ps ex tgt x w ==> v = w) ps ex fs kf a ==>
    IndSpec_IhOkN L SS M ls R ps ex fs kf b ==> a = b` by
      metis_tac[NestRec_IhOkN_unique] >>
  pop_assum (fn h => metis_tac[MATCH_MP ListRel_unique h])
QED

(* Lean: Fragment.IndSpec.RecGraphN_fun  NestRec.lean:447 *)
Theorem IndSpec_RecGraphN_fun:
  IndLib L ==>
  IndSpec_RecGraphN L SS M ls N ps ex tgt x v ==>
  IndSpec_RecGraphN L SS M ls N ps ex tgt x v' ==> v = v' 
Proof
  strip_tac >>
  qsuff_tac `!ps ex tgt x v. IndSpec_RecGraphN L SS M ls N ps ex tgt x v ==>
      !w. IndSpec_RecGraphN L SS M ls N ps ex tgt x w ==> v = w`
  >- metis_tac[] >>
  qpat_x_assum `IndLib L` (fn h => assume_tac h >>
    mp_tac (BETA_RULE (Q.INST [`P` |-> `\ps ex tgt x v. !w. IndSpec_RecGraphN L SS M ls N ps ex tgt x w ==> v = w`]
      (MATCH_MP IndSpec_RecGraphN_ind h)))) >>
  impl_tac >| [ALL_TAC, simp[]] >>
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  qpat_x_assum `IndSpec_RecGraphN L SS M ls N _ _ _ _ _`
    (fn th => first_assum (fn h => mp_tac (MATCH_MP (MATCH_MP IndSpec_RecGraphN_elim h) th))) >>
  qpat_x_assum `IndSpec_rstepN L SS M ls N _ _ _ _ _ _` mp_tac >>
  simp[IndSpec_rstepN_def] >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `IndLib L` (fn h => assume_tac h >> fs[MATCH_MP NestRec_tag_eq h, IndSpec_tagOf_def]) >> gvs[] >>
  AP_TERM_TAC >> simp[] >>
  metis_tac[Q.INST [`R` |-> `IndSpec_RecGraphN L SS M ls N`] NestRec_IhOkN_lists_unique]
QED

(* Lean: Fragment.IndSpec.recFnN_eq  NestRec.lean:496 *)
Theorem IndSpec_recFnN_eq:
  IndLib L ==>
  IndSpec_RecGraphN L SS M ls N ps ex tgt x v ==> IndSpec_recFnN L SS M ls N ps ex tgt x = v
Proof
  rpt strip_tac >>
  `?w. IndSpec_RecGraphN L SS M ls N ps ex tgt x w` by (qexists_tac `v` >> simp[]) >>
  simp[IndSpec_recFnN_def] >>
  irule IndSpec_RecGraphN_fun >> simp[] >> metis_tac[SELECT_AX]
QED

(* Lean: Fragment.IndSpec.RecGraphN_recFnN  NestRec.lean:502 *)
Theorem IndSpec_RecGraphN_recFnN:
  IndLib L ==>
  (?v. IndSpec_RecGraphN L SS M ls N ps ex tgt x v) ==>
  IndSpec_RecGraphN L SS M ls N ps ex tgt x (IndSpec_recFnN L SS M ls N ps ex tgt x)
Proof
  rpt strip_tac >> metis_tac[IndSpec_recFnN_eq]
QED

(* Lean: Fragment.IndSpec.fieldSet_container_Fam  NestRec.lean:510 *)
Theorem IndSpec_fieldSet_container_Fam:
  IndLib L ==>
  SS.nest = SOME N ==> !ps fs.
    IndSpec_fieldSet L SS M ls (IndSpec_Fam L SS M ls ps) ps fs Field_container =
    IndSpec_classAt L SS M ls N ps
Proof
  simp[IndSpec_classAt_def, IndSpec_fieldSet_def]
QED

Theorem NestRec_mem_sep:
  SetLib L ==> (L.Mem z (L.sep A P) <=> L.Mem z A /\ P z)
Proof
  simp[SetLib_def]
QED

Theorem NestRec_sep_mem_univ:
  SetLib L ==> L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)
Proof
  simp[SetLib_def]
QED

(* Lean: Fragment.IndSpec.IhOkN_ihSemN_class_of  NestRec.lean:516 *)
Theorem IndSpec_IhOkN_ihSemN_class_of:
  IndLib L ==>
  (!x. L.Mem x X ==> ?v. IndSpec_RecGraphN L SS M ls N ps ex (F,IndSpec_memberIdx L SS M ls N ps) x v) ==>

  (!y. L.Mem y (IndSpec_classSet L SS M ls N ps X) ==> Q y ==>
    ?v. IndSpec_RecGraphN L SS M ls N ps ex (T,[]) y v) ==>
  !c fs. IndSpec_ClassFits L SS M ls N X Q ps (IndSpec_classCtor SS N c).fields fs ==>
    ListRel (IndSpec_IhOkN L SS M ls (IndSpec_RecGraphN L SS M ls N) ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)) (MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)))
Proof
  rpt (disch_tac ORELSE gen_tac) >> irule ListRel_map >>
  Cases >> rpt gen_tac >> disch_tac >> drule mem_recFields >> PURE_REWRITE_TAC [FST,SND] >> strip_tac >>
  `SetLib L` by metis_tac[NestRec_setlib] >>
  qpat_x_assum `IndSpec_ClassFits L SS M ls N X Q ps _ fs` (fn fit => assume_tac fit >>
    first_assum (fn ind => mp_tac (Q.SPECL [`q`,`r`] (MATCH_MP (MATCH_MP IndSpec_ClassFits_get ind) fit)))) >>
  impl_tac >- simp[] >> impl_tac >- simp[] >> disch_tac >>
  drule_all IndSpec_classCtor_fields_get >> strip_tac >>
  Cases_on `r` >- fs[Field_isRec_def] >-
   (qpat_x_assum `Field_reflexive _ _ = IndSpec_classField _ _ _ _` (fn h =>
      `l = [] /\ l0 = MAP (\x. Expr_liftN q x 0) N.idx` by metis_tac[h, IndSpec_classField_reflexive]) >>
    `q <= LENGTH fs` by
     (`LENGTH fs = LENGTH (IndSpec_classCtor SS N c).fields` by metis_tac[IndSpec_ClassFits_length] >> simp[]) >>
    gvs[IndSpec_classFieldSet_def] >>
    simp[IndSpec_IhOkN_nil, IndSpec_ihSemN_def, lamCtx_nil, readEnv_def, COUNT_LIST_def, appList_nil,
         IndSpec_recSemN_def, IndSpec_memberIdx_earlier] >>
    irule IndSpec_RecGraphN_recFnN >> simp[] >>
    metis_tac[IndSpec_adm_sub, SetLib_Sub_def]) >>
  qpat_x_assum `Field_container = IndSpec_classField _ _ _ _` (K ALL_TAC) >>
  gvs[IndSpec_classFieldSet_def, IndSpec_IhOkN_def, IndSpec_ihSemN_def, IndSpec_rec1Sem_def, NestRec_mem_sep] >>
  irule IndSpec_RecGraphN_recFnN >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.class_total_of  NestRec.lean:552 *)
Theorem IndSpec_class_total_of:
  IndLib L ==>
  IndSpec_ClassLaws L SS M ls N ps ==>
  L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> SetLib_Sub L X (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) ==>
  (!x. L.Mem x X ==> ?v. IndSpec_RecGraphN L SS M ls N ps ex (F,IndSpec_memberIdx L SS M ls N ps) x v) ==>

  !x. L.Mem x (IndSpec_classSet L SS M ls N ps X) ==> ?v. IndSpec_RecGraphN L SS M ls N ps ex (T,[]) x v
Proof
  rpt disch_tac >>
  `IndSpec_ClassInd L SS M ls N ps X` by fs[IndSpec_ClassLaws_def] >>
  pop_assum (mp_tac o REWRITE_RULE [IndSpec_ClassInd_def]) >>
  disch_then (qspec_then `\y. ?v. IndSpec_RecGraphN L SS M ls N ps ex (T,[]) y v` mp_tac) >>
  simp[] >> impl_tac >| [ALL_TAC, simp[]] >> rpt gen_tac >> rpt disch_tac >>
  `IndSpec_ClassFits L SS M ls N (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
      (\y. T) ps (IndSpec_classCtor SS N c).fields fs` by
    (irule IndSpec_ClassFits_mono >> simp[IndSpec_Fam_mem_univ] >> metis_tac[]) >>
  qexists_tac `appList L (IndSpec_minorKAt L N ex.minsK j)
      (REVERSE fs ++ MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)))` >>
  irule IndSpec_RecGraphN_intro >> simp[IndSpec_rstepN_def] >>
  qexistsl_tac [`j`,`c`,`fs`,`MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c))`] >>
  simp[] >> irule IndSpec_IhOkN_ihSemN_class_of >> simp[] >>
  qexistsl_tac [`\y. L.Mem y (IndSpec_classSet L SS M ls N ps X) /\
    ?v. IndSpec_RecGraphN L SS M ls N ps ex (T,[]) y v`, `X`] >> simp[]
QED

(* Lean: Fragment.IndSpec.sep_fields  NestRec.lean:565 *)
Theorem IndSpec_sep_fields:
  IndLib L ==>
  SS.nest = SOME N ==>
  IndSpec_FitsFields L SS M ls (\iss. L.sep (IndSpec_Fam L SS M ls ps iss) (P iss)) ps c.fields fs ==>
  oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
  (case f of
     Field_reflexive tele es =>
       !ys. FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele ys ==>
         let iss = IndSpec_idxVals L SS M ls (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es in
         L.Mem (appList L (IndSpec_fieldVal L fs k) (REVERSE ys)) (IndSpec_Fam L SS M ls ps iss) /\
         P iss (appList L (IndSpec_fieldVal L fs k) (REVERSE ys))
   | Field_container => L.Mem (IndSpec_fieldVal L fs k)
       (IndSpec_classSet L SS M ls N ps (L.sep (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) (P (IndSpec_memberIdx L SS M ls N ps))))
   | Field_ordinary A => T)
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[NestRec_setlib] >>
  drule_all IndSpec_FitsFields_get >> disch_tac >>
  Cases_on `f` >- simp[] >-
   (fs[IndSpec_fieldSet_def] >> rpt gen_tac >> disch_tac >>
    drule_all appList_mem_of_piCtx >> simp[] >>
    metis_tac[IndSpec_reflBody_sub, SetLib_Sub_def, NestRec_mem_sep]) >>
  gvs[IndSpec_fieldSet_def]
QED

(* Lean: Fragment.IndSpec.RecGraphN_total  NestRec.lean:595 *)
Theorem IndSpec_RecGraphN_total:
  IndLib L ==>
  SS.nest = SOME N ==> ~IndSpec_z SS ls ==>
  !ps. IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==>
  IndSpec_ClassLaws L SS M ls N ps ==> !ex.
    (!iss x. L.Mem x (IndSpec_Fam L SS M ls ps iss) ==>
      ?v. IndSpec_RecGraphN L SS M ls N ps ex (F,iss) x v) /\
    (!x. L.Mem x (IndSpec_classAt L SS M ls N ps) ==>
      ?v. IndSpec_RecGraphN L SS M ls N ps ex (T,[]) x v)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by metis_tac[NestRec_setlib] >>
  sg `!iss x. L.Mem x (IndSpec_Fam L SS M ls ps iss) ==>
    ?v. IndSpec_RecGraphN L SS M ls N ps ex (F,iss) x v` >-
   ((let fun use_h 0 th = qspec_then `\iss x. ?v. IndSpec_RecGraphN L SS M ls N ps ex (F,iss) x v` mp_tac th
            | use_h n th = first_assum (fn a => use_h (n-1) (MATCH_MP th a))
       in use_h 4 IndSpec_Fam_induction end) >>
     simp[] >> impl_tac >| [ALL_TAC, simp[]] >> simp[IndSpec_Inst_def] >>
     rpt gen_tac >> strip_tac >>
     `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs` by
       metis_tac[IndSpec_FitsFields_of_sep] >>
     sg `ListRel (IndSpec_IhOkN L SS M ls (IndSpec_RecGraphN L SS M ls N) ps ex fs)
            (CtorSpec_recFields c) (MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields c))` >-
      (irule ListRel_map >> Cases >> disch_tac >> drule mem_recFields >> PURE_REWRITE_TAC [FST,SND] >> strip_tac >>
       drule_all (BETA_RULE (Q.INST [`P` |-> `\iss x. ?v. IndSpec_RecGraphN L SS M ls N ps ex (F,iss) x v`] IndSpec_sep_fields)) >> disch_tac >>
       Cases_on `r` >> fs[Field_isRec_def, IndSpec_IhOkN_def, IndSpec_ihSemN_def, IndSpec_rec1Sem_def] >-
        (qexists_tac `\rho'. IndSpec_recSemN L SS M ls N ps ex (IndSpec_idxVals L SS M ls rho' l0)
          (appList L (IndSpec_fieldVal L fs q) (REVERSE (readEnv (LENGTH l) rho')))` >>
         simp[IndSpec_recSemN_def] >> rpt strip_tac >>
         `LENGTH ys = LENGTH l` by metis_tac[FitsVals_length] >>
         simp[readEnv_consList] >> irule IndSpec_RecGraphN_recFnN >> simp[] >> metis_tac[]) >>
       irule IndSpec_RecGraphN_recFnN >> simp[] >>
       irule IndSpec_class_total_of >> simp[] >>
       qexists_tac `L.sep (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
         (\x. ?v. IndSpec_RecGraphN L SS M ls N ps ex (F,IndSpec_memberIdx L SS M ls N ps) x v)` >>
       simp[NestRec_sep_mem_univ, IndSpec_Fam_mem_univ, SetLib_sep_sub, NestRec_mem_sep]) >>
     qexists_tac `appList L (IndSpec_minorAt L SS ex.mins j)
        (REVERSE fs ++ MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields c))` >>
     irule IndSpec_RecGraphN_intro >> simp[IndSpec_rstepN_def] >>
     qexistsl_tac [`j`,`c`,`fs`,`MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields c)`] >>
     simp[IndSpec_ctorVal_def]) >>
  simp[IndSpec_classAt_def] >> gen_tac >> disch_tac >> irule IndSpec_class_total_of >>
  simp[IndSpec_Fam_mem_univ, SetLib_Sub_refl] >>
  qexists_tac `IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)` >>
  simp[IndSpec_Fam_mem_univ, SetLib_Sub_refl]
QED
