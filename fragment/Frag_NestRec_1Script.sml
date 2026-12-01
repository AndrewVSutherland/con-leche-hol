Theory Frag_NestRec_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8

(* Lean: Fragment.JIdx  NestRec.lean:51 *)
Type JIdx = “:bool # 'V list”

(* Lean: Fragment.RecEx  NestRec.lean:55 *)
Datatype:
  RecEx = <|
    m : 'V;
    m1 : 'V;
    mins : 'V list;
    minsK : 'V list
  |>
End

(* Lean: Fragment.RecPN  NestRec.lean:68 *)
Type RecPN = “:'V list -> 'V RecEx -> 'V JIdx -> 'V -> 'V -> bool”

(* Lean: Fragment.IndSpec.classFieldSet  NestRec.lean:78 *)
Definition IndSpec_classFieldSet_def:
  (IndSpec_classFieldSet L SS M ls N X Q ps fs (Field_reflexive tele es) =
    IndSpec_adm L SS ls X) /\
  (IndSpec_classFieldSet L SS M ls N X Q ps fs Field_container =
    L.sep (IndSpec_classSet L SS M ls N ps X) Q) /\
  (IndSpec_classFieldSet L SS M ls N X Q ps fs (Field_ordinary A) =
    IndSpec_fieldSet L SS M ls (IndSpec_Fam L SS M ls ps) ps fs (Field_ordinary A))
End

(* Lean: Fragment.IndSpec.ClassFits  NestRec.lean:91 *)
Definition IndSpec_ClassFits_def:
  (IndSpec_ClassFits L SS M ls N X Q ps [] [] <=> T) /\
  (IndSpec_ClassFits L SS M ls N X Q ps (f::fs) (v::vs) <=>
    IndSpec_ClassFits L SS M ls N X Q ps fs vs /\
    L.Mem v (IndSpec_classFieldSet L SS M ls N X Q ps vs f)) /\
  (IndSpec_ClassFits L SS M ls N X Q ps [] (v::vs) <=> F) /\
  (IndSpec_ClassFits L SS M ls N X Q ps (f::fs) [] <=> F)
End

(* Lean: Fragment.IndSpec.classAt  NestRec.lean:98 *)
Definition IndSpec_classAt_def:
  IndSpec_classAt L SS M ls N ps =
    IndSpec_classSet L SS M ls N ps (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
End

(* Lean: Fragment.IndSpec.ClassInv  NestRec.lean:103 *)
Definition IndSpec_ClassInv_def:
  IndSpec_ClassInv L SS M ls N ps X <=>
    !x. L.Mem x (IndSpec_classSet L SS M ls N ps X) ==>
      ?j c fs. oEL j N.K.ctors = SOME c /\
        IndSpec_ClassFits L SS M ls N X (\y. T) ps (IndSpec_classCtor SS N c).fields fs /\
        x = L.tag j (L.tuple (REVERSE fs))
End

(* Lean: Fragment.IndSpec.ClassIntro  NestRec.lean:109 *)
Definition IndSpec_ClassIntro_def:
  IndSpec_ClassIntro L SS M ls N ps X <=>
    !j c fs. oEL j N.K.ctors = SOME c ==>
      IndSpec_ClassFits L SS M ls N X (\y. T) ps (IndSpec_classCtor SS N c).fields fs ==>
      L.Mem (L.tag j (L.tuple (REVERSE fs))) (IndSpec_classSet L SS M ls N ps X)
End

(* Lean: Fragment.IndSpec.ClassInd  NestRec.lean:115 *)
Definition IndSpec_ClassInd_def:
  IndSpec_ClassInd L SS M ls N ps X <=>
    !Q. (!j c fs. oEL j N.K.ctors = SOME c ==>
      IndSpec_ClassFits L SS M ls N X (\y. L.Mem y (IndSpec_classSet L SS M ls N ps X) /\ Q y)
        ps (IndSpec_classCtor SS N c).fields fs ==>
      Q (L.tag j (L.tuple (REVERSE fs)))) ==>
    !x. L.Mem x (IndSpec_classSet L SS M ls N ps X) ==> Q x
End

(* Lean: Fragment.IndSpec.ClassLaws  NestRec.lean:126 *)
Definition IndSpec_ClassLaws_def:
  IndSpec_ClassLaws L SS M ls N ps <=>
    (!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> IndSpec_ClassInv L SS M ls N ps X) /\
    (!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> IndSpec_ClassIntro L SS M ls N ps X) /\
    (!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> IndSpec_ClassInd L SS M ls N ps X) /\
    (!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
      L.Mem (IndSpec_classSet L SS M ls N ps X) (L.univv (IndSpec_u0 SS ls))) /\
    (!X Y. SetLib_Sub L X Y ==> L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
      L.Mem Y (L.univv (IndSpec_u0 SS ls)) ==>
      SetLib_Sub L (IndSpec_classSet L SS M ls N ps X) (IndSpec_classSet L SS M ls N ps Y))
End

(* Lean: Fragment.IndSpec.IhOkN  NestRec.lean:144 *)
Definition IndSpec_IhOkN_def:
  (IndSpec_IhOkN L SS M ls (R : 'V RecPN) ps ex fs (k,Field_reflexive tele es) ih <=>
    let rho = consList (IndSpec_earlier fs k) (envP L ps) in
    ?g. ih = lamCtx L M (IndSpec_psi SS ls) rho tele g /\
      !ys. FitsVals L M (IndSpec_psi SS ls) rho tele ys ==>
        let iss = IndSpec_idxVals L SS M ls (consList ys rho) es in
        R ps ex (F,iss) (appList L (IndSpec_fieldVal L fs k) (REVERSE ys)) (g (consList ys rho))) /\
  (IndSpec_IhOkN L SS M ls R ps ex fs (k,Field_container) ih <=>
    R ps ex (T,[]) (IndSpec_fieldVal L fs k) ih) /\
  (IndSpec_IhOkN L SS M ls R ps ex fs (k,Field_ordinary A) ih <=> F)
End

(* Lean: Fragment.IndSpec.IhOkN_nil  NestRec.lean:160 *)
Theorem IndSpec_IhOkN_nil:
  IndLib L ==>
  (IndSpec_IhOkN L SS M ls R ps ex fs (k,Field_reflexive [] es) ih <=>
    R ps ex (F,IndSpec_idxVals L SS M ls (consList (IndSpec_earlier fs k) (envP L ps)) es)
      (IndSpec_fieldVal L fs k) ih)
Proof
  strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  simp[IndSpec_IhOkN_def,lamCtx_nil] >> eq_tac
  >- (strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
      simp[FitsVals_def,consList_nil,appList_def]) >>
  strip_tac >> qexists_tac `\rho. ih` >>
  simp[] >> Cases >> simp[FitsVals_def,consList_nil,appList_def]
QED

(* Lean: Fragment.IndSpec.minorKAt  NestRec.lean:176 *)
Definition IndSpec_minorKAt_def:
  IndSpec_minorKAt (L : 'V lib) N minsK j = List_getD minsK (NestInfo_nK N - 1 - j) L.pt
End

(* Lean: Fragment.IndSpec.rstepN  NestRec.lean:180 *)
Definition IndSpec_rstepN_def:
  IndSpec_rstepN L SS M ls N R ps ex tgt x v <=>
    (?j c fs ihs iss. tgt = (F,iss) /\ oEL j SS.toIndBase.ctors = SOME c /\
      IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs /\
      iss = IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx /\
      x = L.tag (IndSpec_tagOf SS j) (L.tuple (REVERSE fs)) /\
      ListRel (IndSpec_IhOkN L SS M ls R ps ex fs) (CtorSpec_recFields c) ihs /\
      v = appList L (IndSpec_minorAt L SS ex.mins j) (REVERSE fs ++ ihs)) \/
    (?j c fs ihs. tgt = (T,[]) /\ oEL j N.K.ctors = SOME c /\
      IndSpec_ClassFits L SS M ls N (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
        (\y. T) ps (IndSpec_classCtor SS N c).fields fs /\
      x = L.tag j (L.tuple (REVERSE fs)) /\
      ListRel (IndSpec_IhOkN L SS M ls R ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs /\
      v = appList L (IndSpec_minorKAt L N ex.minsK j) (REVERSE fs ++ ihs))
End

(* Lean: Fragment.IndSpec.rstepTN  NestRec.lean:196 *)
Definition IndSpec_rstepTN_def:
  IndSpec_rstepTN L SS M ls N R (ps,ex,tgt,x,v) <=>
    IndSpec_rstepN L SS M ls N (\ps ex tgt x v. R (ps,ex,tgt,x,v)) ps ex tgt x v
End

(* Lean: Fragment.IndSpec.RecGraphN  NestRec.lean:201 *)
Definition IndSpec_RecGraphN_def:
  IndSpec_RecGraphN L SS M ls N ps ex tgt x v <=>
    Lfp (IndSpec_rstepTN L SS M ls N) (ps,ex,tgt,x,v)
End

(* Lean: Fragment.IndSpec.recFnN  NestRec.lean:206 *)
Definition IndSpec_recFnN_def:
  IndSpec_recFnN L SS M ls N ps ex tgt x =
    if (?v. IndSpec_RecGraphN L SS M ls N ps ex tgt x v) then
      (@v. IndSpec_RecGraphN L SS M ls N ps ex tgt x v)
    else L.pt
End

(* Lean: Fragment.IndSpec.recSemN  NestRec.lean:211 *)
Definition IndSpec_recSemN_def:
  IndSpec_recSemN L SS M ls N ps ex iss tt = IndSpec_recFnN L SS M ls N ps ex (F,iss) tt
End

(* Lean: Fragment.IndSpec.rec1Sem  NestRec.lean:216 *)
Definition IndSpec_rec1Sem_def:
  IndSpec_rec1Sem L SS M ls N ps ex tt = IndSpec_recFnN L SS M ls N ps ex (T,[]) tt
End

(* Lean: Fragment.IndSpec.ihSemN  NestRec.lean:221 *)
Definition IndSpec_ihSemN_def:
  (IndSpec_ihSemN L SS M ls N ps ex fs (k,Field_reflexive tele es) =
    let rho = consList (IndSpec_earlier fs k) (envP L ps) in
    lamCtx L M (IndSpec_psi SS ls) rho tele (\rho'.
      IndSpec_recSemN L SS M ls N ps ex (IndSpec_idxVals L SS M ls rho' es)
        (appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) rho'))))) /\
  (IndSpec_ihSemN L SS M ls N ps ex fs (k,Field_container) =
    IndSpec_rec1Sem L SS M ls N ps ex (IndSpec_fieldVal L fs k)) /\
  (IndSpec_ihSemN L SS M ls N ps ex fs (k,Field_ordinary A) = L.pt)
End

(* Lean: Fragment.IndSpec.IhTypedN  NestRec.lean:233 *)
Definition IndSpec_IhTypedN_def:
  (IndSpec_IhTypedN L SS M ls ps ex fs (k,Field_reflexive tele es) ih <=>
    let rho = consList (IndSpec_earlier fs k) (envP L ps) in
    L.Mem ih (piCtx L M (IndSpec_psi SS ls) rho tele (\rho'.
      appList L ex.m (REVERSE (IndSpec_idxVals L SS M ls rho' es) ++
        [appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) rho'))])))) /\
  (IndSpec_IhTypedN L SS M ls ps ex fs (k,Field_container) ih <=>
    L.Mem ih (appList L ex.m1 [IndSpec_fieldVal L fs k])) /\
  (IndSpec_IhTypedN L SS M ls ps ex fs (k,Field_ordinary A) ih <=> T)
End

(* Lean: Fragment.IndSpec.MinorOkN  NestRec.lean:245 *)
Definition IndSpec_MinorOkN_def:
  IndSpec_MinorOkN L SS M ls ps ex j c <=>
    !fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>
      !ihs. ListRel (IndSpec_IhTypedN L SS M ls ps ex fs) (CtorSpec_recFields c) ihs ==>
        L.Mem (appList L (IndSpec_minorAt L SS ex.mins j) (REVERSE fs ++ ihs))
          (appList L ex.m (REVERSE (IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx) ++
            [IndSpec_ctorVal L SS ls j fs]))
End

(* Lean: Fragment.IndSpec.MinorOkK  NestRec.lean:254 *)
Definition IndSpec_MinorOkK_def:
  IndSpec_MinorOkK L SS M ls N ps ex j c <=>
    !fs. IndSpec_ClassFits L SS M ls N (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
      (\y. T) ps (IndSpec_classCtor SS N c).fields fs ==>
      !ihs. ListRel (IndSpec_IhTypedN L SS M ls ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs ==>
        L.Mem (appList L (IndSpec_minorKAt L N ex.minsK j) (REVERSE fs ++ ihs))
          (appList L ex.m1 [L.tag j (L.tuple (REVERSE fs))])
End

(* Lean: Fragment.ListRel.exists_of_forall  NestRec.lean:268 *)
Theorem ListRel_exists_of_forall:
  (!a. MEM a ll ==> ?b. R a b) ==> ?bs. ListRel R ll bs
Proof
  Induct_on `ll` >> simp[MEM] >- (qexists_tac `[]` >> simp[ListRel_def]) >>
  rpt strip_tac >>
  `?b. R h b` by metis_tac[] >>
  `?bs. ListRel R ll bs` by metis_tac[] >>
  qexists_tac `b::bs` >> simp[ListRel_def]
QED

(* Lean: Fragment.IndSpec.classCtor_fields_get  NestRec.lean:283 *)
Theorem IndSpec_classCtor_fields_get:
  oEL (LENGTH (IndSpec_classCtor SS N c).fields - 1 - k) (IndSpec_classCtor SS N c).fields = SOME f ==>
  k < LENGTH (IndSpec_classCtor SS N c).fields ==>
  ?f0. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f0 /\ f = IndSpec_classField SS N k f0
Proof
  simp[IndSpec_classCtor_def,IndSpec_length_classFields,IndSpec_classFields_getElemQ] >>
  rpt strip_tac >>
  `LENGTH c.fields - 1 - (LENGTH c.fields - (k + 1)) = k` by decide_tac >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.classField_reflexive  NestRec.lean:301 *)
Theorem IndSpec_classField_reflexive:
  IndSpec_classField SS N k f0 = Field_reflexive tele es ==>
    tele = [] /\ es = MAP (\x. Expr_liftN k x 0) N.idx
Proof
  Cases_on `f0` >> simp[IndSpec_classField_def] >> rw[] >> gvs[]
QED

(* Lean: Fragment.IndSpec.idxVals_liftN  NestRec.lean:323 *)
Theorem IndSpec_idxVals_liftN:
  IndLib L ==>
  LENGTH fs = k ==> !es.
  IndSpec_idxVals L SS M ls (consList fs (envP L ps)) (MAP (\x. Expr_liftN k x 0) es) =
  IndSpec_idxVals L SS M ls (envP L ps) es
Proof
  strip_tac >> disch_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `shiftE k 0 (consList fs (envP L ps)) = envP L ps`
    by metis_tac[shiftE_consList'] >>
  simp[IndSpec_idxVals_def,MAP_MAP_o,combinTheory.o_DEF,interp_liftN] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

(* Lean: Fragment.IndSpec.length_earlier  NestRec.lean:334 *)
Theorem IndSpec_length_earlier:
  k <= LENGTH (fs : 'V list) ==> LENGTH (IndSpec_earlier fs k) = k
Proof
  simp[IndSpec_earlier_def] >> decide_tac
QED

(* Lean: Fragment.IndSpec.memberIdx_earlier  NestRec.lean:337 *)
Theorem IndSpec_memberIdx_earlier:
  IndLib L ==>
  k <= LENGTH fs ==>
  IndSpec_idxVals L SS M ls (consList (IndSpec_earlier fs k) (envP L ps)) (MAP (\x. Expr_liftN k x 0) N.idx) =
  IndSpec_memberIdx L SS M ls N ps
Proof
  rpt strip_tac >> simp[IndSpec_memberIdx_def] >>
  irule IndSpec_idxVals_liftN >> simp[IndSpec_length_earlier]
QED

(* Lean: Fragment.IndSpec.ClassFits_length  NestRec.lean:346 *)
Theorem IndSpec_ClassFits_length:
  IndLib L ==>
  IndSpec_ClassFits L SS M ls N X Q ps fields fs ==> LENGTH fs = LENGTH fields
Proof
  strip_tac >> qid_spec_tac `fs` >>
  Induct_on `fields` >> Cases_on `fs` >> simp[IndSpec_ClassFits_def]
QED

(* Lean: Fragment.IndSpec.ClassFits_get  NestRec.lean:354 *)
Theorem IndSpec_ClassFits_get:
  IndLib L ==>
  IndSpec_ClassFits L SS M ls N X Q ps fields fs ==>
  !k f. oEL (LENGTH fields - 1 - k) fields = SOME f ==> k < LENGTH fields ==>
    L.Mem (IndSpec_fieldVal L fs k) (IndSpec_classFieldSet L SS M ls N X Q ps (IndSpec_earlier fs k) f)
Proof
  strip_tac >> qid_spec_tac `fs` >> Induct_on `fields` >> Cases_on `fs` >>
  simp[IndSpec_ClassFits_def] >> rpt strip_tac >>
  rename1 `L.Mem (IndSpec_fieldVal L (v::vs) k) _` >>
  `LENGTH vs = LENGTH fields` by metis_tac[IndSpec_ClassFits_length] >>
  Cases_on `k = LENGTH fields`
  >- (gvs[oEL_def,IndSpec_fieldVal_def,IndSpec_earlier_def,ADD1,
          List_getD_def,Option_getD_def,DROP_def]) >>
  `k < LENGTH fields` by decide_tac >>
  `SUC (LENGTH fields) - (k + 1) <> 0` by decide_tac >>
  `SUC (LENGTH fields) - (k + 1) - 1 = LENGTH fields - (k + 1)` by decide_tac >>
  fs[oEL_def] >>
  simp[IndSpec_fieldVal_cons,IndSpec_earlier_cons,LESS_IMP_LESS_OR_EQ] >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.classFieldSet_mono  NestRec.lean:380 *)
Theorem IndSpec_classFieldSet_mono:
  IndLib L ==>
  IndSpec_ClassLaws L SS M ls N ps ==>
  L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
  L.Mem Y (L.univv (IndSpec_u0 SS ls)) ==> SetLib_Sub L X Y ==>
  SetLib_Sub L (IndSpec_classFieldSet L SS M ls N X Q ps fs f)
    (IndSpec_classFieldSet L SS M ls N Y (\y. T) ps fs f)
Proof
  rpt strip_tac >> Cases_on `f` >> simp[IndSpec_classFieldSet_def]
  >- simp[SetLib_Sub_def]
  >- metis_tac[IndSpec_adm_mono] >>
  `!A P z. L.Mem z (L.sep A P) <=> L.Mem z A /\ P z`
    by fs[IndLib_def,UnivLib_def,SetLib_def] >>
  `SetLib_Sub L (IndSpec_classSet L SS M ls N ps X)
                (IndSpec_classSet L SS M ls N ps Y)`
    by fs[IndSpec_ClassLaws_def] >>
  fs[SetLib_Sub_def]
QED

(* Lean: Fragment.IndSpec.ClassFits_mono  NestRec.lean:393 *)
Theorem IndSpec_ClassFits_mono:
  IndLib L ==>
  IndSpec_ClassLaws L SS M ls N ps ==>
  L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
  L.Mem Y (L.univv (IndSpec_u0 SS ls)) ==> SetLib_Sub L X Y ==>
  IndSpec_ClassFits L SS M ls N X Q ps fields fs ==>
  IndSpec_ClassFits L SS M ls N Y (\y. T) ps fields fs
Proof
  ntac 5 strip_tac >> qid_spec_tac `fs` >>
  Induct_on `fields` >> Cases_on `fs` >> simp[IndSpec_ClassFits_def] >>
  rpt strip_tac >> TRY (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  rename1 `L.Mem v (IndSpec_classFieldSet L SS M ls N Y (\y. T) ps vs f)` >>
  `SetLib_Sub L (IndSpec_classFieldSet L SS M ls N X Q ps vs f)
                (IndSpec_classFieldSet L SS M ls N Y (\y. T) ps vs f)`
    by (irule IndSpec_classFieldSet_mono >> simp[]) >>
  fs[SetLib_Sub_def]
QED

(* Lean: Fragment.IndSpec.IhOkN_mono  NestRec.lean:408 *)
Theorem IndSpec_IhOkN_mono:
  IndLib L ==>
  (!ps ex tgt x v. R ps ex tgt x v ==> R' ps ex tgt x v) ==>
  !ps ex fs kf ih. IndSpec_IhOkN L SS M ls R ps ex fs kf ih ==>
    IndSpec_IhOkN L SS M ls R' ps ex fs kf ih
Proof
  strip_tac >> disch_tac >> rpt gen_tac >>
  PairCases_on `kf` >> Cases_on `kf1` >> simp[IndSpec_IhOkN_def] >>
  strip_tac >- (qexists_tac `g` >> metis_tac[]) >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.rstepTN_mono  NestRec.lean:419 *)
Theorem IndSpec_rstepTN_mono:
  IndLib L ==>
  Mono (IndSpec_rstepTN L SS M ls N)
Proof
  strip_tac >> rw[Mono_def] >> PairCases_on `a` >>
  fs[IndSpec_rstepTN_def] >>
  sg `!ps ex fs kf ih.
      IndSpec_IhOkN L SS M ls (\ps ex tgt x v. P (ps,ex,tgt,x,v)) ps ex fs kf ih ==>
      IndSpec_IhOkN L SS M ls (\ps ex tgt x v. Q (ps,ex,tgt,x,v)) ps ex fs kf ih`
  >- (rpt gen_tac >> strip_tac >> irule IndSpec_IhOkN_mono >> simp[] >>
      qexists_tac `(\ps ex tgt x v. P (ps,ex,tgt,x,v))` >> simp[]) >>
  sg `!ps ex fs l1 l2.
      ListRel (IndSpec_IhOkN L SS M ls (\ps ex tgt x v. P (ps,ex,tgt,x,v)) ps ex fs) l1 l2 ==>
      ListRel (IndSpec_IhOkN L SS M ls (\ps ex tgt x v. Q (ps,ex,tgt,x,v)) ps ex fs) l1 l2`
  >- (ntac 3 gen_tac >>
      qpat_x_assum `!ps ex fs kf ih. _`
        (qspecl_then [`ps`,`ex`,`fs`] (mp_tac o MATCH_MP ListRel_mono)) >>
      simp[]) >>
  fs[IndSpec_rstepN_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.RecGraphN_intro  NestRec.lean:428 *)
Theorem IndSpec_RecGraphN_intro:
  IndLib L ==>
  IndSpec_rstepN L SS M ls N (IndSpec_RecGraphN L SS M ls N) ps ex tgt x v ==>
  IndSpec_RecGraphN L SS M ls N ps ex tgt x v
Proof
  rpt strip_tac >> rw[IndSpec_RecGraphN_def] >>
  irule Lfp_closed >> simp[IndSpec_rstepTN_mono,IndSpec_rstepTN_def] >>
  `(\ps ex tgt x v. Lfp (IndSpec_rstepTN L SS M ls N) (ps,ex,tgt,x,v)) =
    IndSpec_RecGraphN L SS M ls N` by simp[FUN_EQ_THM,IndSpec_RecGraphN_def] >>
  simp[]
QED
