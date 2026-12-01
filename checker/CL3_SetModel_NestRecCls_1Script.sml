Theory CL3_SetModel_NestRecCls_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CL3_SetModel_NestRec_1 CL3_SetModel_NestRec_2
  CL3_SetModel_NestRec_3 CL3_SetModel_NestRec_4 CL3_SetModel_UnionRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.NestNodeInd  SetModel_NestRecCls.lean:38 *)
Definition CL_SetTheory_NestNodeInd_def:
  CL_SetTheory_NestNodeInd (L:'V CL_SetTheory_ops) (nC:num) (cl:num -> ('FF,'V) CL_SetTheory_SClause) (fr:num -> 'FF)
    (pred:'V CL_SetTheory_NDec -> 'V) <=>
    (!(b:num) (c:num) (t:'V) (j:num) (fs:'V list).
       b < nC ==>
       c < (cl b).N ==>
       L.Mem t ((cl b).Is c) ==>
       (cl b).Fits (fr b) (CL_SetTheory_SClause_carrier L (cl b) (fr b)) t c j fs ==>
       L.Mem ((cl b).inj c j fs) (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L (cl b) (fr b) c) t)) /\
    (!(P:'V -> bool).
       (!(b:num) (c:num) (t:'V) (j:num) (fs:'V list).
          b < nC ==>
          c < (cl b).N ==>
          L.Mem t ((cl b).Is c) ==>
          (cl b).Fits (fr b) (CL_SetTheory_SClause_carrier L (cl b) (fr b)) t c j fs ==>
          (!(v:'V). L.Mem v (pred (<| cls := b; c := c; t := t; j := j; fs := fs |> : 'V CL_SetTheory_NDec)) ==> P v) ==>
          P (CL_SetTheory_nenc L b c t ((cl b).inj c j fs))) ==>
       (!(b:num) (c:num) (t:'V) (x:'V).
          b < nC ==>
          c < (cl b).N ==>
          L.Mem t ((cl b).Is c) ==>
          L.Mem x (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L (cl b) (fr b) c) t) ==>
          P (CL_SetTheory_nenc L b c t x)))
End

(* Lean: ConLeche.SetTheory.NestKit.toNodeInd  SetModel_NestRecCls.lean:59 *)
Definition CL_SetTheory_NestKit_toNodeInd_def:
  (CL_SetTheory_NestKit_toNodeInd : 'V CL_SetTheory_ops -> num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V) -> num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # ('V CL_SetTheory_NDec -> 'V))
    (L:'V CL_SetTheory_ops)
    (K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)) =
    (FST K, FST (SND K), FST (SND (SND K)), SND (SND (SND (SND (SND (SND K))))))
End

(* Lean: ConLeche.SetTheory.NestNodeInd.KT  SetModel_NestRecCls.lean:75 *)
Definition CL_SetTheory_NestNodeInd_KT_def:
  (CL_SetTheory_NestNodeInd_KT : 'V CL_SetTheory_ops -> num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # ('V CL_SetTheory_NDec -> 'V) -> num -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # ('V CL_SetTheory_NDec -> 'V))
    (b:num) =
    CL_SetTheory_SClause_carrier L ((FST (SND K)) b) ((FST (SND (SND K))) b)
End

(* Lean: ConLeche.SetTheory.NestNodeInd.ind_recNodesOn  SetModel_NestRecCls.lean:78 *)
Theorem CL_SetTheory_NestNodeInd_ind_recNodesOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # ('V CL_SetTheory_NDec -> 'V)).
       CL_SetTheory_NestNodeInd L (FST K) (FST (SND K)) (FST (SND (SND K))) (SND (SND (SND K))) ==>
       (!(Kr:num) (SS:num -> bool) (Rel:num -> num -> bool) (mOf:num -> num -> num) (nCt:num -> num)
         (Is:num -> 'V) (Cr:num -> 'V) (inj:num -> num -> 'V list -> 'V)
         (fitR:num -> 'V -> num -> 'V list -> bool) (predR:num # num # 'V list -> 'V).
          (!(c:num). c < Kr ==> SS c ==> (?(b:num). Rel c b)) ==>
          (!(c:num) (b:num). c < Kr ==> Rel c b ==> b < FST K) ==>
          (!(c:num) (b:num). c < Kr ==> Rel c b ==> mOf c b < ((FST (SND K)) b).N) ==>
          (!(c:num) (b:num). c < Kr ==> Rel c b ==> Is c = ((FST (SND K)) b).Is (mOf c b)) ==>
          (!(c:num) (b:num). c < Kr ==> Rel c b ==> Cr c = CL_SetTheory_NestNodeInd_KT L K b (mOf c b)) ==>
          (!(c:num) (b:num). c < Kr ==> Rel c b ==>
             (!(j:num) (fs:'V list). inj c j fs = ((FST (SND K)) b).inj (mOf c b) j fs)) ==>
          (!(c:num) (b:num). c < Kr ==> Rel c b ==>
             (!(t:'V) (j:num) (fs:'V list).
                ((FST (SND K)) b).Fits ((FST (SND (SND K))) b) (CL_SetTheory_NestNodeInd_KT L K b) t (mOf c b) j fs ==> j < nCt c)) ==>
          (!(c:num) (b:num). c < Kr ==> Rel c b ==>
             (!(t:'V) (j:num) (fs:'V list).
                ((FST (SND K)) b).Fits ((FST (SND (SND K))) b) (CL_SetTheory_NestNodeInd_KT L K b) t (mOf c b) j fs ==> fitR c t j fs)) ==>
          (!(c:num) (b:num). c < Kr ==> Rel c b ==>
             (!(t:'V) (j:num) (fs:'V list).
                L.Mem t (((FST (SND K)) b).Is (mOf c b)) ==>
                ((FST (SND K)) b).Fits ((FST (SND (SND K))) b) (CL_SetTheory_NestNodeInd_KT L K b) t (mOf c b) j fs ==>
                (!(v:'V). L.Mem v (predR (c, j, fs)) ==>
                   (?(c':num) (t':'V) (y:'V).
                      c' < Kr /\ v = CL_SetTheory_tagged L c' t' y /\
                      (?(b':num). Rel c' b' /\
                         L.Mem (CL_SetTheory_nenc L b' (mOf c' b') t' y)
                           ((SND (SND (SND K))) (<| cls := b; c := mOf c b; t := t; j := j; fs := fs |> : 'V CL_SetTheory_NDec)))))) ) ==>
          (!(P:'V -> bool).
             (!(u:'V).
                L.Mem u (CL_SetTheory_unionSet L Kr Is Cr) ==>
                (?(e:num # num # 'V list).
                   ((FST e < Kr /\ FST (SND e) < nCt (FST e) /\
                     (?(i:'V). L.Mem i (Is (FST e)) /\ fitR (FST e) i (FST (SND e)) (SND (SND e)) /\
                        u = CL_SetTheory_tagged L (FST e) i (inj (FST e) (FST (SND e)) (SND (SND e))))) /\
                    (!(v:'V). L.Mem v (predR e) ==> P v))) ==>
                P u) ==>
             (!(c:num). c < Kr ==> SS c ==>
                (!(t:'V). L.Mem t (Is c) ==>
                   (!(x:'V). L.Mem x (CL_SetTheory_app L (Cr c) t) ==>
                      P (CL_SetTheory_tagged L c t x)))))))
Proof
  gen_tac >> disch_tac >> Q.X_GEN_TAC `kk` >> PairCases_on `kk` >>
  simp [CL_SetTheory_NestNodeInd_def, CL_SetTheory_NestNodeInd_KT_def] >>
  strip_tac >> rpt gen_tac >> rpt disch_tac >> Q.X_GEN_TAC `P` >> disch_tac >>
  qpat_x_assum `!PP. _ ==> !b c t x. _`
    (qspec_then `\v. !c b. c < Kr ==> Rel c b ==> !t x.
       v = CL_SetTheory_nenc L b (mOf c b) t x ==> P (CL_SetTheory_tagged L c t x)` mp_tac) >>
  BETA_TAC >> impl_tac
  >- (
    rpt strip_tac >>
    drule CL_SetTheory_nenc_inj >>
    disch_then (drule_then strip_assume_tac) >>
    gvs [] >>
    qpat_x_assum `!u. L.Mem u (CL_SetTheory_unionSet L Kr Is Cr) ==> _`
       (match_mp_tac o REWRITE_RULE [AND_IMP_INTRO]) >>
    conj_tac
    >- (irule CL_SetTheory_tagged_mem_unionSet >> metis_tac []) >>
    qexists_tac `(c',j,fs)` >> simp [] >> rpt conj_tac
    >- metis_tac []
    >- (qexists_tac `t` >> metis_tac []) >>
    rpt strip_tac >>
    qpat_x_assum `!c b. c < Kr ==> Rel c b ==> !t j fs. _ ==> _ ==> !w. L.Mem w (predR (c,j,fs)) ==> _`
      (qspecl_then [`c'`,`b`] mp_tac) >>
    simp [] >> disch_then (qspecl_then [`t`,`j`,`fs`] mp_tac) >>
    simp [] >> disch_then (qspec_then `v` mp_tac) >> simp [] >>
    strip_tac >> gvs [] >> metis_tac []) >>
  rpt strip_tac >>
  qpat_x_assum `!c. c < Kr ==> SS c ==> ?b. Rel c b`
    (qspec_then `c` mp_tac) >> simp [] >> strip_tac >>
  qpat_x_assum `!bb cc tt xx. bb < kk0 ==> _`
    (qspecl_then [`b`,`mOf c b`,`t`,`x`]
      (mp_tac o REWRITE_RULE [AND_IMP_INTRO])) >>
  impl_tac >- metis_tac [] >>
  disch_then (qspecl_then [`c`,`b`] mp_tac) >>
  simp [] >> disch_then (qspecl_then [`t`,`x`] mp_tac) >> simp []
QED
