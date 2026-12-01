Theory CL3_SetModel_NestRec_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Sep CL_SetTheory_Derive_Sep_1 CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Derive_LfpFam
  CL3_SetModel_TaggedSum_1 CL3_SetModel_UnionRec_1 CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2 CL3_SetModel_NestRec_1 CL3_SetModel_NestRec_2
  CL3_SetModel_NestRec_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.NestKit  SetModel_NestRec.lean:180 *)
Definition CL_SetTheory_NestKit_def:
  CL_SetTheory_NestKit (L:'V CL_SetTheory_ops) (nC:num) (cl:num -> ('FF,'V) CL_SetTheory_SClause) (fr:num -> 'FF)
    (dp:num -> num)
    (D:num)
    (Adm:num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool)
    (pred:'V CL_SetTheory_NDec -> 'V) <=>
    (!(b:num). b < nC ==> dp b < D) /\
    (!(b:num).
       b < nC ==>
       (!(G:num -> num -> 'V -> 'V -> bool) (rho:'FF). Adm b G rho ==> CL_SetTheory_SClause_OkAt L (cl b) rho)) /\
    (!(b:num).
       b < nC ==>
       (!(G:num -> num -> 'V -> 'V -> bool).
          (!(b':num) (c:num) (t:'V) (y:'V).
             G b' c t y ==>
             L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L (cl b') (fr b') c) t)) ==>
          (!(rho:'FF).
             Adm b G rho ==>
             (!(Y:num -> 'V).
                CL_SetTheory_InTupleSpace L (cl b).w (cl b).N (cl b).Is Y ==>
                CL_SetTheory_TupleLe L (cl b).N (cl b).Is Y (CL_SetTheory_SClause_carrier L (cl b) (fr b)) ==>
                (!(t:'V) (c:num) (j:num) (fs:'V list).
                   c < (cl b).N ==>
                   (cl b).Fits rho Y t c j fs ==>
                   (cl b).Fits (fr b) (CL_SetTheory_SClause_carrier L (cl b) (fr b)) t c j fs))))) /\
    (!(b:num).
       b < nC ==>
       (!(G:num -> num -> 'V -> 'V -> bool) (rho:'FF).
          Adm b G rho ==>
          (!(Y:num -> 'V).
             CL_SetTheory_InTupleSpace L (cl b).w (cl b).N (cl b).Is Y ==>
             (!(c:num) (t:'V) (j:num) (fs:'V list).
                c < (cl b).N ==>
                L.Mem t ((cl b).Is c) ==>
                (cl b).Fits rho Y t c j fs ==>
                (!(u:'V).
                   L.Mem u (pred (<| cls := b; c := c; t := t; j := j; fs := fs |> : 'V CL_SetTheory_NDec)) ==>
                   (?(b':num) (c':num) (t':'V) (y:'V).
                      b' < nC /\
                      c' < (cl b').N /\
                      L.Mem t' ((cl b').Is c') /\
                      u = CL_SetTheory_nenc L b' c' t' y /\
                      (b' = b /\ L.Mem y (CL_SetTheory_app L (Y c') t') \/
                       G b' c' t' y \/
                       dp b < dp b' /\
                       (?(rho':'FF).
                          Adm b' (CL_SetTheory_addOwn L G b (cl b).N (cl b).Is Y) rho' /\
                          L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L (cl b') rho' c') t'))))))))) /\
    (!(b:num).
       b < nC ==>
       (?(c:num). c < (cl b).N /\ (?(t:'V). L.Mem t ((cl b).Is c))) ==>
       (!(G:num -> num -> 'V -> 'V -> bool).
          (!(b':num) (c:num) (t:'V) (y:'V).
             b' < nC ==>
             dp b' < dp b ==>
             c < (cl b').N ==>
             L.Mem t ((cl b').Is c) ==>
             L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L (cl b') (fr b') c) t) ==>
             G b' c t y) ==>
          Adm b G (fr b)))
End

(* Lean: ConLeche.SetTheory.NestKit.KT  SetModel_NestRec.lean:235 *)
Definition CL_SetTheory_NestKit_KT_def:
  (CL_SetTheory_NestKit_KT : 'V CL_SetTheory_ops -> num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V) -> num -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V))
    (b:num) =
    CL_SetTheory_SClause_carrier L ((FST (SND K)) b) ((FST (SND (SND K))) b)
End

(* Lean: ConLeche.SetTheory.NestKit.U  SetModel_NestRec.lean:238 *)
Definition CL_SetTheory_NestKit_U_def:
  (CL_SetTheory_NestKit_U : 'V CL_SetTheory_ops -> num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)) =
    CL_SetTheory_sigmaPairs L
      (CL_SetTheory_sep L (CL_SetTheory_omega L) (\(a:'V). ?(n:num). n < FST K /\ a = CL_SetTheory_vnat L n))
      (CL_SetTheory_Tower_natFibre L
         (\(b:num).
            CL_SetTheory_unionSet L ((FST (SND K)) b).N ((FST (SND K)) b).Is (CL_SetTheory_NestKit_KT L K b)))
End

(* Lean: ConLeche.SetTheory.NestKit.mem_U  SetModel_NestRec.lean:243 *)
Theorem CL_SetTheory_NestKit_mem_U:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)).
       CL_SetTheory_NestKit L (FST K) (FST (SND K)) (FST (SND (SND K))) (FST (SND (SND (SND K)))) (FST (SND (SND (SND (SND K))))) (FST (SND (SND (SND (SND (SND K)))))) (SND (SND (SND (SND (SND (SND K)))))) ==>
       (!(u:'V).
          L.Mem u (CL_SetTheory_NestKit_U L K) <=>
            (?(b:num) (c:num) (t:'V) (x:'V).
               b < FST K /\
               c < ((FST (SND K)) b).N /\
               L.Mem t (((FST (SND K)) b).Is c) /\
               L.Mem x (CL_SetTheory_app L (CL_SetTheory_NestKit_KT L K b c) t) /\
               u = CL_SetTheory_nenc L b c t x)))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_NestKit_U_def, CL_SetTheory_mem_sigmaPairs,
        CL_SetTheory_mem_sep, CL_SetTheory_Tower_natFibre_vnat,
        CL_SetTheory_mem_unionSet, CL_SetTheory_vnat_mem_omega,
        CL_SetTheory_nenc_def, PULL_EXISTS]
QED

(* Lean: ConLeche.SetTheory.NestKit.nenc_mem_U  SetModel_NestRec.lean:259 *)
Theorem CL_SetTheory_NestKit_nenc_mem_U:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)).
       CL_SetTheory_NestKit L (FST K) (FST (SND K)) (FST (SND (SND K))) (FST (SND (SND (SND K)))) (FST (SND (SND (SND (SND K))))) (FST (SND (SND (SND (SND (SND K)))))) (SND (SND (SND (SND (SND (SND K)))))) ==>
       (!(b:num) (c:num) (t:'V) (x:'V).
          b < FST K ==>
          c < ((FST (SND K)) b).N ==>
          L.Mem t (((FST (SND K)) b).Is c) ==>
          L.Mem x (CL_SetTheory_app L (CL_SetTheory_NestKit_KT L K b c) t) ==>
          L.Mem (CL_SetTheory_nenc L b c t x) (CL_SetTheory_NestKit_U L K)))
Proof
  metis_tac [CL_SetTheory_NestKit_mem_U]
QED

(* Lean: ConLeche.SetTheory.NestKit.Dec  SetModel_NestRec.lean:263 *)
Definition CL_SetTheory_NestKit_Dec_def:
  (CL_SetTheory_NestKit_Dec : 'V CL_SetTheory_ops -> num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V) -> 'V -> 'V CL_SetTheory_NDec -> bool)
    (L:'V CL_SetTheory_ops)
    (K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V))
    (u:'V)
    (d:'V CL_SetTheory_NDec) <=>
    d.cls < FST K /\
    d.c < ((FST (SND K)) d.cls).N /\
    L.Mem d.t (((FST (SND K)) d.cls).Is d.c) /\
    ((FST (SND K)) d.cls).Fits ((FST (SND (SND K))) d.cls) (CL_SetTheory_NestKit_KT L K d.cls) d.t d.c d.j d.fs /\
    u = CL_SetTheory_nenc L d.cls d.c d.t (((FST (SND K)) d.cls).inj d.c d.j d.fs)
End

(* Lean: ConLeche.SetTheory.NestKit.okT  SetModel_NestRec.lean:270 *)
Theorem CL_SetTheory_NestKit_okT:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)).
       CL_SetTheory_NestKit L (FST K) (FST (SND K)) (FST (SND (SND K))) (FST (SND (SND (SND K)))) (FST (SND (SND (SND (SND K))))) (FST (SND (SND (SND (SND (SND K)))))) (SND (SND (SND (SND (SND (SND K)))))) ==>
       (!(b:num).
          b < FST K ==>
          (?(c:num). c < ((FST (SND K)) b).N /\ (?(t:'V). L.Mem t (((FST (SND K)) b).Is c))) ==>
          CL_SetTheory_SClause_OkAt L ((FST (SND K)) b) ((FST (SND (SND K))) b)))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  rewrite_tac [CL_SetTheory_NestKit_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  qpat_x_assum `!b. _ ==> _ ==> !G. _` (qspec_then `b` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `\b c t y. T` mp_tac) >> simp [] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.NestKit.Good  SetModel_NestRec.lean:275 *)
Definition CL_SetTheory_NestKit_Good_def:
  (CL_SetTheory_NestKit_Good : 'V CL_SetTheory_ops -> num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V) -> ('V -> bool) -> num -> num -> 'V -> 'V -> bool)
    (L:'V CL_SetTheory_ops)
    (K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V))
    (P:'V -> bool)
    (b:num)
    (c:num)
    (t:'V)
    (y:'V) <=>
    L.Mem y (CL_SetTheory_app L (CL_SetTheory_NestKit_KT L K b c) t) /\ P (CL_SetTheory_nenc L b c t y)
End

(* Lean: ConLeche.SetTheory.NestKit.claim_step  SetModel_NestRec.lean:281 *)
Theorem CL_SetTheory_NestKit_claim_step:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)).
       CL_SetTheory_NestKit L (FST K) (FST (SND K)) (FST (SND (SND K))) (FST (SND (SND (SND K)))) (FST (SND (SND (SND (SND K))))) (FST (SND (SND (SND (SND (SND K)))))) (SND (SND (SND (SND (SND (SND K)))))) ==>
       (!(P:'V -> bool).
          (!(u:'V).
          L.Mem u (CL_SetTheory_NestKit_U L K) ==>
          (?(d:'V CL_SetTheory_NDec).
             CL_SetTheory_NestKit_Dec L K u d /\ (!(j:'V). L.Mem j ((SND (SND (SND (SND (SND (SND K)))))) d) ==> P j)) ==>
          P u) ==>
          (!(b:num).
             b < FST K ==>
             (!(b':num).
             b' < FST K ==>
             (FST (SND (SND (SND K)))) b < (FST (SND (SND (SND K)))) b' ==>
             (!(G:num -> num -> 'V -> 'V -> bool).
                (!(b'':num) (c:num) (t:'V) (y:'V). G b'' c t y ==> CL_SetTheory_NestKit_Good L K P b'' c t y) ==>
                (!(rho:'FF).
                   (FST (SND (SND (SND (SND (SND K)))))) b' G rho ==>
                   (!(c:num).
                      c < ((FST (SND K)) b').N ==>
                      (!(t:'V).
                         L.Mem t (((FST (SND K)) b').Is c) ==>
                         (!(y:'V).
                            L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L ((FST (SND K)) b') rho c) t) ==>
                            CL_SetTheory_NestKit_Good L K P b' c t y)))))) ==>
             (!(G:num -> num -> 'V -> 'V -> bool).
             (!(b':num) (c:num) (t:'V) (y:'V). G b' c t y ==> CL_SetTheory_NestKit_Good L K P b' c t y) ==>
             (!(rho:'FF).
                (FST (SND (SND (SND (SND (SND K)))))) b G rho ==>
                (!(c:num).
                   c < ((FST (SND K)) b).N ==>
                   (!(t:'V).
                      L.Mem t (((FST (SND K)) b).Is c) ==>
                      (!(y:'V).
                         L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L ((FST (SND K)) b) rho c) t) ==>
                         CL_SetTheory_NestKit_Good L K P b c t y))))))))
Proof
  gen_tac >> strip_tac >> qx_gen_tac `kk` >> strip_tac >>
  gen_tac >> strip_tac >> gen_tac >> strip_tac >> strip_tac >>
  gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `CL_SetTheory_SClause_OkAt L ((FST (SND kk)) b) rho` by
    (fs [CL_SetTheory_NestKit_def] >> metis_tac []) >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    qspecl_then [`(FST (SND kk)) b`,`rho`]
      (fn th => qpat_assum `CL_SetTheory_SClause_OkAt L _ rho` (fn hok =>
        qspec_then `CL_SetTheory_NestKit_Good L kk P b`
          match_mp_tac (MATCH_MP th hok)))
      (MATCH_MP CL_SetTheory_SClause_OkAt_ind hL)) >>
  rpt strip_tac >>
  qabbrev_tac `S0 = CL_SetTheory_sepTuple L ((FST (SND kk)) b).w
     ((FST (SND kk)) b).N ((FST (SND kk)) b).Is
     (((FST (SND kk)) b).Phi rho) (CL_SetTheory_NestKit_Good L kk P b)` >>
  `CL_SetTheory_InTupleSpace L ((FST (SND kk)) b).w ((FST (SND kk)) b).N
      ((FST (SND kk)) b).Is S0` by
    (unabbrev_all_tac >> simp [CL_SetTheory_sepTuple_mem]) >>
  `!c' t' y. L.Mem t' (((FST (SND kk)) b).Is c') ==>
      L.Mem y (CL_SetTheory_app L (S0 c') t') ==>
      CL_SetTheory_NestKit_Good L kk P b c' t' y` by
    (unabbrev_all_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
     drule_all CL_SetTheory_mem_app_sepTuple_imp >> simp []) >>
  `CL_SetTheory_TupleLe L ((FST (SND kk)) b).N ((FST (SND kk)) b).Is
      S0 (CL_SetTheory_NestKit_KT L kk b)` by
    (fs [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def,
         CL_SetTheory_NestKit_Good_def] >> metis_tac []) >>
  `((FST (SND kk)) b).Fits ((FST (SND (SND kk))) b)
     (CL_SetTheory_NestKit_KT L kk b) t c j fs` by
    (qpat_x_assum `CL_SetTheory_NestKit L _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_SetTheory_NestKit_def]) >>
     qpat_x_assum `!b. _ ==> !G. _ ==> !rho. _ ==> !Y. _ ==> _ ==> _`
       (qspec_then `b` mp_tac) >> simp [] >>
     disch_then (qspec_then `G` mp_tac) >> impl_tac
     >- (fs [CL_SetTheory_NestKit_Good_def, CL_SetTheory_NestKit_KT_def]) >>
     disch_then (qspec_then `rho` mp_tac) >> simp [] >>
     disch_then (qspec_then `S0` mp_tac) >>
     fs [CL_SetTheory_NestKit_KT_def] >> metis_tac []) >>
  `CL_SetTheory_SClause_OkAt L ((FST (SND kk)) b) ((FST (SND (SND kk))) b)` by
     (irule CL_SetTheory_NestKit_okT >> metis_tac []) >>
  `L.Mem (((FST (SND kk)) b).inj c j fs)
      (CL_SetTheory_app L (CL_SetTheory_NestKit_KT L kk b c) t)` by
    (fs [CL_SetTheory_NestKit_KT_def] >> metis_tac [CL_SetTheory_SClause_OkAt_inj_mem]) >>
  simp [CL_SetTheory_NestKit_Good_def] >>
  qpat_x_assum `!u. L.Mem u (CL_SetTheory_NestKit_U L kk) ==> _`
      (fn th => irule th) >>
  reverse conj_tac >- metis_tac [CL_SetTheory_NestKit_nenc_mem_U] >>
  qexists_tac `<|cls := b; c := c; t := t; j := j; fs := fs|>` >>
  simp [CL_SetTheory_NestKit_Dec_def] >> rpt strip_tac >>
  qpat_x_assum `CL_SetTheory_NestKit L _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_SetTheory_NestKit_def]) >>
  qpat_x_assum `!b. _ ==> !G rho. _ ==> !Y. _ ==> _`
    (qspec_then `b` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`G`,`rho`] mp_tac) >> simp [] >>
  disch_then (qspec_then `S0` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`c`,`t`,`j`,`fs`] mp_tac) >> simp [] >>
  disch_then (qspec_then `j'` mp_tac) >>
  simp [] >> rpt strip_tac >>
  gvs [CL_SetTheory_NestKit_Good_def] >>
  FIRST
    [ qpat_assum `L.Mem y (CL_SetTheory_app L (S0 c') t')` (K ALL_TAC) >>
      qpat_assum `!c' t' y. _ ==> L.Mem y (CL_SetTheory_app L (S0 c') t') ==> _`
        (qspecl_then [`c'`,`t'`,`y`] mp_tac) >> fs [],
      qpat_assum `G b' c' t' y` (K ALL_TAC) >>
      qpat_assum `!b' c t y. G b' c t y ==> _`
        (qspecl_then [`b'`,`c'`,`t'`,`y`] mp_tac) >> fs [],
      qpat_assum `!b'. _ ==> FST (SND (SND (SND kk))) b < FST (SND (SND (SND kk))) b' ==> !G. _`
        (qspec_then `b'` mp_tac) >> simp [] >>
      disch_then (qspec_then `CL_SetTheory_addOwn L G b
        ((FST (SND kk)) b).N ((FST (SND kk)) b).Is S0` mp_tac) >>
      impl_tac >- (simp [CL_SetTheory_addOwn_def] >> metis_tac []) >>
      disch_then (qspec_then `rho'` mp_tac) >> simp [] >>
      disch_then (qspec_then `c'` mp_tac) >> simp [] >>
      disch_then (qspec_then `t'` mp_tac) >> simp [] >>
      disch_then (qspec_then `y` mp_tac) >> simp [] ]
QED

Theorem nest_measure_ind:
  !m (Q:'a -> bool).
    (!x. (!y. m y < m x ==> Q y) ==> Q x) ==> !x. Q x
Proof
  MATCH_ACCEPT_TAC (GEN_ALL (REWRITE_RULE [prim_recTheory.measure_thm]
    (MATCH_MP WF_INDUCTION_THM (SPEC_ALL prim_recTheory.WF_measure))))
QED


fun nest_context th ttac =
  qpat_assum `CL_SetTheory L` (fn hL =>
    qspec_then `kk` (fn t =>
      qpat_assum `CL_SetTheory_NestKit L _ _ _ _ _ _ _` (fn hK =>
        qspec_then `P` (fn t' =>
          qpat_assum `!u. L.Mem u (CL_SetTheory_NestKit_U L kk) ==> _`
            (fn hp => ttac (MATCH_MP t' hp))) (MATCH_MP t hK)))
      (MATCH_MP th hL));

(* Lean: ConLeche.SetTheory.NestKit.claim  SetModel_NestRec.lean:317 *)
Theorem CL_SetTheory_NestKit_claim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)).
       CL_SetTheory_NestKit L (FST K) (FST (SND K)) (FST (SND (SND K))) (FST (SND (SND (SND K)))) (FST (SND (SND (SND (SND K))))) (FST (SND (SND (SND (SND (SND K)))))) (SND (SND (SND (SND (SND (SND K)))))) ==>
       (!(P:'V -> bool).
          (!(u:'V).
          L.Mem u (CL_SetTheory_NestKit_U L K) ==>
          (?(d:'V CL_SetTheory_NDec).
             CL_SetTheory_NestKit_Dec L K u d /\ (!(j:'V). L.Mem j ((SND (SND (SND (SND (SND (SND K)))))) d) ==> P j)) ==>
          P u) ==>
          (!(b:num).
             b < FST K ==>
             (!(G:num -> num -> 'V -> 'V -> bool).
             (!(b':num) (c:num) (t:'V) (y:'V). G b' c t y ==> CL_SetTheory_NestKit_Good L K P b' c t y) ==>
             (!(rho:'FF).
                (FST (SND (SND (SND (SND (SND K)))))) b G rho ==>
                (!(c:num).
                   c < ((FST (SND K)) b).N ==>
                   (!(t:'V).
                      L.Mem t (((FST (SND K)) b).Is c) ==>
                      (!(y:'V).
                         L.Mem y (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L ((FST (SND K)) b) rho c) t) ==>
                         CL_SetTheory_NestKit_Good L K P b c t y))))))))
Proof
  gen_tac >> strip_tac >> qx_gen_tac `kk` >> strip_tac >> gen_tac >> strip_tac >>
  qspec_then
    `\b. FST (SND (SND (SND (SND kk)))) - FST (SND (SND (SND kk))) b`
    ho_match_mp_tac nest_measure_ind >> simp [] >>
  qx_gen_tac `b` >> strip_tac >> strip_tac >>
  nest_context CL_SetTheory_NestKit_claim_step
    (qspec_then `b` (fn th =>
       qpat_assum `b < FST kk` (fn hb => match_mp_tac (MATCH_MP th hb)))) >>
  rpt strip_tac >>
  `FST (SND (SND (SND kk))) b' < FST (SND (SND (SND (SND kk))))` by
    (fs [CL_SetTheory_NestKit_def] >> metis_tac []) >>
  qpat_assum `!y. _ ==> y < FST kk ==> _` (qspec_then `b'` mp_tac) >>
  impl_tac >- intLib.ARITH_TAC >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.NestKit.top_good  SetModel_NestRec.lean:342 *)
Theorem CL_SetTheory_NestKit_top_good:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)).
       CL_SetTheory_NestKit L (FST K) (FST (SND K)) (FST (SND (SND K))) (FST (SND (SND (SND K)))) (FST (SND (SND (SND (SND K))))) (FST (SND (SND (SND (SND (SND K)))))) (SND (SND (SND (SND (SND (SND K)))))) ==>
       (!(P:'V -> bool).
          (!(u:'V).
          L.Mem u (CL_SetTheory_NestKit_U L K) ==>
          (?(d:'V CL_SetTheory_NDec).
             CL_SetTheory_NestKit_Dec L K u d /\ (!(j:'V). L.Mem j ((SND (SND (SND (SND (SND (SND K)))))) d) ==> P j)) ==>
          P u) ==>
          (!(b:num).
             b < FST K ==>
             (!(c:num).
                c < ((FST (SND K)) b).N ==>
                (!(t:'V).
                   L.Mem t (((FST (SND K)) b).Is c) ==>
                   (!(y:'V).
                      L.Mem y (CL_SetTheory_app L (CL_SetTheory_NestKit_KT L K b c) t) ==>
                      CL_SetTheory_NestKit_Good L K P b c t y))))))
Proof
  gen_tac >> strip_tac >> qx_gen_tac `kk` >> strip_tac >> gen_tac >> strip_tac >>
  qspec_then `FST (SND (SND (SND kk)))` ho_match_mp_tac nest_measure_ind >>
  qx_gen_tac `b` >>
  strip_tac >> disch_tac >> qx_gen_tac `c` >> disch_tac >>
  qx_gen_tac `t` >> disch_tac >>
  nest_context CL_SetTheory_NestKit_claim (qspec_then `b` mp_tac) >> simp [] >>
  disch_then (qspec_then `\b' c t y. b' < FST kk /\
     FST (SND (SND (SND kk))) b' < FST (SND (SND (SND kk))) b /\
     c < ((FST (SND kk)) b').N /\ L.Mem t (((FST (SND kk)) b').Is c) /\
     L.Mem y (CL_SetTheory_app L (CL_SetTheory_NestKit_KT L kk b' c) t)` mp_tac) >>
  BETA_TAC >> impl_tac >- metis_tac [] >>
  disch_then (qspec_then `(FST (SND (SND kk))) b` mp_tac) >>
  impl_tac
  >- (qpat_x_assum `CL_SetTheory_NestKit L _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [CL_SetTheory_NestKit_def]) >>
      qpat_x_assum `!b. _ ==> (?c. _) ==> !G. _` (qspec_then `b` mp_tac) >> simp [] >>
      impl_tac >- metis_tac [] >>
      disch_then match_mp_tac >> simp [CL_SetTheory_NestKit_KT_def]) >>
  disch_then (qspec_then `c` mp_tac) >> simp [] >>
  disch_then (qspec_then `t` mp_tac) >> simp [CL_SetTheory_NestKit_KT_def]
QED

(* Lean: ConLeche.SetTheory.NestKit.ind  SetModel_NestRec.lean:368 *)
Theorem CL_SetTheory_NestKit_ind:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(K:num # (num -> ('FF,'V) CL_SetTheory_SClause) # (num -> 'FF) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> 'FF -> bool) # ('V CL_SetTheory_NDec -> 'V)).
       CL_SetTheory_NestKit L (FST K) (FST (SND K)) (FST (SND (SND K))) (FST (SND (SND (SND K)))) (FST (SND (SND (SND (SND K))))) (FST (SND (SND (SND (SND (SND K)))))) (SND (SND (SND (SND (SND (SND K)))))) ==>
       (!(P:'V -> bool).
          (!(u:'V).
          L.Mem u (CL_SetTheory_NestKit_U L K) ==>
          (?(d:'V CL_SetTheory_NDec).
             CL_SetTheory_NestKit_Dec L K u d /\ (!(j:'V). L.Mem j ((SND (SND (SND (SND (SND (SND K)))))) d) ==> P j)) ==>
          P u) ==>
          (!(u:'V). L.Mem u (CL_SetTheory_NestKit_U L K) ==> P u)))
Proof
  gen_tac >> strip_tac >> qx_gen_tac `kk` >> strip_tac >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  nest_context CL_SetTheory_NestKit_top_good mp_tac >>
  drule_all CL_SetTheory_NestKit_mem_U >>
  simp [CL_SetTheory_NestKit_Good_def] >> metis_tac []
QED
