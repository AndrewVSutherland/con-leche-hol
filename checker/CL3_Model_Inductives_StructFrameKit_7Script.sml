Theory CL3_Model_Inductives_StructFrameKit_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Model_OpenedCtx_1 CLT_Term_Syntax CL_Semantics_Sat_1 CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Model_Currency CLT_Verify_Shift CLT_Verify_Denote
  CLT_Verify_InferLeaves CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem pf_drop_step[local]:
  LENGTH xs = k ==> i < k ==>
  DROP (k - SUC i) xs =
    CL_List_getD xs (k - 1 - i) d :: DROP (k - i) xs
Proof
  rpt strip_tac >> gvs [] >>
  `LENGTH xs - SUC i = LENGTH xs - 1 - i` by intLib.ARITH_TAC >>
  `LENGTH xs - 1 - i < LENGTH xs` by intLib.ARITH_TAC >>
  `SUC (LENGTH xs - 1 - i) = LENGTH xs - i` by intLib.ARITH_TAC >>
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  qspecl_then [`LENGTH xs - 1 - i`,`xs`] mp_tac DROP_CONS_EL >> simp []
QED

Theorem pf_sat_cons[local]:
  CL_SetTheory L ==>
  (CL_Semantics_Sat L (A::G) rho <=>
   L.Mem (rho 0) (CL_Semantics_interp L (\j. rho (j + 1)) A) /\
   CL_Semantics_Sat L G (\j. rho (j + 1)))
Proof
  disch_tac >> eq_tac
  >- (disch_tac >> drule_all CL_Model_Sat_cons_inv >> simp []) >>
  strip_tac >>
  qspecl_then [`L`,`G`,`A`,`\j. rho (j + 1)`,`rho 0`] mp_tac CL_Semantics_Sat_cons >>
  simp [CL_Model_cons_eta]
QED

Theorem pf_row[local]:
  !L env m phi FF kt tty tfvs trest Gt Rt kc cty cfvs crest Gc Rc i.
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_ClaimsAt L env m phi FF ==>
  CL_Model_Opened L env m phi kt tty tfvs trest Gt Rt ==>
  CL_Model_Opened L env m phi kc cty cfvs crest Gc Rc ==>
  i < kt ==> i < kc ==>
  (?(a:CL_Expr) (b:CL_Expr).
      oEL i cfvs = SOME a /\ oEL i tfvs = SOME b /\
      CL_isDefEqCore CL_CheckMode_verified F env FF i (CL_Expr_fvarTypeD a)
        (CL_Expr_fvarTypeD b) = CL_Except_ok T) ==>
  (!rho. CL_Semantics_Sat L (DROP (kc - i) Gc) rho ==>
         CL_Semantics_Sat L (DROP (kt - i) Gt) rho) ==>
  (!p A1 A2. oEL p (DROP (kt - i) Gt) = SOME A1 ==>
             oEL p (DROP (kc - i) Gc) = SOME A2 ==>
             !rho. CL_Semantics_Sat L (DROP (kc - i) Gc) rho ==>
             CL_Semantics_interp L (\j. rho (j + p + 1)) A1 =
             CL_Semantics_interp L (\j. rho (j + p + 1)) A2) ==>
  !rho. CL_Semantics_Sat L (DROP (kc - i) Gc) rho ==>
    CL_Semantics_interp L rho (CL_List_getD Gc (kc - 1 - i) CL_Term_instInhabitedTerm) =
    CL_Semantics_interp L rho (CL_List_getD Gt (kt - 1 - i) CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >>
  rpt (qpat_x_assum `CL_Model_Opened _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [CL_Model_Opened_def])) >>
  rpt (qpat_x_assum `!j x. oEL j _ = SOME x ==> _` (qspecl_then [`i`] assume_tac)) >>
  rpt (qpat_x_assum `!j. j < _ ==> _` (qspec_then `i` assume_tac)) >>
  rpt (qpat_x_assum `!j. j <= _ ==> _` (qspec_then `i` assume_tac)) >>
  `i <= kt /\ i <= kc` by intLib.ARITH_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  `CL_Model_CtxOk L env m phi i (DROP (kc - i) Gc) (CL_Expr_fvarTypeD a) /\
   CL_Model_CtxOk L env m phi i (DROP (kt - i) Gt) (CL_Expr_fvarTypeD b)` by metis_tac [] >>
  `CL_Model_CtxOk L env m phi i (DROP (kc - i) Gc) (CL_Expr_fvarTypeD b)` by
    (`LENGTH (DROP (kc - i) Gc) = i` by (simp [] >> intLib.ARITH_TAC) >>
     qspecl_then [`L`] mp_tac CL_Model_CtxOk_transfer >> (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspecl_then [`env`,`m`] mp_tac) >> (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspecl_then [`phi`,`i`,`DROP (kt - i) Gt`,`DROP (kc - i) Gc`,
                              `CL_Expr_fvarTypeD b`] mp_tac) >> simp []) >>
  qspecl_then [`L`] mp_tac CL_Model_ClaimsAt_defEqRow >> (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then [`env`,`phi`,`m`] mp_tac) >> (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspec_then `FF` mp_tac) >> (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then [`i`,`CL_Expr_fvarTypeD a`,`CL_Expr_fvarTypeD b`,`DROP (kc - i) Gc`,
       `CL_List_getD Gc (kc - 1 - i) CL_Term_instInhabitedTerm`,
       `CL_List_getD Gt (kt - 1 - i) CL_Term_instInhabitedTerm`] mp_tac) >>
  simp [] >> metis_tac []
QED

(* Extending matching frames preserves both satisfaction and entry agreement. *)
Theorem pf_push[local]:
  CL_SetTheory L ==>
  (!rho. CL_Semantics_Sat L Gc rho <=> CL_Semantics_Sat L Gt rho) ==>
  (!rho. CL_Semantics_Sat L Gc rho ==>
         CL_Semantics_interp L rho Ac = CL_Semantics_interp L rho At) ==>
  (!p A1 A2. oEL p Gt = SOME A1 ==> oEL p Gc = SOME A2 ==>
    !rho. CL_Semantics_Sat L Gc rho ==>
          CL_Semantics_interp L (\j. rho (j + p + 1)) A1 =
          CL_Semantics_interp L (\j. rho (j + p + 1)) A2) ==>
  (!rho. CL_Semantics_Sat L (Ac::Gc) rho <=> CL_Semantics_Sat L (At::Gt) rho) /\
  (!p A1 A2. oEL p (At::Gt) = SOME A1 ==> oEL p (Ac::Gc) = SOME A2 ==>
    !rho. CL_Semantics_Sat L (Ac::Gc) rho ==>
          CL_Semantics_interp L (\j. rho (j + p + 1)) A1 =
          CL_Semantics_interp L (\j. rho (j + p + 1)) A2)
Proof
  rpt disch_tac >> conj_tac
  >- (gen_tac >>
      qpat_x_assum `CL_SetTheory L` (fn th => PURE_REWRITE_TAC [MATCH_MP pf_sat_cons th]) >>
      qpat_x_assum `!rho. CL_Semantics_Sat L Gc rho <=> _`
        (qspec_then `\j. rho (j + 1)` mp_tac) >>
      qpat_x_assum `!rho. CL_Semantics_Sat L Gc rho ==> _`
        (qspec_then `\j. rho (j + 1)` mp_tac) >>
      rpt (pop_assum kall_tac) >>
      Cases_on `CL_Semantics_Sat L Gc (\j. rho (j + 1))` >> simp []) >>
  gen_tac >> Cases_on `p` >> SIMP_TAC (srw_ss()) [oEL_def] >> rpt strip_tac >>
  qpat_x_assum `CL_Semantics_Sat L (Ac::Gc) rho` (fn hs =>
    qpat_x_assum `CL_SetTheory L` (fn ht =>
      strip_assume_tac (MATCH_MP (MATCH_MP CL_Model_Sat_cons_inv ht) hs)))
  >- (qpat_x_assum `!rho. CL_Semantics_Sat L Gc rho ==> _`
        (qspec_then `\j. rho (j + 1)` mp_tac) >>
      fs []) >>
  rename1 `oEL p Gt = SOME A1` >>
  qpat_x_assum `!p A1 A2. _` (qspecl_then [`p`,`A1`,`A2`] mp_tac) >>
  (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspec_then `\j. rho (j + 1)` mp_tac) >>
  (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  SIMP_TAC (srw_ss()) [ADD1, ADD_ASSOC]
QED

(* Induct on the number of parameters already pushed onto the frames. *)
Theorem pf_ind[local]:
  !L Gt Gc nP nF.
  CL_SetTheory L ==> LENGTH Gt = nP ==> LENGTH Gc = nP + nF ==>
  (!j. j < nP ==> (!rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gc) rho <=>
         CL_Semantics_Sat L (DROP (nP - j) Gt) rho) ==> (!p A1 A2. oEL p (DROP (nP - j) Gt) = SOME A1 ==>
             oEL p (DROP (nP + nF - j) Gc) = SOME A2 ==>
             !rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gc) rho ==>
             CL_Semantics_interp L (\k. rho (k + p + 1)) A1 =
             CL_Semantics_interp L (\k. rho (k + p + 1)) A2) ==> (!rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gc) rho ==>
    CL_Semantics_interp L rho (CL_List_getD Gc (nP + nF - 1 - j) CL_Term_instInhabitedTerm) =
    CL_Semantics_interp L rho (CL_List_getD Gt (nP - 1 - j) CL_Term_instInhabitedTerm))) ==>
  !i. i <= nP ==> (!rho. CL_Semantics_Sat L (DROP (nP + nF - i) Gc) rho <=>
         CL_Semantics_Sat L (DROP (nP - i) Gt) rho) /\ (i < nP ==> (!rho. CL_Semantics_Sat L (DROP (nP + nF - i) Gc) rho ==>
    CL_Semantics_interp L rho (CL_List_getD Gc (nP + nF - 1 - i) CL_Term_instInhabitedTerm) =
    CL_Semantics_interp L rho (CL_List_getD Gt (nP - 1 - i) CL_Term_instInhabitedTerm)))
Proof
  rpt gen_tac >> rpt disch_tac >>
  `!j. j <= nP ==> ((!rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gc) rho <=>
         CL_Semantics_Sat L (DROP (nP - j) Gt) rho) /\ (!p A1 A2. oEL p (DROP (nP - j) Gt) = SOME A1 ==>
             oEL p (DROP (nP + nF - j) Gc) = SOME A2 ==>
             !rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gc) rho ==>
             CL_Semantics_interp L (\k. rho (k + p + 1)) A1 =
             CL_Semantics_interp L (\k. rho (k + p + 1)) A2)) /\ (j < nP ==> (!rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gc) rho ==>
    CL_Semantics_interp L rho (CL_List_getD Gc (nP + nF - 1 - j) CL_Term_instInhabitedTerm) =
    CL_Semantics_interp L rho (CL_List_getD Gt (nP - 1 - j) CL_Term_instInhabitedTerm)))` by
    (Induct_on `j` >> disch_tac
     >- (conj_asm1_tac
         >- (`DROP nP Gt = []` by simp [DROP_EQ_NIL] >>
             `DROP (nP + nF) Gc = []` by simp [DROP_EQ_NIL] >>
             asm_rewrite_tac [SUB_0,oEL_def] >> simp []) >>
         disch_tac >> qpat_x_assum `!k. k < nP ==> _` (qspec_then `0` mp_tac) >> simp []) >>
     `j <= nP` by intLib.ARITH_TAC >> `j < nP` by intLib.ARITH_TAC >>
     qpat_x_assum `j <= nP ==> _` (fn th => mp_tac th >> (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >> strip_tac) >>
     qpat_x_assum `j < nP ==> _` (fn th => mp_tac th >> (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >> disch_tac) >>
     conj_asm1_tac
     >- (`DROP (nP + nF - SUC j) Gc =
            CL_List_getD Gc (nP + nF - 1 - j) CL_Term_instInhabitedTerm :: DROP (nP + nF - j) Gc` by
           (irule pf_drop_step >> simp [] >> intLib.ARITH_TAC) >>
         `DROP (nP - SUC j) Gt =
            CL_List_getD Gt (nP - 1 - j) CL_Term_instInhabitedTerm :: DROP (nP - j) Gt` by
           (irule pf_drop_step >> simp []) >>
         qpat_x_assum `DROP _ Gc = _` (fn th => PURE_REWRITE_TAC [th]) >>
         qpat_x_assum `DROP _ Gt = _` (fn th => PURE_REWRITE_TAC [th]) >>
         irule pf_push >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_tac >> qpat_x_assum `!k. k < nP ==> _` (qspec_then `SUC j` mp_tac) >> simp []) >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!j. j <= nP ==> _` (qspec_then `i` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.paramFrames  Model_Inductives_StructFrameKit.lean:1085 *)
Theorem CL_Model_paramFrames:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(FF:num).
          CL_Model_ClaimsAt L env m phi FF ==>
          (!(nP:num) (nF:num) (tty:CL_Expr) (cty:CL_Expr) (tfvs:CL_Expr list) (cfvs:CL_Expr list) (trest:CL_Expr) (crest:CL_Expr) (Gammat:CL_Term_Term list) (Gammac:CL_Term_Term list) (Rt:CL_Term_Term) (Rc:CL_Term_Term).
             CL_Model_Opened L env m phi nP tty tfvs trest Gammat Rt ==>
             CL_Model_Opened L env m phi (nP + nF) cty cfvs crest Gammac Rc ==>
             (!(i:num).
                i < nP ==>
                (?(a:CL_Expr) (b:CL_Expr).
                   oEL i cfvs = SOME a /\
                   oEL i tfvs = SOME b /\
                   CL_isDefEqCore CL_CheckMode_verified F env FF i (CL_Expr_fvarTypeD a)
                     (CL_Expr_fvarTypeD b) =
                     CL_Except_ok T)) ==>
             (!(i:num).
                i <= nP ==>
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (DROP (nP + nF - i) Gammac) rho <=>
                     CL_Semantics_Sat L (DROP (nP - i) Gammat) rho) /\
                (i < nP ==>
                 (!(rho:num -> 'V).
                    CL_Semantics_Sat L (DROP (nP + nF - i) Gammac) rho ==>
                    CL_Semantics_interp L rho
                      (CL_List_getD Gammac (nP + nF - 1 - i) CL_Term_instInhabitedTerm) =
                      CL_Semantics_interp L rho (CL_List_getD Gammat (nP - 1 - i) CL_Term_instInhabitedTerm)))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `LENGTH Gammat = nP /\ LENGTH Gammac = nP + nF` by fs [CL_Model_Opened_def] >>
  `!j. j < nP ==>
    (!rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gammac) rho <=>
           CL_Semantics_Sat L (DROP (nP - j) Gammat) rho) ==>
    (!p A1 A2. oEL p (DROP (nP - j) Gammat) = SOME A1 ==>
               oEL p (DROP (nP + nF - j) Gammac) = SOME A2 ==>
               !rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gammac) rho ==>
                 CL_Semantics_interp L (\k. rho (k + p + 1)) A1 =
                 CL_Semantics_interp L (\k. rho (k + p + 1)) A2) ==>
    !rho. CL_Semantics_Sat L (DROP (nP + nF - j) Gammac) rho ==>
      CL_Semantics_interp L rho (CL_List_getD Gammac (nP + nF - 1 - j) CL_Term_instInhabitedTerm) =
      CL_Semantics_interp L rho (CL_List_getD Gammat (nP - 1 - j) CL_Term_instInhabitedTerm)` by
    (gen_tac >> rpt disch_tac >>
     `j < nP + nF` by intLib.ARITH_TAC >>
     qspecl_then [`L`,`env`,`m`,`phi`,`FF`,`nP`,`tty`,`tfvs`,`trest`,`Gammat`,`Rt`,
       `nP + nF`,`cty`,`cfvs`,`crest`,`Gammac`,`Rc`,`j`] mp_tac pf_row >>
     qpat_x_assum `!k. k < nP ==> ?a b. _` (qspec_then `j` mp_tac) >>
     simp []) >>
  qspecl_then [`L`,`Gammat`,`Gammac`,`nP`,`nF`] mp_tac pf_ind >> simp []
QED
