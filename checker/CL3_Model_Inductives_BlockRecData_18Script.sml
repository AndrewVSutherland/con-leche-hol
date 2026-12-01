Theory CL3_Model_Inductives_BlockRecData_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_StructParts CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape
  CLT_SetTheory_Derive_Pt CLT_Verify_Denote_VClosed CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT3_Kernel_Env CLT_Kernel_Level CLT_Model_Env_Laws CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Kernel_Basis_Names CLT_Verify_Denote CLT_Semantics_Tower_TowerKit CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4 CL3_Model_Inductives_BlockRecAssembly_5
  CL3_Model_Inductives_BlockRecAssembly_6 CL3_Model_Inductives_BlockRecAssembly_7
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7
  CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_DeclBlock_1 CL3_Model_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlock_3
  CL3_Model_Inductives_DeclBlock_4 CL3_Model_Inductives_DeclBlock_5 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun has_const nm t = can (find_term (fn x => is_const x andalso #Name (dest_thy_const x) = nm)) t;
fun prove_ante asl a =
  TAC_PROOF ((asl, a), BETA_TAC >> rpt conj_tac >>
    (FIRST (map (fn h => ACCEPT_TAC (ASSUME h)) asl) ORELSE simp[]));
fun useA ((asl,c):goal) specs th =
  let val ctx = free_varsl (c::asl)
      fun go sp th =
        let val th = BETA_RULE th val tm = concl th in
          if is_imp tm andalso not (is_neg tm) andalso
             can (prove_ante asl) (fst (dest_imp tm))
          then go sp (MP th (prove_ante asl (fst (dest_imp tm))))
          else if is_forall tm andalso not (null sp)
          then go (tl sp) (SPEC (Parse.parse_in_context ctx (hd sp)) th)
          else th end
  in go specs th end;
fun useH nm specs = W (fn g => first_assum (fn th =>
  if has_const nm (concl th) andalso is_forall (concl th)
  then strip_assume_tac (useA g specs th) else NO_TAC));
val atimp = GEN_ALL (#1 (EQ_IMP_RULE (SPEC_ALL CL_Model_AtStreamRules_def)));

(* Lean: ConLeche.Model.blockRecStaged_dataR  Model_Inductives_BlockRecData.lean:1945 *)
Theorem CL_Model_blockRecStaged_dataR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
      (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (nCt:num -> num) (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list) (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(rc:CL_RecShape). MEM rc p.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames) ==>
       ALL_DISTINCT
         (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name) rs) ==>
       (!(fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire).
          CL_RecRulesShape R rs fireOf ==>
          CL_Model_NestedFiresOk envC p rs fireOf ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==>
             (!(ctor:CL_ConstantVal # num).
                MEM ctor (SND (SND (SND r))) ==>
                (?cvj cnP cnF iT.
                   CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)))) ==>
          (!(psi:CL_Name -> num) (e:CL_Term_Term).
             MEM e (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi) ==> CL_Term_Term_bvarsBelow (LENGTH rs) e) ==>
          (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL i rs = SOME r ==>
             (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
                s psi1 = s psi2 /\
                CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi1 =
                CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi2)) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_BlockRecPre L (s psi) (LENGTH rs) (CL_Model_blockRecTyAV (FST mpC) envC rs psi)
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi)
               rho) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j rs = SOME r ==> LENGTH (SND (SND (SND r))) <= nCt j) ==>
          (!(psi:CL_Name -> num) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j rs = SOME r ==> LENGTH (pdoms0 psi j) = CL_BlockShape_rulePrefixAt p j) ==>
          (!(ctorTy:num -> num -> (CL_Name -> num) -> CL_Term_Term) (nPc:num -> num).
             (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j rs = SOME r ==>
                (!(i:num) (ctor:CL_ConstantVal # num).
                   oEL i (SND (SND (SND r))) = SOME ctor ==>
                   (?iT.
                      CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) (nPc j) (SND ctor) iT) /\
                      CL_Verify_ConstsBound envC (FST ctor).type /\
                      (!(psi:CL_Name -> num).
                         CL_Verify_denote (FST mpC) envC psi 0 (FST ctor).type = SOME (ctorTy j i psi))))) ==>
             (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j rs = SOME r ==>
                (!(i:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
                   oEL i (SND (SND (SND r))) = SOME ctor ==>
                   oEL i (FST (SND r)) = SOME rhs ==>
                   (!(acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (Ra:CL_Term_Term).
                      CL_Verify_denote acv (CL_consBlockRecsR R p 0 rs envC) psi 0 rhs = SOME Ra ==>
                      (?lds A.
                         Ra = CL_Semantics_mkLamsAV lds A /\
                         LENGTH lds = CL_BlockShape_rulePrefixAt p j + SND ctor)))) ==>
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (x1:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_RecRulePinsOk L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r)
                    (CL_BlockShape_rulePrefixAt p j) rl) ==>
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (x1:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_RecRuleKWit L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name (FST r)
                    (CL_BlockShape_majorIdxAt p j) (CL_BlockShape_rulePrefixAt p j) (FST (R j r)) rl /\
                  CL_Model_RecRuleExtraNK L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name (FST r)
                    (CL_BlockShape_majorIdxAt p j) (CL_BlockShape_rulePrefixAt p j) (FST (R j r)) rl) ==>
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (x1:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_RecRuleFit L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r)
                    (CL_BlockShape_majorIdxAt p j) (CL_BlockShape_rulePrefixAt p j) rl) ==>
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (i:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr) (rl:CL_RecRule).
                  CL_Model_BlockRuleDataB L envC mpC p (nPc j) (CL_consBlockRecsR R p 0 rs envC) rs s nCt
                    pdoms0 fdoms0 es0 ihs mk0 Rb0 (ctorTy j i) phi j i r ctor rl rhs) ==>
             (!(j:num).
                j < LENGTH rs ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V).
                   CL_Level_eval psi (CL_structElimLevel p.elim p.large) = 0 ==>
                   L.Mem (CL_Semantics_interp L rho (CL_Model_blockRecTyAV (FST mpC) envC rs psi j))
                     (CL_SetTheory_univZero L))) ==>
             (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j rs = SOME r ==>
                (!(i:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
                   oEL i (SND (SND (SND r))) = SOME ctor ==>
                   oEL i (FST (SND r)) = SOME rhs ==>
                   (!(psi:CL_Name -> num) (Ra:CL_Term_Term).
                      CL_Verify_denote
                        (CL_Model_blockRecAcv (FST mpC) envC rs s (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0))
                        (CL_consBlockRecsR R p 0 rs envC) psi 0 rhs = SOME Ra ==>
                      CL_Level_eval psi (CL_structElimLevel p.elim p.large) = 0 ==>
                      (!(rho:num -> 'V). CL_Semantics_interp L rho Ra = CL_SetTheory_pt L)))) ==>
             CL_Model_BlockRecStagedAt L envC (CL_consBlockRecsR R p 0 rs envC) mpC)))
Proof
  rpt strip_tac >>
  `CL_Model_BlockRecLeafOk L envC (FST mpC) rs s (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0)`
    by (W (fn g => ACCEPT_TAC (useA g [`envC`,`p`,`rs`,`FF`,`s`,`CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0`,`mpC`]
           (UNDISCH (Q.SPEC `L` CL_Model_blockRecLeafOk_of))))) >>
  W (fn g => mp_tac (useA g [`envC`,`mpC`,`p`,`rs`,`FF`,`s`,`CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0`,`R`,`fireOf`]
           (UNDISCH (Q.SPEC `L` CL_Model_blockRecStaged_runR)))) >>
  disch_then match_mp_tac >>
  W (fn g => mp_tac (useA g [`R`,`envC`,`p`,`rs`,`s`,`nCt`,`pdoms0`,`fdoms0`,`es0`,`ihs`,`mk0`,`Rb0`,`mpC`,`FF`,`fireOf`]
           (UNDISCH (Q.SPEC `L` CL_Model_blockRecHnew_of)))) >>
  disch_then match_mp_tac >>
  simp_tac bool_ss [CL_Model_AtStreamRules_def] >> rpt strip_tac >>
  rename1 `oEL i (SND (SND (SND r))) = SOME ctor` >> rename1 `oEL i (FST (SND r)) = SOME rhs` >>
  useH "CL_Verify_ConstsBound" [`j`,`r`,`i`,`ctor`] >>
  `j < LENGTH rs` by (qpat_x_assum `oEL j rs = SOME r` mp_tac >> simp[oEL_EQ_EL]) >>
  `!psi. LENGTH (pdoms0 psi j) = CL_BlockShape_rulePrefixAt p j`
    by (gen_tac >> useH "CL_BlockShape_rulePrefixAt" [`psi`,`j`,`r`]) >>
  useH "CL_Semantics_mkLamsAV" [`j`,`r`,`i`,`ctor`,`rhs`] >>
  useH "CL_SetTheory_univZero" [`j`] >>
  useH "CL_SetTheory_pt" [`j`,`r`,`i`,`ctor`,`rhs`] >>
  W (fn g => first_assum (fn th =>
     if has_const "CL_Model_BlockRuleDataB" (concl th) andalso has_const "CL_Model_AtStreamRules" (concl th)
     then strip_assume_tac (useA g [`CL_Model_blockRecAcv (FST mpC) envC rs s (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0)`,`phi`,`j`,`r`,`i`,`ctor`,`rhs`] (MATCH_MP atimp th)) else NO_TAC)) >>
  W (fn g => ACCEPT_TAC (useA g [`R`,`iT`,`envC`,`mpC`,`p`,`rs`,`FF`,`s`,`nCt`,`pdoms0`,`fdoms0`,`es0`,`ihs`,`mk0`,`Rb0`,
       `CL_Model_blockRecAcv (FST mpC) envC rs s (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0)`,`phi`,`j`,`i`,`r`,`rhs`,`ctor`,
       `(<| ctor := (FST ctor).name ; nfields := SND ctor ; fire := fireOf j r ; rhs := rhs |> : CL_RecRule)`,
       `nPc j`,`ctorTy j i`]
     (UNDISCH (Q.SPEC `L` CL_Model_blockRuleRhsOk_base))))
QED
