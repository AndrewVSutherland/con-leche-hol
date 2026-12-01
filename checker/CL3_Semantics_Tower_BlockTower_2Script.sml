Theory CL3_Semantics_Tower_BlockTower_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_Value CLT_SetModel_Ops CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt
  CL_SetModel_Ops_3 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CLT_Term_Const CL_SetTheory_Derive_TypeU_1 CLT_Semantics_WellDenoted
  CL_Semantics_WellDenoted_1 CL_SetModel_Ops_1 CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CL_SetModel_Ops_2
  CLT_SetTheory_Derive_TypeU CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_Semantics_BasisType_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3
  CL3_Semantics_Tower_BlockTower_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockTower_chain4[local]:
  !L f a b c d.
    CL_SetModel_AppliesTo L f a /\
    CL_SetModel_AppliesTo L (CL_SetTheory_app L f a) b /\
    CL_SetModel_AppliesTo L (CL_SetTheory_app L (CL_SetTheory_app L f a) b) c /\
    CL_SetModel_AppliesTo L
      (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L f a) b) c) d ==>
    CL_Semantics_AppChainOk L f [a; b; c; d]
Proof
  rw [CL_Semantics_AppChainOk_def] >>
  `l = 0 \/ l = 1 \/ l = 2 \/ l = 3` by decide_tac >>
  gvs [TAKE_def, CL_List_getD_def, CL_Option_getD_def, oEL_def,
       numeralTheory.numeral_suc]
QED

fun block_spec th args =
  qpat_assum `CL_SetTheory L` (fn h => qspecl_then args mp_tac (MATCH_MP th h));

fun block_pi_step mem arg =
  qpat_assum `CL_SetTheory L` (fn hl =>
    qpat_assum mem (fn hm => qpat_assum arg (fn ha =>
      assume_tac (BETA_RULE (MATCH_MP (MATCH_MP
        (MATCH_MP CL_SetModel_app_mem_piV hl) hm) ha)))));

(* Lean: ConLeche.Semantics.ndMkTowerAV_facts  Semantics_Tower_BlockTower.lean:123 *)
Theorem CL_Semantics_ndMkTowerAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num).
       r <> 0 ==>
       (!(Gty:num -> CL_Term_Term) (G:num -> CL_Term_Term) (FF:num -> 'V) (g:num -> 'V) (rho:num -> 'V) (n:num) (s:num).
          (!(m:num). m < s + n ==> CL_Semantics_interp L rho (Gty m) = FF m) ==>
          (!(m:num). m < s + n ==> CL_Semantics_WellDenoted L rho (Gty m)) ==>
          (!(m:num). m < s + n ==> L.Mem (FF m) (CL_SetTheory_univ L r)) ==>
          (!(m:num). m < s + n ==> CL_Semantics_interp L rho (G m) = g m) ==>
          (!(m:num). m < s + n ==> CL_Semantics_WellDenoted L rho (G m)) ==>
          (!(m:num). m < s + n ==> L.Mem (g m) (FF m)) ==>
          CL_Semantics_interp L rho (CL_Semantics_ndMkTowerAV r Gty G s n) =
            CL_Semantics_ndMkTowerSet L g s n /\
          CL_Semantics_WellDenoted L rho (CL_Semantics_ndMkTowerAV r Gty G s n)))
Proof
  gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  ntac 5 gen_tac >> Induct_on `n`
  >- simp [CL_Semantics_ndMkTowerAV_def, CL_Semantics_ndMkTowerSet_def,
           CL_Semantics_WellDenoted_const, CL_Semantics_interp_def,
           CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def,
           oEL_def, CL_Option_getD_def, CL_SetTheory_unitAt_pos] >>
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  strip_tac >> strip_tac >> strip_tac >>
  `s < s + SUC n` by decide_tac >>
  `!m. m < s + 1 + n ==> m < s + SUC n` by decide_tac >>
  `!m. m < s + 1 + n ==> CL_Semantics_interp L rho (Gty m) = FF m`
    by metis_tac [] >>
  `!m. m < s + 1 + n ==> CL_Semantics_WellDenoted L rho (Gty m)`
    by metis_tac [] >>
  `!m. m < s + 1 + n ==> L.Mem (FF m) (CL_SetTheory_univ L r)`
    by metis_tac [] >>
  `!m. m < s + 1 + n ==> L.Mem (g m) (FF m)` by metis_tac [] >>
  `CL_Semantics_interp L rho (CL_Semantics_ndMkTowerAV r Gty G (s + 1) n) =
     CL_Semantics_ndMkTowerSet L g (s + 1) n /\
   CL_Semantics_WellDenoted L rho (CL_Semantics_ndMkTowerAV r Gty G (s + 1) n)`
    by (qpat_x_assum `!s. _` (qspec_then `s+1` irule) >> metis_tac []) >>
  `CL_Semantics_interp L rho (Gty s) = FF s /\
   CL_Semantics_interp L rho (G s) = g s /\
   CL_Semantics_WellDenoted L rho (Gty s) /\
   CL_Semantics_WellDenoted L rho (G s) /\
   L.Mem (FF s) (CL_SetTheory_univ L r) /\ L.Mem (g s) (FF s)`
    by metis_tac [] >>
  qabbrev_tac `tail = CL_Semantics_ndTowerAV r Gty (s + 1) 1 n` >>
  qabbrev_tac `tt = CL_SetModel_ndTowerSet L r FF (s + 1) n` >>
  `!x. CL_Semantics_shiftE 1 0 (CL_Semantics_cons x rho) = rho`
    by simp [FUN_EQ_THM, CL_Semantics_shiftE_def, CL_Semantics_cons_def, GSYM ADD1] >>
  `!x. CL_Semantics_interp L (CL_Semantics_cons x rho) tail = tt`
    by (simp [Abbr`tail`, Abbr`tt`] >> gen_tac >>
        block_spec CL_Semantics_ndTowerAV_interp
          [`r`, `FF`, `Gty`, `rho`, `n`, `s + 1`, `1`, `CL_Semantics_cons x rho`] >> simp []) >>
  `!x. CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) tail`
    by (simp [Abbr`tail`] >> gen_tac >>
        block_spec CL_Semantics_ndTowerAV_wellDenoted
          [`r`, `FF`, `Gty`, `rho`, `n`, `s + 1`, `1`, `CL_Semantics_cons x rho`] >> simp []) >>
  `L.Mem tt (CL_SetTheory_univ L r)`
    by (simp [Abbr`tt`] >> irule CL_SetModel_ndTowerSet_mem_univ >> simp []) >>
  `CL_SetTheory_IsTy L tt` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  `tt <> CL_SetTheory_pt L` by metis_tac [CL_SetTheory_IsTy_ne_pt] >>
  `CL_SetTheory_IsTy L (FF s)` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  qabbrev_tac `btm = CL_Term_Term_lam (Gty s) tail` >>
  `CL_Semantics_WellDenoted L rho btm`
    by simp [Abbr`btm`, CL_Semantics_WellDenoted_lam] >>
  `CL_Semantics_interp L rho btm = CL_SetModel_lamV L (FF s) (\x. tt)`
    by (simp [Abbr`btm`, CL_Semantics_interp_lam] >>
        irule CL_SetModel_lamV_congr >> simp []) >>
  qabbrev_tac `bb = CL_SetModel_lamR L (r + 1) (FF s) (\x. tt)` >>
  `CL_SetModel_lamV L (FF s) (\x. tt) = bb`
    by (simp [Abbr`bb`] >> block_spec CL_SetModel_lamV_eq_pos [`r+1`] >> simp [] >>
        disch_then (qspecl_then [`FF s`, `\x. tt`, `g s`] mp_tac) >> simp []) >>
  `CL_Semantics_interp L rho btm = bb` by metis_tac [] >>
  `L.Mem bb (CL_SetModel_psigmaFibreSpace L r (FF s))`
    by (simp [Abbr`bb`] >> block_spec CL_SetModel_lamR_mem_psigmaFibreSpace [`r`, `FF s`, `g s`, `\x. tt`] >> simp []) >>
  `CL_SetTheory_app L bb (g s) = tt`
    by (simp [Abbr`bb`] >> block_spec CL_SetModel_app_lamR_pos [`r+1`, `FF s`, `g s`, `\x. tt`] >> simp []) >>
  qabbrev_tac `dd = CL_Semantics_ndMkTowerSet L g (s + 1) n` >>
  `L.Mem dd tt`
    by (simp [Abbr`dd`, Abbr`tt`] >> block_spec CL_Semantics_ndMkTowerSet_mem [`r`] >> simp [] >>
        disch_then (qspecl_then [`FF`, `g`, `n`, `s+1`] mp_tac) >> simp []) >>
  `L.Mem dd (CL_SetTheory_app L bb (g s))` by metis_tac [] >>
  qabbrev_tac `f = CL_Term_Term_const CL_Term_BConst_psigmaMk [r; r]` >>
  qabbrev_tac `ff = CL_SetModel_psigmaMkV L r r` >>
  `CL_Semantics_interp L rho f = ff`
    by simp [Abbr`f`, Abbr`ff`, CL_Semantics_interp_def, CL_SetModel_bval_def,
             CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  `CL_Semantics_WellDenoted L rho f`
    by simp [Abbr`f`, CL_Semantics_WellDenoted_const] >>
  qabbrev_tac `args = [Gty s; btm; G s; CL_Semantics_ndMkTowerAV r Gty G (s+1) n]` >>
  `!a. MEM a args ==> CL_Semantics_WellDenoted L rho a`
    by (simp [Abbr`args`] >> metis_tac []) >>
  `MAP (CL_Semantics_interp L rho) args = [FF s; bb; g s; dd]`
    by (qunabbrev_tac `args` >> simp [] >> metis_tac []) >>
  `L.Mem ff (CL_SetModel_piV L (CL_SetTheory_univ L r)
       (\A. CL_SetModel_piV L (CL_SetModel_psigmaFibreSpace L r A)
         (\B. CL_SetModel_piV L A
           (\a. CL_SetModel_piV L (CL_SetTheory_app L B a)
             (\x. CL_SetTheory_sigmaSet L r A (\y. CL_SetTheory_app L B y))))))`
    by simp [Abbr`ff`, CL_Semantics_psigmaMkV_rr_mem] >>
  block_pi_step `L.Mem ff (CL_SetModel_piV L _ _)` `L.Mem (FF s) (CL_SetTheory_univ L r)` >>
  block_pi_step `L.Mem (CL_SetTheory_app L ff (FF s)) (CL_SetModel_piV L _ _)`
    `L.Mem bb (CL_SetModel_psigmaFibreSpace L r (FF s))` >>
  block_pi_step `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L ff (FF s)) bb) (CL_SetModel_piV L _ _)`
    `L.Mem (g s) (FF s)` >>
  `CL_SetTheory_IsTy L (CL_SetModel_psigmaFibreSpace L r (FF s))`
    by simp [CL_SetModel_psigmaFibreSpace_def, CL_SetModel_IsTy_piV] >>
  `CL_Semantics_AppChainOk L ff [FF s; bb; g s; dd]`
    by (irule blockTower_chain4 >> rpt conj_tac >>
        metis_tac [CL_SetModel_appliesTo_of_mem_piV, CL_SetTheory_IsTy_univ]) >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f args) /\
   CL_Semantics_interp L rho (CL_Term_Term_mkAppN f args) =
     FOLDL (CL_SetTheory_app L) ff [FF s; bb; g s; dd]`
    by (block_spec CL_Semantics_mkAppN_wellDenoted_of_chain [`args`, `f`, `rho`] >> simp []) >>
  `CL_SetTheory_app L
      (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L ff (FF s)) bb) (g s))
      dd = CL_SetTheory_spair L (g s) dd`
    by (simp [Abbr`ff`] >>
        block_spec CL_SetModel_psigmaMkV_app [`r`, `r`, `FF s`, `bb`, `g s`, `dd`] >>
        simp [MAX_DEF]) >>
  qpat_x_assum `CL_Semantics_interp L rho (CL_Term_Term_mkAppN f args) = _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `CL_Semantics_ndMkTowerAV r Gty G s (SUC n) = CL_Term_Term_mkAppN f args`
    by simp [Once CL_Semantics_ndMkTowerAV_def,
             Abbr`tail`, Abbr`btm`, Abbr`f`, Abbr`args`] >>
  `CL_Semantics_ndMkTowerSet L g s (SUC n) = CL_SetTheory_spair L (g s) dd`
    by simp [Once CL_Semantics_ndMkTowerSet_def, Abbr`dd`] >>
  simp []
QED
