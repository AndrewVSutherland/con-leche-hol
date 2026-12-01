Theory CL3_Verify_PairM_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS
  CL_T3Triple CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_PropRead CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_PairM_1 CL3_Verify_PairM_2 CL3_Verify_PairM_3
  CL3_Verify_PairM_4 CL3_Verify_PairM_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* helper ML: projections pushed through case/if; lemmas of the PairM theories instantiated
   (their statements carry CL_FnsRel_PairM / CL_pairFns_PairM as free variables) *)
val fnsrel_v = mk_var ("CL_FnsRel_PairM", ``:CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> bool``);
val pairfns_v = mk_var ("CL_pairFns_PairM", ``:CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> CL_CoreFns_PairM``);
fun fx th = INST [fnsrel_v |-> ``CL_FnsRel_PairM``, pairfns_v |-> ``CL_pairFns_PairM``] th;
fun rnd ty = let val th = SPEC_ALL (TypeBase.case_rand_of ty)
                 val f = rator (lhs (concl th))
                 val g = GEN f th
             in [ISPEC ``FST:'zz1 # 'zz2 -> 'zz1`` g, ISPEC ``SND:'zz1 # 'zz2 -> 'zz2`` g] end;
val rands = List.concat (map rnd [``:'a option``, ``:bool``, ``:'a # 'b``, ``:CL_Expr``,
                                  ``:'a list``, ``:CL_ConstantInfo``]);

Theorem pairFns_fields[local]:
  (CL_pairFns_PairM r1 r2).whnfCore c d e = (r1.whnfCore c d e, r2.whnfCore c d e) /\
  (CL_pairFns_PairM r1 r2).whnf d e = (r1.whnf d e, r2.whnf d e) /\
  (CL_pairFns_PairM r1 r2).infer d e = (r1.infer d e, r2.infer d e) /\
  (CL_pairFns_PairM r1 r2).defeq d a b = (r1.defeq d a b, r2.defeq d a b) /\
  (CL_pairFns_PairM r1 r2).defeqE d a b = (r1.defeqE d a b, r2.defeqE d a b) /\
  (CL_pairFns_PairM r1 r2).inferIO d e = (r1.inferIO d e, r2.inferIO d e)
Proof
  simp [CL_pairFns_PairM_def]
QED

val up_lemmas = map fx [CL_defeqBinders_snd_PairM, CL_iotaIndexOk_fst_PairM, CL_iotaIndexOk_snd_PairM,
  CL_liftFueled_fst_proj_PairM, CL_liftFueled_snd_proj_PairM,
  CL_formerNeverZeroAt_fst_proj_PairM, CL_iotaCase3At_fst_proj_PairM, CL_familyNeverZeroAt_fst_proj_PairM,
  CL_iotaCaseAt_fst_proj_PairM, CL_formerNeverZeroAt_snd_proj_PairM, CL_iotaCase3At_snd_proj_PairM,
  CL_familyNeverZeroAt_snd_proj_PairM, CL_iotaCaseAt_snd_proj_PairM, CL_reduceNat_fst_proj_PairM,
  CL_reduceNat_snd_proj_PairM, CL_ensureSort_fst_proj_PairM, CL_ensureSort_snd_proj_PairM,
  CL_proofIrrel_fst_proj_PairM, CL_proofIrrel_snd_proj_PairM,
  CL_structEtaCertWith_fst_proj_PairM, CL_structEtaCertWith_snd_proj_PairM, CL_etaCert_fst_proj_PairM,
  CL_etaCert_snd_proj_PairM, CL_structEtaCert_fst_proj_PairM, CL_structEtaCert_snd_proj_PairM,
  CL_structUnitCert_fst_proj_PairM, CL_structUnitCert_snd_proj_PairM, CL_majorToCtor_fst_proj_PairM,
  CL_iotaCertsFull_fst_PairM, CL_iotaCertsFull_snd_PairM, CL_defEqList_fst_PairM, CL_defEqList_snd_PairM,
  CL_defeqBinders_fst_PairM];

fun proj_simp defs lemmas =
  simp ([CL_PairM_bind_def, CL_PairM_pure_def, CL_PairM_throw_def, pairFns_fields] @ defs @ rands @
        up_lemmas @ map fx lemmas);
fun proj_tac defs lemmas =
  rpt strip_tac >>
  (proj_simp defs lemmas >> NO_TAC ORELSE
   (Cases_on `e` >> TRY (rename1 `CL_Expr_lit ll` >> Cases_on `ll`) >> proj_simp defs lemmas));

(* Lean: ConLeche.majorToCtor_snd_proj  Verify_PairM.lean:984 *)
Theorem CL_majorToCtor_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (c:CL_Name) (isK:bool) (rules:CL_RecRule list) (e:CL_Expr).
       SND (CL_majorToCtor_PairM mode (CL_pairFns_PairM r1 r2) env d c isK rules e) =
         CL_majorToCtor_CheckM mode r2 env d c isK rules e)
Proof
  proj_tac [CL_majorToCtor_PairM_def, CL_majorToCtor_CheckM_def] []
QED

(* Lean: ConLeche.litMajorToCtor_fst_proj  Verify_PairM.lean:1021 *)
Theorem CL_litMajorToCtor_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       FST (CL_litMajorToCtor_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_litMajorToCtor_CheckM r1 env d e)
Proof
  proj_tac [CL_litMajorToCtor_PairM_def, CL_litMajorToCtor_CheckM_def] []
QED

(* Lean: ConLeche.litMajorToCtor_snd_proj  Verify_PairM.lean:1027 *)
Theorem CL_litMajorToCtor_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       SND (CL_litMajorToCtor_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_litMajorToCtor_CheckM r2 env d e)
Proof
  proj_tac [CL_litMajorToCtor_PairM_def, CL_litMajorToCtor_CheckM_def] []
QED

(* Lean: ConLeche.prepareMajor_fst_proj  Verify_PairM.lean:1033 *)
Theorem CL_prepareMajor_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (c:CL_Name) (isK:bool) (rules:CL_RecRule list) (e:CL_Expr).
       FST (CL_prepareMajor_PairM mode (CL_pairFns_PairM r1 r2) env d c isK rules e) =
         CL_prepareMajor_CheckM mode r1 env d c isK rules e)
Proof
  proj_tac [CL_prepareMajor_PairM_def, CL_prepareMajor_CheckM_def] [CL_litMajorToCtor_fst_proj_PairM]
QED

(* Lean: ConLeche.prepareMajor_snd_proj  Verify_PairM.lean:1049 *)
Theorem CL_prepareMajor_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (c:CL_Name) (isK:bool) (rules:CL_RecRule list) (e:CL_Expr).
       SND (CL_prepareMajor_PairM mode (CL_pairFns_PairM r1 r2) env d c isK rules e) =
         CL_prepareMajor_CheckM mode r2 env d c isK rules e)
Proof
  proj_tac [CL_prepareMajor_PairM_def, CL_prepareMajor_CheckM_def] [CL_majorToCtor_snd_proj_PairM, CL_litMajorToCtor_snd_proj_PairM]
QED

(* Lean: ConLeche.projLitToCtor_fst_proj  Verify_PairM.lean:1065 *)
Theorem CL_projLitToCtor_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       FST (CL_projLitToCtor_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_projLitToCtor_CheckM r1 env d e)
Proof
  proj_tac [CL_projLitToCtor_PairM_def, CL_projLitToCtor_CheckM_def] []
QED

(* Lean: ConLeche.projLitToCtor_snd_proj  Verify_PairM.lean:1071 *)
Theorem CL_projLitToCtor_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       SND (CL_projLitToCtor_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_projLitToCtor_CheckM r2 env d e)
Proof
  proj_tac [CL_projLitToCtor_PairM_def, CL_projLitToCtor_CheckM_def] []
QED

(* Lean: ConLeche.stuckIrrel_fst_proj  Verify_PairM.lean:1149 *)
Theorem CL_stuckIrrel_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_stuckIrrel_PairM (CL_pairFns_PairM r1 r2) env d a b) = CL_stuckIrrel_CheckM r1 env d a b)
Proof
  proj_tac [CL_stuckIrrel_PairM_def, CL_stuckIrrel_CheckM_def] []
QED

(* Lean: ConLeche.stuckIrrel_snd_proj  Verify_PairM.lean:1155 *)
Theorem CL_stuckIrrel_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_stuckIrrel_PairM (CL_pairFns_PairM r1 r2) env d a b) = CL_stuckIrrel_CheckM r2 env d a b)
Proof
  proj_tac [CL_stuckIrrel_PairM_def, CL_stuckIrrel_CheckM_def] []
QED

(* Lean: ConLeche.iotaRec_fst_proj  Verify_PairM.lean:1161 *)
Theorem CL_iotaRec_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       FST (CL_iotaRec_PairM mode (CL_pairFns_PairM r1 r2) env d e) = CL_iotaRec_CheckM mode r1 env d e)
Proof
  proj_tac [CL_iotaRec_PairM_def, CL_iotaRec_CheckM_def] [CL_prepareMajor_fst_proj_PairM, CL_litMajorToCtor_fst_proj_PairM, CL_projLitToCtor_fst_proj_PairM]
QED

(* Lean: ConLeche.iotaRec_snd_proj  Verify_PairM.lean:1167 *)
Theorem CL_iotaRec_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       SND (CL_iotaRec_PairM mode (CL_pairFns_PairM r1 r2) env d e) = CL_iotaRec_CheckM mode r2 env d e)
Proof
  proj_tac [CL_iotaRec_PairM_def, CL_iotaRec_CheckM_def] [CL_prepareMajor_snd_proj_PairM, CL_litMajorToCtor_snd_proj_PairM, CL_projLitToCtor_snd_proj_PairM, CL_majorToCtor_snd_proj_PairM]
QED

(* Lean: ConLeche.reduceProjCore_fst_proj  Verify_PairM.lean:1173 *)
Theorem CL_reduceProjCore_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (sn:CL_Name) (i:num) (e:CL_Expr).
       FST (CL_reduceProjCore_PairM mode (CL_pairFns_PairM r1 r2) env d sn i e) =
         CL_reduceProjCore_CheckM mode r1 env d sn i e)
Proof
  proj_tac [CL_reduceProjCore_PairM_def, CL_reduceProjCore_CheckM_def] [CL_prepareMajor_fst_proj_PairM, CL_litMajorToCtor_fst_proj_PairM, CL_projLitToCtor_fst_proj_PairM]
QED

(* Lean: ConLeche.reduceProjCore_snd_proj  Verify_PairM.lean:1179 *)
Theorem CL_reduceProjCore_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (sn:CL_Name) (i:num) (e:CL_Expr).
       SND (CL_reduceProjCore_PairM mode (CL_pairFns_PairM r1 r2) env d sn i e) =
         CL_reduceProjCore_CheckM mode r2 env d sn i e)
Proof
  proj_tac [CL_reduceProjCore_PairM_def, CL_reduceProjCore_CheckM_def] [CL_prepareMajor_snd_proj_PairM, CL_litMajorToCtor_snd_proj_PairM, CL_projLitToCtor_snd_proj_PairM, CL_majorToCtor_snd_proj_PairM]
QED

(* Lean: ConLeche.quickDefEq_fst_proj  Verify_PairM.lean:1185 *)
Theorem CL_quickDefEq_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_quickDefEq_PairM mode (CL_pairFns_PairM r1 r2) d a b) = CL_quickDefEq_CheckM mode r1 d a b)
Proof
  proj_tac [CL_quickDefEq_PairM_def, CL_quickDefEq_CheckM_def] []
QED
