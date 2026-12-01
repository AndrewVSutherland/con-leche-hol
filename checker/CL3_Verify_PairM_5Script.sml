Theory CL3_Verify_PairM_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS
  CL_T3Triple CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_Basis_Names CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_CoreDefs_1 CL3_Verify_PairM_1 CL3_Verify_PairM_2 CL3_Verify_PairM_3 CL3_Verify_PairM_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


(* ---- helpers (not in the Lean source) ----
   In HOL, CL_PairM_bind/pure/throw are componentwise by definition, so FST/SND
   commute with every monad operation; the proofs push the projection to the leaves.
   fixc: the theories PairM_2..4 do not have CL3_Verify_PairM_1 among their ancestors,
   so in their statements CL_FnsRel_PairM / CL_pairFns_PairM are free variables (the
   theorems hold for every value of them); fixc instantiates them to the constants. *)
val fixc = INST [
  mk_var("CL_FnsRel_PairM", “:CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> bool”) |-> “CL_FnsRel_PairM”,
  mk_var("CL_pairFns_PairM", “:CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> CL_CoreFns_PairM”) |-> “CL_pairFns_PairM”];
val fstc = “FST : 'zz1 # 'zz2 -> 'zz1”;
val sndc = “SND : 'zz1 # 'zz2 -> 'zz2”;
val push_thms =
  List.concat (map (fn th => [ISPEC fstc th, ISPEC sndc th])
    (COND_RAND :: map TypeBase.case_rand_of
       [“:'a option”, “:'a list”, “:'a # 'b”, “:CL_Expr”, “:CL_ConstantInfo”]));
Theorem pairm_flds[local]:
  (CL_pairFns_PairM r1 r2).whnfCore c d e = (r1.whnfCore c d e, r2.whnfCore c d e) /\
  (CL_pairFns_PairM r1 r2).whnf d e = (r1.whnf d e, r2.whnf d e) /\
  (CL_pairFns_PairM r1 r2).infer d e = (r1.infer d e, r2.infer d e) /\
  (CL_pairFns_PairM r1 r2).defeq d a b = (r1.defeq d a b, r2.defeq d a b) /\
  (CL_pairFns_PairM r1 r2).defeqE d a b = (r1.defeqE d a b, r2.defeqE d a b) /\
  (CL_pairFns_PairM r1 r2).inferIO d e = (r1.inferIO d e, r2.inferIO d e)
Proof
  simp [CL_pairFns_PairM_def]
QED

val pm_ss = [CL_PairM_bind_def, CL_PairM_pure_def, CL_PairM_throw_def, pairm_flds] @ push_thms;

val up_thms = map fixc
  [CL_structEtaFull_fst_proj_PairM, CL_structEtaFull_snd_proj_PairM, CL_structEtaExpand_fst_proj_PairM,
   CL_proofIrrel_fst_proj_PairM, CL_proofIrrel_snd_proj_PairM, CL_familyNeverZeroAt_fst_proj_PairM,
   CL_liftFueled_fst_proj_PairM, CL_liftFueled_snd_proj_PairM];

Theorem pairm_fields_fst[local]:
  !r1 r2 ul ul1. CL_FnsRel_PairM r1 r2 /\ (!d e. FST (ul d e) = ul1 d e) ==>
    !n d t. FST (CL_unitLikeFields_PairM (CL_pairFns_PairM r1 r2) ul n d t) =
            CL_unitLikeFields_CheckM r1 ul1 n d t
Proof
  rpt gen_tac >> strip_tac >> Induct >> rpt gen_tac
  >- simp [CL_unitLikeFields_PairM_def, CL_unitLikeFields_CheckM_def, CL_PairM_pure_def]
  >> Cases_on ‘t’
  >> simp ([CL_unitLikeFields_PairM_def, CL_unitLikeFields_CheckM_def,
            CL_isPropType_PairM_def, CL_isPropType_CheckM_def] @ pm_ss @ up_thms)
QED

Theorem pairm_fields_snd[local]:
  !r1 r2 ul ul2. CL_FnsRel_PairM r1 r2 /\ (!d e. SND (ul d e) = ul2 d e) ==>
    !n d t. SND (CL_unitLikeFields_PairM (CL_pairFns_PairM r1 r2) ul n d t) =
            CL_unitLikeFields_CheckM r2 ul2 n d t
Proof
  rpt gen_tac >> strip_tac >> Induct >> rpt gen_tac
  >- simp [CL_unitLikeFields_PairM_def, CL_unitLikeFields_CheckM_def, CL_PairM_pure_def]
  >> Cases_on ‘t’
  >> simp ([CL_unitLikeFields_PairM_def, CL_unitLikeFields_CheckM_def,
            CL_isPropType_PairM_def, CL_isPropType_CheckM_def] @ pm_ss @ up_thms)
QED

Theorem pairm_struct_fst[local]:
  CL_FnsRel_PairM r1 r2 ==>
  FST (CL_unitLikeStruct_PairM (CL_pairFns_PairM r1 r2) ul env d w) =
    CL_unitLikeStruct_CheckM r1 (\d e. FST (ul d e)) env d w
Proof
  strip_tac >>
  simp ([CL_unitLikeStruct_PairM_def, CL_unitLikeStruct_CheckM_def] @ push_thms @ [CL_PairM_pure_def]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp []) >>
  irule pairm_fields_fst >> simp []
QED

Theorem pairm_struct_snd[local]:
  CL_FnsRel_PairM r1 r2 ==>
  SND (CL_unitLikeStruct_PairM (CL_pairFns_PairM r1 r2) ul env d w) =
    CL_unitLikeStruct_CheckM r2 (\d e. SND (ul d e)) env d w
Proof
  strip_tac >>
  simp ([CL_unitLikeStruct_PairM_def, CL_unitLikeStruct_CheckM_def] @ push_thms @ [CL_PairM_pure_def]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp []) >>
  irule pairm_fields_snd >> simp []
QED

(* Lean: ConLeche.structEtaExpand_snd_proj  Verify_PairM.lean:782 *)
Theorem CL_structEtaExpand_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (k:num) (d:num) (a:CL_Expr) (b:CL_Expr) (t:CL_Expr).
       SND (CL_structEtaExpand_PairM (CL_pairFns_PairM r1 r2) env k d a b t) =
         CL_structEtaExpand_CheckM r2 env k d a b t)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct >> rpt gen_tac
  >- simp ([CL_structEtaExpand_PairM_def, CL_structEtaExpand_CheckM_def] @ up_thms)
  >> Cases_on ‘t’
  >> simp ([CL_structEtaExpand_PairM_def, CL_structEtaExpand_CheckM_def, CL_PairM_pure_def])
QED

(* Lean: ConLeche.structEtaCert_fst_proj  Verify_PairM.lean:791 *)
Theorem CL_structEtaCert_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_structEtaCert_PairM (CL_pairFns_PairM r1 r2) env d a b) =
         CL_structEtaCert_CheckM r1 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_structEtaCert_PairM_def, CL_structEtaCert_CheckM_def] @ pm_ss @ up_thms)
QED

(* Lean: ConLeche.structEtaCert_snd_proj  Verify_PairM.lean:808 *)
Theorem CL_structEtaCert_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_structEtaCert_PairM (CL_pairFns_PairM r1 r2) env d a b) =
         CL_structEtaCert_CheckM r2 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_structEtaCert_PairM_def, CL_structEtaCert_CheckM_def, CL_structEtaExpand_snd_proj_PairM] @ pm_ss @ up_thms)
QED

(* Lean: ConLeche.isPropType_fst_proj  Verify_PairM.lean:825 *)
Theorem CL_isPropType_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (TT:CL_Expr).
       FST (CL_isPropType_PairM (CL_pairFns_PairM r1 r2) d TT) = CL_isPropType_CheckM r1 d TT)
Proof
  rpt strip_tac >>
  simp ([CL_isPropType_PairM_def, CL_isPropType_CheckM_def] @ pm_ss @ up_thms)
QED

(* Lean: ConLeche.isPropType_snd_proj  Verify_PairM.lean:830 *)
Theorem CL_isPropType_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (TT:CL_Expr).
       SND (CL_isPropType_PairM (CL_pairFns_PairM r1 r2) d TT) = CL_isPropType_CheckM r2 d TT)
Proof
  rpt strip_tac >>
  simp ([CL_isPropType_PairM_def, CL_isPropType_CheckM_def] @ pm_ss @ up_thms)
QED

(* Lean: ConLeche.unitLikeFields_fst_proj  Verify_PairM.lean:835 *)
Theorem CL_unitLikeFields_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except).
       (!(a0:num) (a1:CL_Expr). CL_PairM_ok (ul a0 a1)) ==>
       (!(ul1:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
          (!(d:num) (e:CL_Expr). FST (ul d e) = ul1 d e) ==>
          (!(n:num) (d:num) (t:CL_Expr).
             FST (CL_unitLikeFields_PairM (CL_pairFns_PairM r1 r2) ul n d t) =
               CL_unitLikeFields_CheckM r1 ul1 n d t)))
Proof
  rpt strip_tac >> irule pairm_fields_fst >> simp []
QED

(* Lean: ConLeche.unitLikeFields_snd_proj  Verify_PairM.lean:854 *)
Theorem CL_unitLikeFields_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except).
       (!(a0:num) (a1:CL_Expr). CL_PairM_ok (ul a0 a1)) ==>
       (!(ul2:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
          (!(d:num) (e:CL_Expr). SND (ul d e) = ul2 d e) ==>
          (!(n:num) (d:num) (t:CL_Expr).
             SND (CL_unitLikeFields_PairM (CL_pairFns_PairM r1 r2) ul n d t) =
               CL_unitLikeFields_CheckM r2 ul2 n d t)))
Proof
  rpt strip_tac >> irule pairm_fields_snd >> simp []
QED

(* Lean: ConLeche.unitLikeStruct_fst_proj  Verify_PairM.lean:873 *)
Theorem CL_unitLikeStruct_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except).
       (!(a0:num) (a1:CL_Expr). CL_PairM_ok (ul a0 a1)) ==>
       (!(ul':num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
          (!(d:num) (e:CL_Expr). FST (ul d e) = ul' d e) ==>
          (!(d:num) (w:CL_Expr).
             FST (CL_unitLikeStruct_PairM (CL_pairFns_PairM r1 r2) ul env d w) =
               CL_unitLikeStruct_CheckM r1 ul' env d w)))
Proof
  rpt strip_tac >> simp [pairm_struct_fst, SF ETA_ss]
QED

(* Lean: ConLeche.unitLikeLoop_fst_proj  Verify_PairM.lean:883 *)
Theorem CL_unitLikeLoop_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (fuel:num) (d:num) (TT:CL_Expr).
       FST (CL_unitLikeLoop_PairM (CL_pairFns_PairM r1 r2) env fuel d TT) =
         CL_unitLikeLoop_CheckM r1 env fuel d TT)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct >> rpt gen_tac
  >- simp [CL_unitLikeLoop_PairM_def, CL_unitLikeLoop_CheckM_def, CL_PairM_pure_def]
  >> simp ([Once CL_unitLikeLoop_PairM_def, Once CL_unitLikeLoop_CheckM_def, pairm_struct_fst, SF ETA_ss] @ pm_ss)
QED

(* Lean: ConLeche.unitLikeStruct_snd_proj  Verify_PairM.lean:896 *)
Theorem CL_unitLikeStruct_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except).
       (!(a0:num) (a1:CL_Expr). CL_PairM_ok (ul a0 a1)) ==>
       (!(ul':num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
          (!(d:num) (e:CL_Expr). SND (ul d e) = ul' d e) ==>
          (!(d:num) (w:CL_Expr).
             SND (CL_unitLikeStruct_PairM (CL_pairFns_PairM r1 r2) ul env d w) =
               CL_unitLikeStruct_CheckM r2 ul' env d w)))
Proof
  rpt strip_tac >> simp [pairm_struct_snd, SF ETA_ss]
QED

(* Lean: ConLeche.unitLikeLoop_snd_proj  Verify_PairM.lean:906 *)
Theorem CL_unitLikeLoop_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (fuel:num) (d:num) (TT:CL_Expr).
       SND (CL_unitLikeLoop_PairM (CL_pairFns_PairM r1 r2) env fuel d TT) =
         CL_unitLikeLoop_CheckM r2 env fuel d TT)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct >> rpt gen_tac
  >- simp [CL_unitLikeLoop_PairM_def, CL_unitLikeLoop_CheckM_def, CL_PairM_pure_def]
  >> simp ([Once CL_unitLikeLoop_PairM_def, Once CL_unitLikeLoop_CheckM_def, pairm_struct_snd, SF ETA_ss] @ pm_ss)
QED

(* Lean: ConLeche.structUnitCert_fst_proj  Verify_PairM.lean:919 *)
Theorem CL_structUnitCert_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_structUnitCert_PairM (CL_pairFns_PairM r1 r2) env d a b) =
         CL_structUnitCert_CheckM r1 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_structUnitCert_PairM_def, CL_structUnitCert_CheckM_def, CL_unitLikeLoop_fst_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.structUnitCert_snd_proj  Verify_PairM.lean:930 *)
Theorem CL_structUnitCert_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_structUnitCert_PairM (CL_pairFns_PairM r1 r2) env d a b) =
         CL_structUnitCert_CheckM r2 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_structUnitCert_PairM_def, CL_structUnitCert_CheckM_def, CL_unitLikeLoop_snd_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.majorToCtor_fst_proj  Verify_PairM.lean:946 *)
Theorem CL_majorToCtor_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (c:CL_Name) (isK:bool) (rules:CL_RecRule list) (e:CL_Expr).
       FST (CL_majorToCtor_PairM mode (CL_pairFns_PairM r1 r2) env d c isK rules e) =
         CL_majorToCtor_CheckM mode r1 env d c isK rules e)
Proof
  rpt strip_tac >>
  simp ([CL_majorToCtor_PairM_def, CL_majorToCtor_CheckM_def, LET_THM] @ pm_ss @ up_thms)
QED
