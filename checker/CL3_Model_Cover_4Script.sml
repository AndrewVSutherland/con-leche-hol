Theory CL3_Model_Cover_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Term_Syntax CLT_Kernel_Expr CLT_Model_Env_EnvModel CLT_Verify_Denote
  CLT_Kernel_Basis_Names CLT3_Kernel_Inductives_Positivity CL_Kernel_Name_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Install_1
  CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
  CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CoverTo  Model_Cover.lean:568 *)
Definition CL_Model_CoverTo_def:
  (CL_Model_CoverTo : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_Name list -> CL_Env -> CL_Name list -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ex:CL_Name list)
    (env':CL_Env)
    (ex':CL_Name list) <=>
    ?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
      (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
      CL_Model_CoverRel L env env' (FST mp) (FST mp') /\
      (CL_Model_LfpCover L env (SND mp) ex ==> CL_Model_LfpCover L env' (SND mp') ex')
End

(* Lean: ConLeche.Model.CoverStep  Model_Cover.lean:574 *)
Definition CL_Model_CoverStep_def:
  (CL_Model_CoverStep : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_Env -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (env':CL_Env) <=>
    CL_Model_CoverTo L env mp [] env' []
End

(* Lean: ConLeche.Model.CoverTo.refl  Model_Cover.lean:578 *)
Theorem CL_Model_CoverTo_refl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list). CL_Model_CoverTo L env mp ex env ex))
Proof
  simp [CL_Model_CoverTo_def] >> rpt strip_tac >> qexists_tac `mp` >>
  metis_tac [CL_Model_CoverRel_refl]
QED

(* Lean: ConLeche.Model.CoverTo.trans  Model_Cover.lean:581 *)
Theorem CL_Model_CoverTo_trans:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env1:CL_Env) (env2:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list) (ex1:CL_Name list) (ex2:CL_Name list).
          CL_Model_CoverTo L env mp ex env1 ex1 ==>
          (!(mp1:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             CL_Model_EnvModel L env1 (FST mp1) /\ CL_Model_EnvModelM L env1 (FST mp1) (SND mp1) ==>
             CL_Model_CoverTo L env1 mp1 ex1 env2 ex2) ==>
          CL_Model_CoverTo L env mp ex env2 ex2))
Proof
  rw [CL_Model_CoverTo_def] >>
  first_x_assum (qspec_then `mp'` mp_tac) >> simp [] >> strip_tac >>
  qexists_tac `mp''` >> metis_tac [CL_Model_CoverRel_trans]
QED

Theorem cover_replace_lfp[local]:
  CL_Model_EnvModelM L env acval old /\
  (!D. MEM D new ==>
    CL_Model_LfpClause L acval D /\ CL_Model_LfpStored L env D /\
    CL_Model_LfpReads L acval env D /\ CL_Model_LfpCtorReads L acval env D /\
    CL_Model_LfpCaps L env D) ==>
  CL_Model_EnvModelM L env acval new
Proof
  PURE_REWRITE_TAC [CL_Model_EnvModelM_def] >> strip_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.EnvModelM.keepLfpOf  Model_Cover.lean:594 *)
Theorem CL_Model_EnvModelM_keepLfpOf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
             CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
               (SND mp') ==>
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
             (?(mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
                (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mk) /\
                 CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mk)
                   (SND mk)) /\
                FST mk = FST mp' /\
                SND mk = SND mp))))
Proof
  rpt strip_tac >> qexists_tac `(FST mp',SND mp)` >> simp [] >>
  mp_tac (Q.SPECL [`<|consts := c0::env.consts; tables := env.tables|>`,
                    `CL_Verify_acvalWith (FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) (CL_ConstantInfo_name c0) A`]
    (UNDISCH (Q.SPECL [`env`,`mp`]
      (UNDISCH (Q.SPEC `L` CL_Model_EnvModelM_lfp_ok_transport))))) >>
  impl_tac >- metis_tac [CL_Model_findPreserved_cons, CL_Verify_FindPreserved_def] >>
  impl_tac >- metis_tac [CL_Verify_acvalWith_ne, optionTheory.NOT_SOME_NONE] >>
  impl_tac >- metis_tac [CL_Model_denote_cons_mono] >>
  strip_tac >> gvs [] >> metis_tac [cover_replace_lfp]
QED

(* Lean: ConLeche.Model.EnvModelM.keepLfpOfTable  Model_Cover.lean:611 *)
Theorem CL_Model_EnvModelM_keepLfpOfTable:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(t:CL_ProjTable).
          CL_Env_findTableQ env t.structName = NONE ==>
          (!(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> (FST mp') /\
             CL_Model_EnvModelM L <| consts := env.consts ; tables := (t :: env.tables) |> (FST mp')
               (SND mp') ==>
             FST mp' = FST mp ==>
             (?(mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
                (CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> (FST mk) /\
                 CL_Model_EnvModelM L <| consts := env.consts ; tables := (t :: env.tables) |> (FST mk)
                   (SND mk)) /\
                FST mk = FST mp' /\
                SND mk = SND mp))))
Proof
  rpt strip_tac >> qexists_tac `(FST mp',SND mp)` >> simp [] >>
  mp_tac (Q.SPECL [`<|consts := env.consts; tables := t::env.tables|>`, `FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`]
    (UNDISCH (Q.SPECL [`env`,`mp`]
      (UNDISCH (Q.SPEC `L` CL_Model_EnvModelM_lfp_ok_transport))))) >>
  impl_tac >- simp [CL_Env_findQ_def] >>
  impl_tac >- simp [] >>
  impl_tac >- metis_tac [CL_Model_denote_pushTable_mono] >>
  strip_tac >> gvs [] >> metis_tac [cover_replace_lfp]
QED

(* Lean: ConLeche.Model.LfpCover.pushTable  Model_Cover.lean:627 *)
Theorem CL_Model_LfpCover_pushTable:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(t:CL_ProjTable) (mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> (FST mp') /\
          CL_Model_EnvModelM L <| consts := env.consts ; tables := (t :: env.tables) |> (FST mp') (SND mp') ==>
          (!(ex:CL_Name list).
             CL_Model_LfpCover L env (SND mp) ex ==>
             SND mp' = SND mp ==>
             CL_Model_LfpCover L <| consts := env.consts ; tables := (t :: env.tables) |> (SND mp') ex)))
Proof
  rpt strip_tac >>
  `CL_Env_findQ <|consts := env.consts; tables := t::env.tables|> = CL_Env_findQ env`
    by simp [FUN_EQ_THM, CL_Env_findQ_def] >>
  mp_tac (Q.SPECL [`ex`,`ex`]
    (UNDISCH (Q.SPEC `mp'` (UNDISCH (Q.SPECL
      [`env`,`<|consts := env.consts; tables := t::env.tables|>`,`mp`]
      (UNDISCH (Q.SPEC `L` CL_Model_LfpCover_ext))))))) >>
  simp [CL_Model_envCtx_def] >>
  fs []
QED

(* Lean: ConLeche.Model.EnvModelM.keepLfp  Model_Cover.lean:635 *)
Theorem CL_Model_EnvModelM_keepLfp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A /\
             SND mp' = SND mp)))
Proof
  metis_tac [CL_Model_EnvModelM_keepLfpOf]
QED

(* Discharge the hypotheses of an explicitly specialized theorem from the goal. *)
fun cover_mp_tac th (asms, goal) =
  mp_tac (List.foldl (fn (h, t) => PROVE_HYP (TAC_PROOF ((asms, h), simp [])) t)
    th (hyp th)) (asms, goal);

(* Lean: ConLeche.Model.coverA_cons  Model_Cover.lean:652 *)
Theorem CL_Model_coverA_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term) (ex:CL_Name list) (ex':CL_Name list).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(n:CL_Name). MEM n ex ==> MEM n ex') ==>
          (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
             c0 = CL_ConstantInfo_indInfo cv caps ==>
             CL_ConstantInfo_name c0 = CL_quotName \/ MEM (CL_ConstantInfo_name c0) ex') ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A) ==>
          (!(n:CL_Name). MEM n ex' ==> MEM n ex \/ n = CL_ConstantInfo_name c0) ==>
          (!(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
             c0 = CL_ConstantInfo_ctorInfo cv nPc nF iT ==>
             (!(CC:CL_Name).
                IS_SOME (CL_Model_ctorEntry CC c0) ==>
                MEM CC ex \/
                (?(cv1:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv1 caps) /\ caps.all = []))) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A /\
             CL_Model_CoverRel L env <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp)
               (FST mp') /\
             (CL_Model_LfpCover L env (SND mp) ex ==>
              CL_Model_LfpCover L <| consts := (c0 :: env.consts) ; tables := env.tables |> (SND mp') ex'))))
Proof
  rpt strip_tac >>
  cover_mp_tac (Q.SPECL [`c0`,`A`] (UNDISCH (Q.SPECL [`env`,`mp`]
    (UNDISCH (Q.SPEC `L` CL_Model_EnvModelM_keepLfp))))) >>
  impl_tac >- simp [] >>
  impl_tac >- (qexists_tac `mp'` >> simp []) >> strip_tac >>
  qexists_tac `mp''` >> simp [] >> conj_tac
  >- (simp [CL_Model_CoverRel_def] >> rpt conj_tac
      >- metis_tac [CL_Model_findPreserved_cons, CL_Verify_FindPreserved_def]
      >- metis_tac [CL_Verify_acvalWith_ne, optionTheory.IS_SOME_EXISTS, optionTheory.NOT_SOME_NONE]
      >- metis_tac [CL_Model_denote_cons_mono]) >>
  strip_tac >>
  cover_mp_tac (Q.SPECL [`ex`,`ex'`]
    (UNDISCH (Q.SPECL [`c0`,`mp''`] (UNDISCH (Q.SPECL [`env`,`mp`]
      (UNDISCH (Q.SPEC `L` CL_Model_LfpCover_cons))))))) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.coverTo_cons  Model_Cover.lean:677 *)
Theorem CL_Model_coverTo_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term) (ex:CL_Name list).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
             c0 = CL_ConstantInfo_indInfo cv caps ==> CL_ConstantInfo_name c0 = CL_quotName) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A) ==>
          (!(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
             c0 = CL_ConstantInfo_ctorInfo cv nPc nF iT ==>
             (!(CC:CL_Name).
                IS_SOME (CL_Model_ctorEntry CC c0) ==>
                MEM CC ex \/
                (?(cv1:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv1 caps) /\ caps.all = []))) ==>
          CL_Model_CoverTo L env mp ex <| consts := (c0 :: env.consts) ; tables := env.tables |> ex))
Proof
  rw [CL_Model_CoverTo_def] >>
  cover_mp_tac (Q.SPECL [`c0`,`A`,`ex`,`ex`] (UNDISCH (Q.SPECL [`env`,`mp`]
    (UNDISCH (Q.SPEC `L` CL_Model_coverA_cons))))) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.CoverStepLeaf  Model_Cover.lean:693 *)
Definition CL_Model_CoverStepLeaf_def:
  (CL_Model_CoverStepLeaf : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_Env -> CL_Name -> bool -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (env':CL_Env)
    (n:CL_Name)
    (P:bool) <=>
    ?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
      (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
      CL_Model_CoverRel L env env' (FST mp) (FST mp') /\
      (P ==> FST mp' n = (\(x:CL_Name -> num). CL_Term_Term_prf)) /\
      (CL_Model_LfpCover L env (SND mp) [] ==> CL_Model_LfpCover L env' (SND mp') [])
End

(* Lean: ConLeche.Model.coverStepLeaf_cons  Model_Cover.lean:706 *)
Theorem CL_Model_coverStepLeaf_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (L1:(CL_Name -> num) -> CL_Term_Term) (P:bool).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(cv:CL_ConstantVal) (caps:CL_IndCaps). c0 <> CL_ConstantInfo_indInfo cv caps) ==>
          (!(cv:CL_ConstantVal) (a:num) (b:num) (TT:CL_Name). c0 <> CL_ConstantInfo_ctorInfo cv a b TT) ==>
          (P ==> L1 = (\(x:CL_Name -> num). CL_Term_Term_prf)) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) L1) ==>
          CL_Model_CoverStepLeaf L env mp <| consts := (c0 :: env.consts) ; tables := env.tables |>
            (CL_ConstantInfo_name c0)
            P))
Proof
  rw [CL_Model_CoverStepLeaf_def] >>
  cover_mp_tac (Q.SPECL [`c0`,`L1`,`[]`,`[]`] (UNDISCH (Q.SPECL [`env`,`mp`]
    (UNDISCH (Q.SPEC `L` CL_Model_coverA_cons))))) >>
  simp [CL_Verify_acvalWith_self] >> metis_tac [CL_Verify_acvalWith_self]
QED

(* Lean: ConLeche.Model.coverA_pend  Model_Cover.lean:720 *)
Theorem CL_Model_coverA_pend:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term) (ex:CL_Name list).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A) ==>
          (!(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
             c0 <> CL_ConstantInfo_ctorInfo cv nPc nF iT) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A /\
             CL_Model_CoverRel L env <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp)
               (FST mp') /\
             (CL_Model_LfpCover L env (SND mp) ex ==>
              CL_Model_LfpCover L <| consts := (c0 :: env.consts) ; tables := env.tables |> (SND mp')
                (CL_ConstantInfo_name c0 :: ex)))))
Proof
  rpt strip_tac >>
  cover_mp_tac (Q.SPECL [`c0`,`A`,`ex`,`CL_ConstantInfo_name c0::ex`]
    (UNDISCH (Q.SPECL [`env`,`mp`]
      (UNDISCH (Q.SPEC `L` CL_Model_coverA_cons))))) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.coverTo_pend  Model_Cover.lean:736 *)
Theorem CL_Model_coverTo_pend:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term) (ex:CL_Name list).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A) ==>
          (!(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
             c0 <> CL_ConstantInfo_ctorInfo cv nPc nF iT) ==>
          CL_Model_CoverTo L env mp ex <| consts := (c0 :: env.consts) ; tables := env.tables |>
            (CL_ConstantInfo_name c0 :: ex)))
Proof
  simp [CL_Model_CoverTo_def] >> metis_tac [CL_Model_coverA_pend]
QED

(* Lean: ConLeche.Model.coverTo_addLfp  Model_Cover.lean:746 *)
Theorem CL_Model_coverTo_addLfp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list) (ex':CL_Name list) (ex'':CL_Name list) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
             FST mp' = acval /\
             CL_Model_CoverRel L env env' (FST mp) (FST mp') /\
             (CL_Model_LfpCover L env (SND mp) ex ==> CL_Model_LfpCover L env' (SND mp') ex')) ==>
          (!(D:'V CL_Model_LfpDatum).
             CL_Model_LfpClause L acval D ==>
             CL_Model_LfpStored L env' D ==>
             CL_Model_LfpReads L acval env' D ==>
             CL_Model_LfpCtorReads L acval env' D ==>
             CL_Model_LfpCaps L env' D ==>
             ALL_DISTINCT D.names ==>
             LENGTH D.names = D.k ==>
             (!(mm:num).
                mm < D.k ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env' (CL_Model_LfpDatum_member D mm) =
                     SOME (CL_ConstantInfo_indInfo cv caps) ==>
                   caps.all = D.names)) ==>
             CL_Model_LfpOwn env' D ==>
             FILTER (\(x:CL_Name). ~MEM x D.names) ex' = ex'' ==>
             D.N = D.k ==>
             CL_Model_CoverTo L env mp ex env' ex'')))
Proof
  rpt strip_tac >> simp [CL_Model_CoverTo_def] >>
  qexists_tac `CL_Model_EnvModelM_addLfp L env' mp' D` >>
  PURE_REWRITE_TAC [CL_Model_EnvModelM_addLfp_def, FST, SND] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule (GEN_ALL cover_replace_lfp) >> TRY (qexists_tac `SND mp'`) >>
      qpat_assum `CL_Model_EnvModelM L env' _ _`
        (strip_assume_tac o PURE_REWRITE_RULE [CL_Model_EnvModelM_def]) >>
      gvs [] >> rpt strip_tac >> metis_tac []) >>
  strip_tac >>
  cover_mp_tac (Q.SPECL [`ex'`,`ex''`] (UNDISCH (Q.SPECL [`env'`,`mp'`]
    (UNDISCH (Q.SPEC `L` CL_Model_LfpCover_addLfp_to))))) >>
  simp [CL_Model_EnvModelM_addLfp_def] >> metis_tac []
QED
