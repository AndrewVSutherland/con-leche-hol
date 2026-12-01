Theory CL3_Verify_Inductives_BlockWF_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Verify_EnvWF CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_SumInstall CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_BlockWF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockwf_resolve_mono[local]:
  (!n. IS_SOME (CL_Env_findQ envA n) ==> IS_SOME (CL_Env_findQ envB n)) ==>
  !e. CL_Expr_constsResolve envA e ==> CL_Expr_constsResolve envB e
Proof
  strip_tac >> Induct >> simp [CL_Expr_constsResolve_def] >>
  rpt strip_tac >> res_tac >> gvs [] >>
  rename1 `CL_Expr_constsResolve _ (CL_Expr_lit l)` >> Cases_on `l` >>
  gvs [CL_Expr_constsResolve_def] >> res_tac
QED

(* Lean: ConLeche.TableWF.mono  Verify_Inductives_BlockWF.lean:310 *)
Theorem CL_TableWF_mono:
  !(envA:CL_Env) (envB:CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ envA n) ==> IS_SOME (CL_Env_findQ envB n)) ==>
    (!(t:CL_ProjTable). CL_TableWF envA t ==> CL_TableWF envB t)
Proof
  rw [CL_TableWF_def] >> metis_tac [blockwf_resolve_mono]
QED

(* Lean: ConLeche.find?_cons_mono  Verify_Inductives_BlockWF.lean:320 *)
Theorem CL_findQ_cons_mono:
  !(c:CL_ConstantInfo) (c':CL_ConstantInfo) (envA:CL_Env) (envB:CL_Env).
    CL_ConstantInfo_name c = CL_ConstantInfo_name c' ==>
    (!(n:CL_Name). IS_SOME (CL_Env_findQ envA n) ==> IS_SOME (CL_Env_findQ envB n)) ==>
    (!(n:CL_Name).
       IS_SOME (CL_Env_findQ <| consts := (c :: envA.consts) ; tables := envA.tables |> n) ==>
       IS_SOME (CL_Env_findQ <| consts := (c' :: envB.consts) ; tables := envB.tables |> n))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  fs [CL_Env_findQ_def, FIND_thm] >> rw [] >> metis_tac []
QED

(* Lean: ConLeche.consBlockRecsR  Verify_Inductives_BlockWF.lean:344 *)
Definition CL_consBlockRecsR_def:
  (CL_consBlockRecsR : (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) -> CL_BlockShape -> num -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> CL_Env -> CL_Env)
    (R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (q:CL_BlockShape)
    _
    []
    (env:CL_Env) =
    env /\
  (CL_consBlockRecsR : (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) -> CL_BlockShape -> num -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> CL_Env -> CL_Env)
    (R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (q:CL_BlockShape)
    (m:num)
    ((r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) ::
       (rest:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list))
    (env:CL_Env) =
    CL_consBlockRecsR R q (m + 1) rest
      <| consts := (CL_ConstantInfo_recInfo (FST r) (CL_BlockShape_majorIdxAt q m)
                    (CL_BlockShape_rulePrefixAt q m)
                    (FST (R m r))
                    (SND (R m r)) ::
                    env.consts) ;
         tables := env.tables |>
End

(* Lean: ConLeche.consBlockRecsR_tables  Verify_Inductives_BlockWF.lean:354 *)
Theorem CL_consBlockRecsR_tables:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env).
    (CL_consBlockRecsR R q m rs env).tables = env.tables
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `rs` >> simp [CL_consBlockRecsR_def]
QED

(* Lean: ConLeche.consBlockRecsBare_tables  Verify_Inductives_BlockWF.lean:363 *)
Theorem CL_consBlockRecsBare_tables:
  !(q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # num) list) (env:CL_Env).
    (CL_consBlockRecsBare q m rs env).tables = env.tables
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `rs` >> simp [CL_consBlockRecsBare_def] >>
  rpt gen_tac >> rename1 `CL_consBlockRecsBare _ _ (r::rs) _` >>
  PairCases_on `r` >> simp [CL_consBlockRecsBare_def]
QED

(* Lean: ConLeche.sumRulesR  Verify_Inductives_BlockWF.lean:370 *)
Definition CL_sumRulesR_def:
  (CL_sumRulesR : num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (x:num)
    (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) =
    (F, CL_sumRules (SND (SND (SND r))) (FST (SND r)))
End

(* Lean: ConLeche.consBlockRecs_eq_R  Verify_Inductives_BlockWF.lean:376 *)
Theorem CL_consBlockRecs_eq_R:
  !(q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env).
    CL_consBlockRecs q m rs env = CL_consBlockRecsR CL_sumRulesR q m rs env
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `rs` >- simp [CL_consBlockRecs_def, CL_consBlockRecsR_def] >>
  rpt gen_tac >> rename1 `CL_consBlockRecs _ _ (r::rs) _` >>
  PairCases_on `r` >> simp [CL_consBlockRecs_def, CL_consBlockRecsR_def, CL_sumRulesR_def]
QED

(* Lean: ConLeche.RecRulesShape  Verify_Inductives_BlockWF.lean:386 *)
Definition CL_RecRulesShape_def:
  (CL_RecRulesShape : (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire) -> bool)
    (R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire) <=>
    !(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
      oEL j rs = SOME r ==>
      (!(rl:CL_RecRule).
         MEM rl (SND (R j r)) ==>
         (?(i:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
            oEL i (SND (SND (SND r))) = SOME ctor /\
            oEL i (FST (SND r)) = SOME rhs /\
            rl =
              (<| ctor := (FST ctor).name ; nfields := SND ctor ; fire := fireOf j r ; rhs := rhs |> : CL_RecRule)))
End

(* Lean: ConLeche.find?_consBlockRecsR_le  Verify_Inductives_BlockWF.lean:400 *)
Theorem CL_findQ_consBlockRecsR_le:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env) (n:CL_Name).
    IS_SOME (CL_Env_findQ env n) ==> IS_SOME (CL_Env_findQ (CL_consBlockRecsR R q m rs env) n)
Proof
  rpt gen_tac >> qid_spec_tac `n` >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `rs` >> simp [CL_consBlockRecsR_def] >>
  rpt strip_tac >> first_x_assum irule >>
  fs [CL_Env_findQ_def, FIND_thm] >> rw []
QED

(* Lean: ConLeche.find?_consBlockRecsR_of_bare  Verify_Inductives_BlockWF.lean:416 *)
Theorem CL_findQ_consBlockRecsR_of_bare:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envA:CL_Env) (envB:CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ envA n) ==> IS_SOME (CL_Env_findQ envB n)) ==>
    (!(n:CL_Name).
       IS_SOME
         (CL_Env_findQ
            (CL_consBlockRecsBare q m
               (MAP
                  (\(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                     (FST r, FST (SND (SND r))))
                  rs)
               envA)
            n) ==>
       IS_SOME (CL_Env_findQ (CL_consBlockRecsR R q m rs envB) n))
Proof
  rpt gen_tac >> qid_spec_tac `envB` >> qid_spec_tac `envA` >> qid_spec_tac `m` >>
  Induct_on `rs` >> simp [CL_consBlockRecsBare_def, CL_consBlockRecsR_def] >>
  rpt strip_tac >> last_x_assum irule >>
  qmatch_asmsub_abbrev_tac `CL_consBlockRecsBare _ _ _ ea` >>
  qexists_tac `ea` >> simp [] >>
  unabbrev_all_tac >>
  fs [CL_Env_findQ_def, FIND_thm, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  rw []
QED

(* Lean: ConLeche.mem_consBlockRecsR  Verify_Inductives_BlockWF.lean:438 *)
Theorem CL_mem_consBlockRecsR:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env) (c:CL_ConstantInfo).
    MEM c (CL_consBlockRecsR R q m rs env).consts ==>
    MEM c env.consts \/
    (?(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL j rs = SOME r /\
       c =
         CL_ConstantInfo_recInfo (FST r) (CL_BlockShape_majorIdxAt q (m + j))
           (CL_BlockShape_rulePrefixAt q (m + j))
           (FST (R (m + j) r))
           (SND (R (m + j) r)))
Proof
  rpt gen_tac >> qid_spec_tac `c` >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `rs` >> simp [CL_consBlockRecsR_def] >>
  rpt gen_tac >> disch_tac >> first_x_assum (drule_then mp_tac) >>
  simp [] >> strip_tac
  >- (disj2_tac >> qexists_tac `0` >> simp [oEL_def])
  >- simp []
  >> disj2_tac >> qexists_tac `SUC j` >> qexists_tac `r` >>
  fs [oEL_def, GSYM ADD1, ADD_CLAUSES]
QED
