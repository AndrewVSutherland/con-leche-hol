Theory CL3_Model_Inductives_BlockCover_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps
  CLT3_Kernel_Env CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockCover_2
  CL3_Model_Inductives_BlockCover_3 CL3_Model_Inductives_BlockCover_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem block_filter_names:
  !xs f nm g.
    (!x. MEM x xs ==> f (nm x) = SOME (g x)) ==>
    CL_List_filterMap f (MAP nm xs) = MAP g xs
Proof
  Induct >> simp [CL_List_filterMap_def] >>
  rpt strip_tac >> simp [CL_List_filterMap_def] >> res_tac >> simp []
QED

Theorem block_nest_pick:
  !xs caps n.
    (case MAP (\x. (FST x,n,SND x)) xs of
       [] => SOME (caps.nparams, [])
     | (_, (nPc, _)) :: _ =>
         SOME (nPc, MAP (\x. (FST x,SND (SND x)))
                        (MAP (\x. (FST x,n,SND x)) xs))) =
    SOME ((if xs = [] then caps.nparams else n),xs)
Proof
  Cases >> simp [MAP_MAP_o,o_DEF,MAP_ID_I]
QED

Theorem block_nest_lookup:
  !env nm cv caps xs n.
    CL_Env_findQ env nm = SOME (CL_ConstantInfo_indInfo cv caps) /\
    caps.ctors = MAP (\x. (FST x).name) xs /\
    (!x. MEM x xs ==>
         CL_Env_findQ env (FST x).name =
           SOME (CL_ConstantInfo_ctorInfo (FST x) n (SND x) nm) /\
         ?bs body us.
           CL_Expr_stripPis (n + SND x) (FST x).type = SOME (bs,body) /\
           CL_Expr_getAppFn body = CL_Expr_const nm us) ==>
    CL_nestContainer (CL_Model_envCtx env) nm =
      SOME ((if xs = [] then caps.nparams else n),xs)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_nestContainer_def,CL_Model_envCtx_def] >>
  `CL_List_filterMap
       (\a. case CL_Env_findQ env a of NONE => NONE | SOME v => CL_nestCtorEntry nm v)
       (MAP (\x. (FST x).name) xs) = MAP (\x. (FST x,n,SND x)) xs` by
    (irule block_filter_names >> rpt strip_tac >> res_tac >>
     simp [CL_nestCtorEntry_def]) >>
  simp [block_nest_pick]
QED

(* Lean: ConLeche.Model.blockLfpOwn  Model_Inductives_BlockCover.lean:271 *)
Theorem CL_Model_blockLfpOwn:
  !(envC:CL_Env) (d:'V CL_Model_BlockData) (memberCtors:(CL_ConstantVal # num) list list) (lps:CL_Name list).
    (!(c:num). d.ctorsM c = CL_List_getD memberCtors c []) ==>
    (!(m:num).
       m < d.k ==>
       (!(ctor:CL_ConstantVal # num).
          MEM ctor (CL_List_getD memberCtors m []) ==>
          (?(bs:CL_Expr list) (body:CL_Expr) (us:CL_Level list).
             CL_Expr_stripPis (d.nP + SND ctor) (FST ctor).type = SOME (bs, body) /\
             CL_Expr_getAppFn body = CL_Expr_const (CL_Model_BlockData_memberName d m) us))) ==>
    (!(m:num).
       m < d.k ==>
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ envC (CL_Model_BlockData_memberName d m) = SOME (CL_ConstantInfo_indInfo cv caps) /\
          caps.nparams = d.nP /\
          cv.levelParams = lps /\
          caps.ctors = MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_List_getD memberCtors m []))) ==>
    ALL_DISTINCT lps ==>
    (!(psi:CL_Name -> num). LENGTH (CL_Model_BlockData_params d psi) = d.nP) ==>
    (!(c:num).
       c < d.k ==>
       (!(j:num) (ctor:CL_ConstantVal # num).
          oEL j (d.ctorsM c) = SOME ctor ==>
          CL_Env_findQ envC (FST ctor).name =
            SOME (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) (CL_Model_BlockData_memberName d c)))) ==>
    (!(m:num).
       m < d.k ==>
       (!(ctor:CL_ConstantVal # num).
          MEM ctor (CL_List_getD memberCtors m []) ==>
          (?(bs:CL_Expr list) (args:CL_Expr list).
             CL_Expr_stripPis (d.nP + SND ctor) (FST ctor).type =
               SOME
                 (bs,
                  CL_Expr_mkAppN
                    (CL_Expr_const (CL_Model_BlockData_memberName d m)
                       (MAP CL_Level_param (FST ctor).levelParams))
                    args) /\
             (!(psi:CL_Name -> num). LENGTH args = d.nP + LENGTH (CL_Model_BlockData_IdsM d m psi))))) ==>
    CL_Model_LfpOwn envC (CL_Model_BlockData_toLfp d)
Proof
  rpt gen_tac >> disch_tac >> rpt disch_tac >>
  qpat_x_assum `!c. d.ctorsM c = _`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  `!c x. c < d.k /\ MEM x (d.ctorsM c) ==>
         CL_Env_findQ envC (FST x).name =
           SOME (CL_ConstantInfo_ctorInfo (FST x) d.nP (SND x)
                    (CL_Model_BlockData_memberName d c))` by
    (simp [MEM_EL] >> metis_tac [oEL_EQ_EL]) >>
  `!c. c < d.k ==>
       CL_nestContainer (CL_Model_envCtx envC) (CL_Model_BlockData_memberName d c) =
       SOME (d.nP,d.ctorsM c)` by
    (rpt strip_tac >>
     qpat_x_assum `!m. _ ==> ?cv caps. _` (qspec_then `c` mp_tac) >>
     impl_tac >- simp [] >> strip_tac >>
     qspecl_then [`envC`,`CL_Model_BlockData_memberName d c`,`cv`,`caps`,
                   `d.ctorsM c`,`d.nP`] mp_tac block_nest_lookup >>
     impl_tac >- (simp [] >> metis_tac []) >> simp []) >>
  simp [CL_Model_LfpOwn_def,CL_Model_BlockData_toLfp_def,
        CL_Model_LfpDatum_member_def,GSYM CL_Model_BlockData_memberName_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> qexists_tac `CL_Model_BlockData_memberName d c` >>
      `MEM (EL j (d.ctorsM c)) (d.ctorsM c)` by metis_tac [MEM_EL] >>
      `oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))` by simp [oEL_EQ_EL] >>
      simp [CL_List_getD_def,CL_Option_getD_def] >> metis_tac [])
  >- (rpt strip_tac >> res_tac >> gvs [] >> metis_tac [])
  >- (metis_tac [])
  >- (rpt strip_tac >>
      `MEM (EL j (d.ctorsM c)) (d.ctorsM c)` by metis_tac [MEM_EL] >>
      `oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))` by simp [oEL_EQ_EL] >>
      qexistsl_tac [`FST (EL j (d.ctorsM c))`,`(d:'V CL_Model_BlockData).nP`,`SND (EL j (d.ctorsM c))`,
                    `CL_Model_BlockData_memberName d c`] >>
      simp [CL_List_getD_def,CL_Option_getD_def] >>
      qpat_x_assum `!m. _ ==> !ctor. _ ==> ?bs args. _`
        (qspec_then `c` mp_tac) >>
      impl_tac >- simp [] >>
      disch_then (qspec_then `EL j (d.ctorsM c)` mp_tac) >>
      impl_tac >- simp [] >>
      disch_then (ACCEPT_TAC o ONCE_REWRITE_RULE [ADD_COMM]))
QED
