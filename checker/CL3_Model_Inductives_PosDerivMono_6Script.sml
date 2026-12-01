Theory CL3_Model_Inductives_PosDerivMono_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Model_Rules_Inputs CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT3_Kernel_Env CLT_Model_Rules_Motive CL_Model_Rules_Sound_2 CLT_Semantics_Sat CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_CheckerBase CLT_Verify_Denote CL3_Model_CtxOkP_1
  CL3_Kernel_TypeChecker_1 CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Kernel_CheckerBase_1 CL3_Verify_Rules_Bridge_1 CL3_Model_Inductives_PosDerivMono_1
  CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3 CL3_Model_Inductives_PosDerivMono_4
  CL3_Model_Inductives_PosDerivMono_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.mono_of_whnf  Model_Inductives_PosDerivMono.lean:225 *)
Theorem CL_Model_mono_of_whnf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(FF:num) (dep:num) (e:CL_Expr) (w:CL_Expr).
          (CL_fueledOps CL_CheckMode_verified FF).whnf env dep e = CL_Except_ok w ==>
          CL_Model_Rules_Frame dep e ==>
          (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term) (R:(num -> 'V) -> (num -> 'V) -> bool).
             CL_Model_CtxOkP L env (FST mp) phi dep Deltaa e ==>
             CL_Verify_denote (FST mp) env phi dep e = SOME ea ==>
             CL_Model_Rules_GradedTy L Deltaa ea ==>
             (!(rho:num -> 'V) (rho':num -> 'V).
                R rho rho' ==> CL_Semantics_Sat L Deltaa rho /\ CL_Semantics_Sat L Deltaa rho') ==>
             (CL_Model_Rules_Frame dep w ==>
              CL_Model_CtxOkP L env (FST mp) phi dep Deltaa w ==>
              (!(wa:CL_Term_Term).
                 CL_Verify_denote (FST mp) env phi dep w = SOME wa ==>
                 CL_Model_Rules_GradedTy L Deltaa wa ==>
                 CL_Semantics_MonoOn L R wa)) ==>
             CL_Semantics_MonoOn L R ea)))
Proof
  rpt (gen_tac ORELSE strip_tac) >>
  `CL_Rules_Red env dep e w` by
    (fs [CL_fueledOps_def] >> metis_tac [CL_Rules_whnf_bridge]) >>
  `CL_Model_CtxOk L env (FST mp) phi dep Deltaa e` by
    metis_tac [CL_Model_CtxOkP_toCtxOk] >>
  `CL_Model_Rules_Frame dep w /\ CL_Model_Rules_LeavesSub w e /\
   ?wa. CL_Verify_denote (FST mp) env phi dep w = SOME wa /\
        CL_Model_Rules_GradedTy L Deltaa wa /\
        (!rho. CL_Semantics_Sat L Deltaa rho ==>
               CL_Semantics_interp L rho ea = CL_Semantics_interp L rho wa)` by
    metis_tac [CL_Model_Rules_red_sound_ty] >>
  `CL_Model_CtxOkP L env (FST mp) phi dep Deltaa w` by
    metis_tac [CL_Model_CtxOkP_of_subset, CL_Model_Rules_LeavesSub_def] >>
  `CL_Semantics_MonoOn L R wa` by metis_tac [] >>
  qpat_x_assum `CL_SetTheory L` (fn hl =>
    mp_tac (Q.SPECL [`R`, `CL_Semantics_Sat L Deltaa`]
      (MATCH_MP CL_Semantics_MonoOn_of_eqOn hl))) >>
  impl_tac >- metis_tac [] >>
  disch_then (qspecl_then [`ea`, `wa`] mp_tac) >>
  simp []
QED
