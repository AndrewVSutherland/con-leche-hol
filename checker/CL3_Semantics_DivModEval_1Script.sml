Theory CL3_Semantics_DivModEval_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_EvalLemmas
  CL_Verify_Leaves_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_CoreDefs CL_Verify_Shift_2
  CLT_Kernel_Basis_Names CLT_Kernel_Env CL_Kernel_Expr_2 CLT_Kernel_CoreDefs CLT3_Kernel_Checker
  CLT_Verify_InferLeaves CLT_Verify_Shift CL_Verify_Shift_1 CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Core CL3_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.fvarLeaves_substConst0  Semantics_DivModEval.lean:30 *)
Theorem CL_Semantics_fvarLeaves_substConst0:
  !(n:CL_Name) (r:CL_Expr).
    ~CL_Expr_hasFvar r ==>
    (!(e:CL_Expr). CL_Expr_fvarLeaves (CL_Expr_substConst0 n r e) = CL_Expr_fvarLeaves e)
Proof
  rpt gen_tac >> strip_tac >>
  drule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >> strip_tac >>
  Induct >> simp [CL_Expr_substConst0_def, CL_Expr_fvarLeaves_def] >>
  rw [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Semantics.looseBVarsBounded_substConst0  Semantics_DivModEval.lean:47 *)
Theorem CL_Semantics_looseBVarsBounded_substConst0:
  !(n:CL_Name) (r:CL_Expr).
    CL_Expr_looseBVarsBounded 0 r ==>
    (!(e:CL_Expr) (k:num).
       CL_Expr_looseBVarsBounded k e ==> CL_Expr_looseBVarsBounded k (CL_Expr_substConst0 n r e))
Proof
  rpt gen_tac >> strip_tac >>
  `!k. CL_Expr_looseBVarsBounded k r` by
    metis_tac [CL_Expr_looseBVarsBounded_mono, ZERO_LESS_EQ] >>
  Induct >> simp [CL_Expr_substConst0_def, CL_Expr_looseBVarsBounded_def] >>
  rw [CL_Expr_looseBVarsBounded_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.natOpTyPinned_binaryE  Semantics_DivModEval.lean:66 *)
Theorem CL_Semantics_natOpTyPinned_binaryE:
  !(env:CL_Env) (n:CL_Name) (ty:CL_Expr).
    ~(n = CL_natPredName) ==>
    CL_natOpTyPinned env n ty ==>
    (?(cod:CL_Expr).
       ty =
         CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_forallE (CL_Expr_const CL_natName []) cod) /\
       CL_natOpCod env n cod)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `ty` >>
  TRY (rename1 `CL_natOpTyPinned _ _ (CL_Expr_forallE dom body)` >>
       Cases_on `body`) >>
  simp [CL_natOpTyPinned_def]
QED

(* Lean: ConLeche.Semantics.natOpCod_ble  Semantics_DivModEval.lean:89 *)
Theorem CL_Semantics_natOpCod_ble:
  !(env:CL_Env) (cod:CL_Expr).
    CL_natOpCod env CL_natBleName cod ==>
    cod = CL_Expr_const CL_boolName [] /\
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env CL_boolName = SOME ci /\
       (CL_ConstantInfo_toConstantVal ci).levelParams = [] /\
       (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_sort (CL_Level_succ CL_Level_zero))
Proof
  rpt gen_tac >> simp [CL_natOpCod_def] >>
  Cases_on `CL_Env_findQ env CL_boolName` >> simp [NULL_EQ]
QED

(* Lean: ConLeche.Semantics.divModCertApplied_mem2  Semantics_DivModEval.lean:109 *)
Theorem CL_Semantics_divModCertApplied_mem2:
  !(p:CL_Expr) (h1:CL_Expr) (h2:CL_Expr).
    ~CL_Expr_hasFvar p ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves (CL_divModCertApplied p [h1; h2])) ==>
       l = (0, CL_Expr_const CL_natName []) \/
       l = (1, CL_Expr_const CL_natName []) \/
       l = (2, h1) \/
       MEM l (CL_Expr_fvarLeaves h1) \/
       l = (3, h2) \/
       MEM l (CL_Expr_fvarLeaves h2))
Proof
  rpt gen_tac >> strip_tac >>
  drule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >> strip_tac >>
  simp [CL_divModCertApplied_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.divModCertApplied_mem1  Semantics_DivModEval.lean:128 *)
Theorem CL_Semantics_divModCertApplied_mem1:
  !(p:CL_Expr) (h1:CL_Expr).
    ~CL_Expr_hasFvar p ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves (CL_divModCertApplied p [h1])) ==>
       l = (0, CL_Expr_const CL_natName []) \/
       l = (1, CL_Expr_const CL_natName []) \/
       l = (2, h1) \/
       MEM l (CL_Expr_fvarLeaves h1))
Proof
  rpt gen_tac >> strip_tac >>
  drule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >> strip_tac >>
  simp [CL_divModCertApplied_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.dmLeavesOk  Semantics_DivModEval.lean:151 *)
Definition CL_Semantics_dmLeavesOk_def:
  (CL_Semantics_dmLeavesOk : CL_Expr -> bool) (e:CL_Expr) <=>
    EVERY
      (\(l:num # CL_Expr).
         FST l = 0 /\ SND l = CL_Expr_const CL_natName [] \/
         FST l = 1 /\ SND l = CL_Expr_const CL_natName [])
      (CL_Expr_fvarLeaves e)
End

(* Lean: ConLeche.Semantics.dmLeavesOk_mem  Semantics_DivModEval.lean:157 *)
Theorem CL_Semantics_dmLeavesOk_mem:
  !(e:CL_Expr).
    CL_Semantics_dmLeavesOk e ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves e) ==>
       l = (0, CL_Expr_const CL_natName []) \/ l = (1, CL_Expr_const CL_natName []))
Proof
  simp [CL_Semantics_dmLeavesOk_def, EVERY_MEM, FORALL_PROD]
QED

(* Lean: ConLeche.Semantics.dmLeavesOk_substConst0  Semantics_DivModEval.lean:174 *)
Theorem CL_Semantics_dmLeavesOk_substConst0:
  !(c:CL_Name) (value':CL_Expr) (e:CL_Expr).
    ~CL_Expr_hasFvar value' ==>
    CL_Semantics_dmLeavesOk e ==>
    CL_Semantics_dmLeavesOk (CL_Expr_substConst0 c value' e)
Proof
  simp [CL_Semantics_dmLeavesOk_def, CL_Semantics_fvarLeaves_substConst0]
QED

(* Lean: ConLeche.Semantics.dmLeavesOk_leavesBounded  Semantics_DivModEval.lean:182 *)
Theorem CL_Semantics_dmLeavesOk_leavesBounded:
  !(e:CL_Expr). CL_Semantics_dmLeavesOk e ==> CL_Expr_LeavesBounded e
Proof
  rw [CL_Expr_LeavesBounded_def] >>
  drule_all CL_Semantics_dmLeavesOk_mem >>
  strip_tac >> simp [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Semantics.dmFvar_wscoped  Semantics_DivModEval.lean:189 *)
Theorem CL_Semantics_dmFvar_wscoped:
  !(i:num) (ty:CL_Expr). i < 4 ==> CL_Expr_WScoped i ty ==> CL_Expr_WScoped 4 (CL_Expr_fvar i ty)
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Semantics.dmApp_wscoped  Semantics_DivModEval.lean:196 *)
Theorem CL_Semantics_dmApp_wscoped:
  !(d:num) (f:CL_Expr) (a:CL_Expr).
    CL_Expr_WScoped d f ==> CL_Expr_WScoped d a ==> CL_Expr_WScoped d (CL_Expr_app f a)
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Semantics.dmApplied2_frame  Semantics_DivModEval.lean:202 *)
Theorem CL_Semantics_dmApplied2_frame:
  !(p:CL_Expr) (a:CL_Expr) (b:CL_Expr).
    ~CL_Expr_hasFvar p ==>
    CL_Expr_looseBVarsBounded 0 p ==>
    CL_Expr_WScoped 2 a ==>
    CL_Expr_WScoped 3 b ==>
    CL_Expr_WScoped 4 (CL_divModCertApplied p [a; b]) /\
    CL_Expr_looseBVarsBounded 0 (CL_divModCertApplied p [a; b])
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule CL_Expr_WScoped_of_not_hasFvar >> strip_tac >>
  simp [CL_divModCertApplied_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Semantics.dmApplied1_frame  Semantics_DivModEval.lean:220 *)
Theorem CL_Semantics_dmApplied1_frame:
  !(p:CL_Expr) (a:CL_Expr).
    ~CL_Expr_hasFvar p ==>
    CL_Expr_looseBVarsBounded 0 p ==>
    CL_Expr_WScoped 2 a ==>
    CL_Expr_WScoped 4 (CL_divModCertApplied p [a]) /\
    CL_Expr_looseBVarsBounded 0 (CL_divModCertApplied p [a])
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule CL_Expr_WScoped_of_not_hasFvar >> strip_tac >>
  simp [CL_divModCertApplied_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Semantics.dmEvalV  Semantics_DivModEval.lean:237 *)
Definition CL_Semantics_dmEvalV_def:
  (CL_Semantics_dmEvalV : 'WW CL_SetTheory_ops -> (CL_Name -> 'WW) -> 'WW -> 'WW -> CL_Expr -> 'WW)
    (L:'WW CL_SetTheory_ops)
    (vall:CL_Name -> 'WW)
    (x:'WW)
    (y:'WW)
    (CL_Expr_const n _) =
    vall n /\
  (CL_Semantics_dmEvalV : 'WW CL_SetTheory_ops -> (CL_Name -> 'WW) -> 'WW -> 'WW -> CL_Expr -> 'WW)
    (L:'WW CL_SetTheory_ops)
    (vall:CL_Name -> 'WW)
    (x:'WW)
    (y:'WW)
    (CL_Expr_app f a) =
    CL_SetTheory_app L (CL_Semantics_dmEvalV L vall x y f) (CL_Semantics_dmEvalV L vall x y a) /\
  (CL_Semantics_dmEvalV : 'WW CL_SetTheory_ops -> (CL_Name -> 'WW) -> 'WW -> 'WW -> CL_Expr -> 'WW)
    (L:'WW CL_SetTheory_ops)
    (vall:CL_Name -> 'WW)
    (x:'WW)
    (y:'WW)
    (CL_Expr_fvar i _) =
    (if i = 0 then x else y) /\
  (CL_Semantics_dmEvalV : 'WW CL_SetTheory_ops -> (CL_Name -> 'WW) -> 'WW -> 'WW -> CL_Expr -> 'WW)
    (L:'WW CL_SetTheory_ops)
    (vall:CL_Name -> 'WW)
    (x:'WW)
    (y:'WW)
    _ =
    CL_SetTheory_pt L
End

(* Lean: ConLeche.Semantics.DivModClausesV  Semantics_DivModEval.lean:258 *)
Definition CL_Semantics_DivModClausesV_def:
  (CL_Semantics_DivModClausesV : 'V CL_SetTheory_ops -> (CL_Name -> 'V) -> CL_Name -> 'V -> 'V -> bool)
    (L:'V CL_SetTheory_ops)
    (vall:CL_Name -> 'V)
    (c:CL_Name)
    (x:'V)
    (y:'V) <=>
    let vT = vall CL_boolTrueName in
    let vF = vall CL_boolFalseName in
    let onee = CL_SetTheory_app L (vall CL_natSuccName) (vall CL_natZeroName) in
    let two = CL_SetTheory_app L (vall CL_natSuccName) onee in
    let ble2 = (\(a:'V) (b:'V). CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natBleName) a) b) in
    let op2 = (\(a:'V) (b:'V). CL_SetTheory_app L (CL_SetTheory_app L (vall c) a) b) in
    let sub2 = (\(a:'V) (b:'V). CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natSubName) a) b) in
    let add2 = (\(a:'V) (b:'V). CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natAddName) a) b) in
    let mul2 = (\(a:'V) (b:'V). CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natMulName) a) b) in
    let div2 = (\(a:'V) (b:'V). CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natDivName) a) b) in
    let mod2 = (\(a:'V) (b:'V). CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natModName) a) b) in
    if c = CL_natGcdName then
      (ble2 onee x = vT ==> op2 x y = op2 (mod2 y x) x) /\ (ble2 onee x = vF ==> op2 x y = y)
    else if c = CL_natShiftLeftName then
      (ble2 onee y = vT ==> op2 x y = op2 (mul2 two x) (sub2 y onee)) /\ (ble2 onee y = vF ==> op2 x y = x)
    else if c = CL_natShiftRightName then
      (ble2 onee y = vT ==> op2 x y = div2 (op2 x (sub2 y onee)) two) /\ (ble2 onee y = vF ==> op2 x y = x)
    else if c = CL_natLandName then
      (ble2 onee x = vT ==>
       op2 x y = add2 (mul2 two (op2 (div2 x two) (div2 y two))) (mul2 (mod2 x two) (mod2 y two))) /\
      (ble2 onee x = vF ==> op2 x y = vall CL_natZeroName)
    else if c = CL_natLorName then
      (ble2 onee x = vT ==>
       op2 x y =
         add2 (mul2 two (op2 (div2 x two) (div2 y two)))
           (sub2 (add2 (mod2 x two) (mod2 y two)) (mul2 (mod2 x two) (mod2 y two)))) /\
      (ble2 onee x = vF ==> op2 x y = y)
    else if c = CL_natXorName then
      (ble2 onee x = vT ==>
       op2 x y = add2 (mul2 two (op2 (div2 x two) (div2 y two))) (mod2 (add2 (mod2 x two) (mod2 y two)) two)) /\
      (ble2 onee x = vF ==> op2 x y = y)
    else
      (ble2 y x = vT ==>
       ble2 onee y = vT ==>
       op2 x y =
         (if c = CL_natDivName then
            CL_SetTheory_app L (vall CL_natSuccName) (op2 (sub2 x y) y)
          else
            op2 (sub2 x y) y)) /\
      (ble2 y x = vF ==> op2 x y = (if c = CL_natDivName then vall CL_natZeroName else x)) /\
      (ble2 onee y = vF ==> op2 x y = (if c = CL_natDivName then vall CL_natZeroName else x))
End

(* Lean: ConLeche.Semantics.divModClausesV_divmod  Semantics_DivModEval.lean:316 *)
Theorem CL_Semantics_divModClausesV_divmod:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vall:CL_Name -> 'V) (c:CL_Name) (x:'V) (y:'V).
       c = CL_natDivName \/ c = CL_natModName ==>
       CL_Semantics_DivModClausesV L vall c x y ==>
       (CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natBleName) y) x = vall CL_boolTrueName ==>
        CL_SetTheory_app L
          (CL_SetTheory_app L (vall CL_natBleName)
             (CL_SetTheory_app L (vall CL_natSuccName) (vall CL_natZeroName)))
          y =
          vall CL_boolTrueName ==>
        CL_SetTheory_app L (CL_SetTheory_app L (vall c) x) y =
          (if c = CL_natDivName then
             CL_SetTheory_app L (vall CL_natSuccName)
               (CL_SetTheory_app L
                  (CL_SetTheory_app L (vall c)
                     (CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natSubName) x) y))
                  y)
           else
             CL_SetTheory_app L
               (CL_SetTheory_app L (vall c)
                  (CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natSubName) x) y))
               y)) /\
       (CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natBleName) y) x = vall CL_boolFalseName ==>
        CL_SetTheory_app L (CL_SetTheory_app L (vall c) x) y =
          (if c = CL_natDivName then vall CL_natZeroName else x)) /\
       (CL_SetTheory_app L
          (CL_SetTheory_app L (vall CL_natBleName)
             (CL_SetTheory_app L (vall CL_natSuccName) (vall CL_natZeroName)))
          y =
          vall CL_boolFalseName ==>
        CL_SetTheory_app L (CL_SetTheory_app L (vall c) x) y =
          (if c = CL_natDivName then vall CL_natZeroName else x)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  fs [CL_Semantics_DivModClausesV_def, CL_natDivName_def, CL_natModName_def,
      CL_natGcdName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def,
      CL_natLandName_def, CL_natLorName_def, CL_natXorName_def, CL_Str_11]
QED
