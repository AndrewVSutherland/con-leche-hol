Theory CL3_Verify_Cached_NestPosC_9
Ancestors
  list indexedLists rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Shift_1 CLT_Verify_Shift CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error
  CLT3_Kernel_Inductives_FieldTele CLT_Kernel_Env CLT3_Kernel_CheckerBase CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.frameHoles  Verify_Cached_NestPosC.lean:379 *)
Definition CL_Cached_frameHoles_def:
  (CL_Cached_frameHoles : num -> (CL_Name # CL_Expr) list -> CL_Expr list) (hi:num)
    (grp:(CL_Name # CL_Expr) list) =
    MAPi (\(i:num) (x:CL_Name # CL_Expr). let (_, (ty:CL_Expr)) = x in CL_Expr_fvar (hi + i) ty) grp
End

(* Lean: ConLeche.Cached.frameHoles_wscoped  Verify_Cached_NestPosC.lean:383 *)
Theorem CL_Cached_frameHoles_wscoped:
  !(grp:(CL_Name # CL_Expr) list) (hi:num).
    (!(x:CL_Name # CL_Expr). MEM x grp ==> CL_Expr_WScoped hi (SND x)) ==>
    CL_Cached_AllWS (hi + LENGTH grp) (CL_Cached_frameHoles hi grp)
Proof
  rw [CL_Cached_AllWS_def, CL_Cached_frameHoles_def, MEM_MAPi,
      ELIM_UNCURRY] >>
  simp [CL_Expr_WScoped_def] >>
  irule CL_Expr_WScoped_mono >> qexists_tac `hi` >> simp [] >>
  `MEM (EL i grp) grp` by (irule EL_MEM >> simp []) >>
  first_x_assum (qspec_then `EL i grp` mp_tac) >> simp []
QED

(* Lean: ConLeche.Cached.nestFrame_eq  Verify_Cached_NestPosC.lean:392 *)
Theorem CL_Cached_nestFrame_eq_CheckM:
  !(ctx:CL_NestCtx) (ops:CL_CheckerOps_CheckM) (env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (grp:(CL_Name # CL_Expr) list) (st:CL_NestState).
    CL_nestFrame_CheckM ctx ops env rec prog hi us ds nPc grp st =
      CL_Except_bind (CL_familyKeyChecks_CheckM ops env ctx.findQ hi us ds (MAP (\(x:CL_Name # CL_Expr). FST x) grp)) (\(xr:unit).
      let prog' = REVERSE
              (MAPi
                 (\(x:num) (x1:CL_Name # CL_Expr).
                    let ((c:CL_Name), (ty:CL_Expr)) = x1 in
                    (<| key := (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders ty)) |> : CL_NestHole))
                 grp) ++
              prog in
      CL_Except_bind (CL_nestGroupCtors_CheckM ctx nPc (MAP (\(x:CL_Name # CL_Expr). FST x) grp)) (\(ctors:(CL_ConstantVal # num) list).
      CL_Except_bind (CL_nestCtors_CheckM ctx ops env (\(x:CL_Expr). rec) prog' (hi + LENGTH grp) us ds
           (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
           (CL_Cached_frameHoles hi grp)
           ctors
           st) (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
      let (_, (st1:CL_NestState)) = xx in CL_Except_ok st1)))
Proof
  simp [CL_nestFrame_CheckM_def, CL_Cached_frameHoles_def]
QED

Theorem CL_Cached_nestFrame_eq_CheckCM:
  !(ctx:CL_NestCtx) (ops:CL_CheckerOps) (env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (grp:(CL_Name # CL_Expr) list) (st:CL_NestState).
    CL_nestFrame_CheckCM ctx ops env rec prog hi us ds nPc grp st =
      CL_StateT_bind (CL_familyKeyChecks_CheckCM ops env ctx.findQ hi us ds (MAP (\(x:CL_Name # CL_Expr). FST x) grp)) (\(xr:unit).
      let prog' = REVERSE
              (MAPi
                 (\(x:num) (x1:CL_Name # CL_Expr).
                    let ((c:CL_Name), (ty:CL_Expr)) = x1 in
                    (<| key := (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders ty)) |> : CL_NestHole))
                 grp) ++
              prog in
      CL_StateT_bind (CL_nestGroupCtors ctx nPc (MAP (\(x:CL_Name # CL_Expr). FST x) grp)) (\(ctors:(CL_ConstantVal # num) list).
      CL_StateT_bind (CL_nestCtors_CheckCM ctx ops env (\(x:CL_Expr). rec) prog' (hi + LENGTH grp) us ds
           (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
           (CL_Cached_frameHoles hi grp)
           ctors
           st) (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
      let (_, (st1:CL_NestState)) = xx in CL_StateT_pure st1)))
Proof
  simp [CL_nestFrame_CheckCM_def, CL_Cached_frameHoles_def]
QED
