Theory CLT3_Cached_Justify
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CheckerC CLT3_Cached_ExprOpsC CLT3_Cached_IndPass CLT3_Cached_Needs CLT3_Cached_ParsedC CLT3_Cached_StateC CLT3_Kernel_Basis CLT3_Kernel_Basis_Names CLT3_Kernel_Canon CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Name CLT3_Kernel_NatOpPinSet CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.Solution  ConLeche/Cached/Justify.lean:128-133 *)
Datatype:
  CL_Cached_Solution = <|
    idx : CL_FEnv ;
    mates : (CL_Name |-> CL_Name list)
  |>
End

(* Lean: ConLeche.Cached.builtinAxiomName  ConLeche/Cached/Justify.lean:47-51 *)
Definition CL_Cached_builtinAxiomName_def:
  CL_Cached_builtinAxiomName n <=>
    (((((n = CL_propextName \/ n = CL_choiceName) \/ n = CL_quotSoundName) \/ n = CL_sorryAxName) \/
      n = CL_trustCompilerName) \/
     n = CL_ofReduceNatName) \/
    n = CL_ofReduceBoolName
End

(* Lean: ConLeche.Cached.justifiable  ConLeche/Cached/Justify.lean:69-77 *)
Definition CL_Cached_justifiable_def:
  CL_Cached_justifiable (CL_Declaration_axiomDecl cv) =
    (if (CL_Cached_builtinAxiomName cv.name \/ CL_natOpName cv.name) \/ MEM cv.name CL_reduceOpNames then
       NONE
     else
       SOME cv) /\
  CL_Cached_justifiable _ = NONE
End

(* Lean: ConLeche.Cached.entryNeeds  ConLeche/Cached/Justify.lean:148-161 *)
Definition CL_Cached_entryNeeds_def:
  CL_Cached_entryNeeds mates (findT:CL_Name -> CL_ProjTable option) ci =
    let x = CL_Cached_NeedsSt_const (FEMPTY, []) ci in
    let x1 = (case ci of
             CL_ConstantInfo_indInfo _ caps =>
                 CL_Cached_NeedsSt_names x (caps.ctors ++ MAP (\m. CL_Name_str m (CL_Str "rec")) caps.all)
           | _ => x) in
    let x2 = CL_Cached_NeedsSt_names x1 (CL_HashMap_getD mates (CL_ConstantInfo_toConstantVal ci).name []) in
    case findT (CL_ConstantInfo_toConstantVal ci).name of
      SOME (t:CL_ProjTable) => SND (CL_Cached_NeedsSt_table x2 t)
    | NONE => SND x2
End

(* Lean: ConLeche.Cached.levelsRenaming  ConLeche/Cached/Justify.lean:81-83 *)
Definition CL_Cached_levelsRenaming_def:
  (CL_Cached_levelsRenaming : CL_Name list -> CL_Name list -> bool) ps ps' <=>
    (LENGTH ps = LENGTH ps' /\ ALL_DISTINCT ps) /\ ALL_DISTINCT ps'
End

(* Lean: ConLeche.Cached.copyB  ConLeche/Cached/Justify.lean:105-115 *)
Definition CL_Cached_copyB_def:
  CL_Cached_copyB ci' ci <=>
    let ps = (CL_ConstantInfo_toConstantVal ci).levelParams in
    if ps = (CL_ConstantInfo_toConstantVal ci').levelParams then
      CL_ConstantInfo_beqP ci ci'
    else
      ((CL_ConstantInfo_isStmtKind ci' /\
        ~MEM (CL_ConstantInfo_toConstantVal ci').name CL_reservedBasisNames) /\
       CL_Cached_levelsRenaming (CL_ConstantInfo_toConstantVal ci').levelParams ps) /\
      CL_ConstantInfo_beqP (CL_ConstantInfo_atLpsC ci' ps) ci
End

(* Lean: ConLeche.Cached.refinesB  ConLeche/Cached/Justify.lean:117-126 *)
Definition CL_Cached_refinesB_def:
  CL_Cached_refinesB ci ci' <=>
    CL_Cached_copyB ci' ci \/
    (case ci of
       CL_ConstantInfo_axiomInfo _ =>
           (CL_ConstantInfo_isStmtKind ci' /\
            ~MEM (CL_ConstantInfo_toConstantVal ci').name CL_reduceOpNames) /\
           CL_Cached_copyB (CL_ConstantInfo_axiomInfo (CL_ConstantInfo_toConstantVal ci')) ci
     | _ => F)
End

(* Lean: ConLeche.ProjTable.beqP  ConLeche/Cached/Justify.lean:93-97 *)
Definition CL_ProjTable_beqP_def:
  CL_ProjTable_beqP (a:CL_ProjTable) (b:CL_ProjTable) <=>
    ((((a.structName = b.structName /\ a.levelParams = b.levelParams) /\ a.numParams = b.numParams) /\
      a.ctor = b.ctor) /\
     a.numFields = b.numFields) /\
    a.bodies = b.bodies
End

(* Lean: ConLeche.Cached.tableBeqP  ConLeche/Cached/Justify.lean:99-103 *)
Definition CL_Cached_tableBeqP_def:
  (CL_Cached_tableBeqP NONE NONE <=> T) /\
  (CL_Cached_tableBeqP (SOME (a:CL_ProjTable)) (SOME (b:CL_ProjTable)) <=> CL_ProjTable_beqP a b) /\
  (CL_Cached_tableBeqP _ _ <=> F)
End

(* Lean: ConLeche.Cached.coneGo  ConLeche/Cached/Justify.lean:163-183 *)
Definition CL_Cached_coneGo_def:
  CL_Cached_coneGo (J:CL_Cached_Solution) find (findT:CL_Name -> CL_ProjTable option) fuel seen [] = NONE /\
  CL_Cached_coneGo (J:CL_Cached_Solution) find (findT:CL_Name -> CL_ProjTable option) fuel seen (n :: work) =
    (if n IN FDOM seen then
       CL_Cached_coneGo J find findT fuel seen work
     else
       case fuel of
         0 => SOME n
       | SUC fuel1 =>
             (case (find n, CL_FEnv_findQ J.idx n) of
                (SOME ci, SOME ci') =>
                    (if CL_Cached_refinesB ci ci' /\
                        CL_Cached_tableBeqP (findT n) (CL_FEnv_findTableQ J.idx n) then
                       CL_Cached_coneGo J find findT fuel1 (seen |+ (n, ()))
                         (CL_Cached_entryNeeds J.mates findT ci ++ work)
                     else
                       SOME n)
              | (_, _) => SOME n))
Termination
  WF_REL_TAC ‘inv_image (measure I LEX measure I) (\(J, find, findT, fuel, seen, work). (fuel, LENGTH work))’ >> rw []
End

(* Lean: ConLeche.Cached.sameCvUpToLevels  ConLeche/Cached/Justify.lean:85-91 *)
Definition CL_Cached_sameCvUpToLevels_def:
  CL_Cached_sameCvUpToLevels (cv:CL_ConstantVal) (cv':CL_ConstantVal) <=>
    if cv.levelParams = cv'.levelParams then
      CL_ConstantVal_beqP cv cv'
    else
      CL_Cached_levelsRenaming cv.levelParams cv'.levelParams /\
      CL_ConstantVal_beqP (CL_ConstantVal_atLpsC cv' cv.levelParams) cv
End

(* Lean: ConLeche.Cached.justifyWhy  ConLeche/Cached/Justify.lean:185-196 *)
Definition CL_Cached_justifyWhy_def:
  CL_Cached_justifyWhy (J:CL_Cached_Solution) (fe:CL_FEnv) (cv:CL_ConstantVal) =
    case CL_FEnv_findQ J.idx cv.name of
      NONE => SOME (I (CL_Str "the solution has no constant ") ++ CL_Name_render cv.name)
    | SOME cS =>
          (if ~CL_Cached_sameCvUpToLevels cv (CL_ConstantInfo_toConstantVal cS) then
             SOME (I (CL_Str "the solution's ") ++ CL_Name_render cv.name ++ I (CL_Str " has another type"))
           else
             case CL_Cached_coneGo J (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) (CARD (FDOM J.idx.idx) + 1) FEMPTY (SND (CL_Cached_needsGo FEMPTY [] cv.type)) of
               NONE => NONE
             | SOME n =>
                   SOME
                     (I (CL_Str "its type reads ") ++ CL_Name_render n ++
                        I (CL_Str ", which the solution does not declare alike")))
End

(* Lean: ConLeche.Cached.checkRecordC  ConLeche/Cached/Justify.lean:200-216 *)
Definition CL_Cached_checkRecordC_def:
  CL_Cached_checkRecordC mode pins (J:CL_Cached_Solution option) (fe:CL_FEnv) pd =
    case (J, CL_Cached_justifiable pd) of
      (SOME (J1:CL_Cached_Solution), SOME (cv:CL_ConstantVal)) =>
          CL_StateT_bind CL_Cached_flushC (\xr.
          let xdo_jp = (\xr1.
                   CL_StateT_bind (CL_Cached_checkConstantValC mode fe cv F F F) (\xr2.
                   let xdo_jp = (\xr3. CL_StateT_pure (CL_FEnv_push fe (CL_ConstantInfo_axiomInfo cv))) in
                   if CL_basisNamesOk pd then
                     xdo_jp ()
                   else
                     CL_StateT_bind (CL_StateT_throw (CL_basisNamesError pd)) (\xr3. xdo_jp xr3))) in
          case CL_Cached_justifyWhy J1 fe cv of
            SOME why =>
                CL_StateT_bind (CL_StateT_throw
                     (CL_CheckError_invalid
                        (I (CL_Cached_declCLabel pd) ++ I (CL_Str " is not justified by the solution: ") ++
                           I why))) (\xr1.
                xdo_jp xr1)
          | _ => xdo_jp ())
    | (_, _) => CL_Cached_checkDeclStepC mode pins fe pd
End

(* Lean: ConLeche.Cached.sideRecord  ConLeche/Cached/Justify.lean:53-61 *)
Definition CL_Cached_sideRecord_def:
  CL_Cached_sideRecord (CL_Declaration_defnDecl cv v hint) =
    (if ~CL_Cached_builtinAxiomName cv.name /\ CL_Expr_mentionsAnyConstC [CL_sorryAxName] v then
       CL_Declaration_axiomDecl cv
     else
       CL_Declaration_defnDecl cv v hint) /\
  CL_Cached_sideRecord (CL_Declaration_thmDecl cv v) =
    (if ~CL_Cached_builtinAxiomName cv.name /\ CL_Expr_mentionsAnyConstC [CL_sorryAxName] v then
       CL_Declaration_axiomDecl cv
     else
       CL_Declaration_thmDecl cv v) /\
  CL_Cached_sideRecord (CL_Declaration_opaqueDecl cv v) =
    (if ~CL_Cached_builtinAxiomName cv.name /\ CL_Expr_mentionsAnyConstC [CL_sorryAxName] v then
       CL_Declaration_axiomDecl cv
     else
       CL_Declaration_opaqueDecl cv v) /\
  CL_Cached_sideRecord d = d
End

(* Lean: ConLeche.Cached.sideRecords  ConLeche/Cached/Justify.lean:63-67 *)
Definition CL_Cached_sideRecords_def:
  (CL_Cached_sideRecords : CL_Env option -> CL_Declaration list -> CL_Declaration list) NONE ds = ds /\
  (CL_Cached_sideRecords : CL_Env option -> CL_Declaration list -> CL_Declaration list) (SOME _) ds =
    MAP CL_Cached_sideRecord ds
End

(* Lean: ConLeche.Cached.recordMates  ConLeche/Cached/Justify.lean:135-142 *)
Definition CL_Cached_recordMates_def:
  CL_Cached_recordMates ds =
    FOLDL
      (\m d.
         case d of
           CL_Declaration_indDecl block _ =>
               (let ns = MAP (\x. CL_ConstantInfo_name x) block in
                FOLDL
                  (\m1 b.
                     m1 |+ (CL_ConstantInfo_name b, CL_HashMap_getD m1 (CL_ConstantInfo_name b) [] ++ ns))
                  m
                  block)
         | _ => m)
      FEMPTY
      ds
End

(* Lean: ConLeche.Cached.solutionOf  ConLeche/Cached/Justify.lean:144-146 *)
Definition CL_Cached_solutionOf_def:
  CL_Cached_solutionOf justify ds =
    OPTION_MAP (\e. (<| idx := CL_mkFEnv e ; mates := CL_Cached_recordMates ds |> : CL_Cached_Solution))
      justify
End
