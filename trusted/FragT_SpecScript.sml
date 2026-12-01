Theory FragT_Spec
Ancestors list arithmetic option FragT_Scope

(* Lean: Fragment.Field  whitepaper/Fragment/Spec.lean:28-50 *)
Datatype:
  Field =
    Field_ordinary Expr
  | Field_reflexive (Expr list) (Expr list)
  | Field_container
End

(* Lean: Fragment.Field.isRec  whitepaper/Fragment/Spec.lean:54-59 *)
Definition Field_isRec_def:
  Field_isRec (Field_ordinary _) = F /\
  Field_isRec (Field_reflexive _ _) = T /\
  Field_isRec Field_container = T
End

(* Lean: Fragment.CtorSpec  whitepaper/Fragment/Spec.lean:68-78 *)
Datatype:
  CtorSpec = <|
    name : Name ;
    fields : Field list ;
    idx : Expr list
  |>
End

(* Lean: Fragment.IndBase  whitepaper/Fragment/Spec.lean:80-103 *)
Datatype:
  IndBase = <|
    name : Name ;
    lparams : Name list ;
    params : Expr list ;
    indices : Expr list ;
    sort : Level ;
    ctors : CtorSpec list ;
    recName : Name ;
    large : bool ;
    elim : Name
  |>
End

(* Lean: Fragment.NestInfo  whitepaper/Fragment/Spec.lean:105-136 *)
Datatype:
  NestInfo = <|
    K : IndBase ;
    lsK : Level list ;
    args : Expr list ;
    p : num ;
    idx : Expr list ;
    aux : Name
  |>
End

(* Lean: Fragment.IndSpec  whitepaper/Fragment/Spec.lean:138-143 *)
Datatype:
  IndSpec = <|
    toIndBase : IndBase ;
    nest : NestInfo option
  |>
End

(* Lean: Fragment.IndBase.spec  whitepaper/Fragment/Spec.lean:145-147 *)
Definition IndBase_spec_def:
  IndBase_spec (b : IndBase) = <| toIndBase := b ; nest := NONE |>
End

(* Lean: Fragment.NestInfo.nPK  whitepaper/Fragment/Spec.lean:161-162 *)
Definition NestInfo_nPK_def:
  NestInfo_nPK (N : NestInfo) = LENGTH N.K.params
End

(* Lean: Fragment.NestInfo.KS  whitepaper/Fragment/Spec.lean:164-165 *)
Definition NestInfo_KS_def:
  NestInfo_KS (N : NestInfo) = IndBase_spec N.K
End

(* Lean: Fragment.NestInfo.nK  whitepaper/Fragment/Spec.lean:167-168 *)
Definition NestInfo_nK_def:
  NestInfo_nK (N : NestInfo) = LENGTH N.K.ctors
End

(* Lean: Fragment.NestInfo.memberVar  whitepaper/Fragment/Spec.lean:170-173 *)
Definition NestInfo_memberVar_def:
  NestInfo_memberVar (N : NestInfo) (d : num) = d + NestInfo_nPK N - 1 - N.p
End

(* Lean: Fragment.NestInfo.isMember  whitepaper/Fragment/Spec.lean:175-180 *)
Definition NestInfo_isMember_def:
  NestInfo_isMember (N : NestInfo) (k : num) (Field_ordinary (Expr_bvar i)) =
    (i = NestInfo_memberVar N k) /\
  NestInfo_isMember N k _ = F
End

(* Lean: Fragment.NestInfo.Positive  whitepaper/Fragment/Spec.lean:182-208 *)
Definition NestInfo_Positive_def:
  NestInfo_Positive (N : NestInfo) <=>
    N.K.indices = [] /\
    N.p < NestInfo_nPK N /\
    (?ell. oEL (NestInfo_nPK N - 1 - N.p) N.K.params = SOME (Expr_sort ell)) /\
    (!i A. oEL i N.K.params = SOME A ==> i < NestInfo_nPK N - 1 - N.p ==>
       ~ Expr_usesVar (NestInfo_nPK N - 2 - i - N.p) A) /\
    (!c. MEM c N.K.ctors ==> c.idx = [] /\ !i f. oEL i c.fields = SOME f ==>
       (case f of
          Field_ordinary A =>
            A = Expr_bvar (NestInfo_memberVar N (LENGTH c.fields - 1 - i)) \/
            (~ Expr_usesVar (NestInfo_memberVar N (LENGTH c.fields - 1 - i)) A /\
             !i' f'. oEL i' c.fields = SOME f' ==> i < i' ==>
               NestInfo_isMember N (LENGTH c.fields - 1 - i') f' ==> ~ Expr_usesVar (i' - i - 1) A)
        | Field_reflexive tele es => tele = [] /\ es = []
        | Field_container => F))
End

(* Lean: Fragment.NestInfo.memberLevel  whitepaper/Fragment/Spec.lean:210-215 *)
Definition NestInfo_memberLevel_def:
  NestInfo_memberLevel (N : NestInfo) =
    case oEL (NestInfo_nPK N - 1 - N.p) N.K.params of
      SOME (Expr_sort ell) => ell
    | _ => Level_zero
End
