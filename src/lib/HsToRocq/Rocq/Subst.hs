{-# LANGUAGE FlexibleContexts      #-}
{-# LANGUAGE FlexibleInstances     #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings     #-}

module HsToRocq.Rocq.Subst (
  -- * Things that can be substituted
  Subst(..), subst1,
  -- * Respecting binders
  boundBy, hiding, substBinders, substBinders1, fixName
  ) where

import           Prelude               hiding (Num)


import           Data.Foldable         (toList)
import           Data.List.NonEmpty    (NonEmpty (..))
import           Data.Map.Strict       (Map)
import qualified Data.Map.Strict       as M
import           Data.Maybe
import           Data.Set              (Set)
import qualified Data.Set              as S
import           HsToRocq.Util.FVs     (HasBV (..), getBVars)
import           HsToRocq.Util.Function

import           HsToRocq.Rocq.FreeVars
import           HsToRocq.Rocq.Gallina

----------------------------------------------------------------------------------------------------

-- Note: this is not capture avoiding substitution (yet!)
--
-- It does respect binders: a name bound by a @fun@, @forall@, @let@, @fix@, a
-- pattern, or the @as@ and @in@ clauses of a @match@ is not substituted where
-- that binder is in scope.  What it does not do is rename a binder that would
-- capture a free variable of the term substituted in.
--
-- When it comes across an operator, it searches for its 'infixToRocq' name
-- in the map, and turns the operator application into a term application
-- if necessary.

class Subst t where
  subst :: Map Qualid Term -> t -> t

subst1 :: Subst t => Qualid -> Term -> t -> t
subst1 = subst .: M.singleton

-- | The names a binder or a pattern binds (see "HsToRocq.Rocq.FreeVars").
boundBy :: HasBV Qualid b => b -> Set Qualid
boundBy = getBVars . bvOf

-- | The substitution without the given names, for use under their binders.
hiding :: Set Qualid -> Map Qualid Term -> Map Qualid Term
hiding = flip M.withoutKeys

-- | Substitute into a telescope of binders: each binder's type sees the
-- binders before it.  Also returns the substitution for the scope of all the
-- binders.
substBinders :: Map Qualid Term -> [Binder] -> ([Binder], Map Qualid Term)
substBinders f []       = ([], f)
substBinders f (b : bs) = let (bs', f') = substBinders (hiding (boundBy b) f) bs
                          in (subst f b : bs', f')

substBinders1 :: Map Qualid Term -> Binders -> (Binders, Map Qualid Term)
substBinders1 f (b :| bs) = let (bs', f') = substBinders (hiding (boundBy b) f) bs
                            in (subst f b :| bs', f')

-- | A fixpoint body, under a substitution from which the names of the
-- fixpoints it belongs to are already hidden for its body.
substFixBody :: Set Qualid -> Map Qualid Term -> FixBody -> FixBody
substFixBody names f (FixBody n bs ma mt t) =
  let (bs', f') = substBinders1 f bs
  in FixBody n bs' (subst f' ma) (subst f' mt) (subst (hiding names f') t)

fixName :: FixBody -> Qualid
fixName (FixBody n _ _ _ _) = n

instance Subst IndBody where
  subst f (IndBody tyName params indicesUnivers cons univPoly) =
    IndBody tyName params indicesUnivers (map substCon cons) univPoly
       where -- the parameters scope over the constructors
             f' = hiding (foldMap boundBy params) f
             substCon (qid, binders, oty) = let (binders', f'') = substBinders f' binders
                                            in (qid, binders', subst f'' <$> oty)

instance Subst Binder where
  subst _f b@(ExplicitBinder _) = b
  subst _f b@(ImplicitBinders _) = b
  subst f (Typed gen ei names ty) = Typed gen ei names (subst f ty)
  subst f (Generalized ex ty)  = Generalized ex (subst f ty)

instance Subst MatchItem where
  subst f (MatchItem t oas oin) = MatchItem (subst f t) oas oin

instance Subst MultPattern where
  subst f (MultPattern pats) = MultPattern (subst f pats)

instance Subst Pattern where
  subst _f pat = pat
{-
  subst f (ArgsPat con xs)   = ArgsPat con (subst f xs)

  subst f (ExplicitArgsPat con xs) = ExplicitArgsPat con (subst f xs)

  subst f (InfixPat l op r) = InfixPat (subst f l) op (subst f r)

  subst f (AsPat pat x) = AsPat (subst f pat) x

  subst f (InScopePat pat _scope) =

  subst f p@(QualidPat _) = p

  subst _ p@UnderscorePat = p

  subst _ p@(NumPat _num) = p

  subst _ p@(StringPat _str) = p

  subst f (OrPats ors) = OrPats (subst f ors)

instance Subst OrPattern where
  subst f (OrPattern pats) = OrPattern (subst f pats)
-}


instance Subst Sentence where
  subst f (AssumptionSentence      assum)     = AssumptionSentence        (subst f assum)
  subst f (DefinitionSentence      def)       = DefinitionSentence        (subst f def)
  subst f (InductiveSentence       ind)       = InductiveSentence         (subst f ind)
  subst f (FixpointSentence        fix)       = FixpointSentence          (subst f fix)
  subst f (ProgramSentence         sen pf)    = ProgramSentence           (subst f sen) pf
  subst f (AssertionSentence       assert pf) = AssertionSentence         (subst f assert) pf
  subst f (ModuleSentence          mod)       = ModuleSentence            (subst f mod)
  subst f (ClassSentence           cls)       = ClassSentence             (subst f cls)
  subst f (RecordSentence          rcd)       = RecordSentence            (subst f rcd)
  subst f (InstanceSentence        ins)       = InstanceSentence          (subst f ins)
  subst f (NotationSentence        not)       = NotationSentence          (subst f not)
  subst f (LocalModuleSentence     lmd)       = LocalModuleSentence       (subst f lmd)
  subst _ s@(ArgumentsSentence  _)            = s
  subst _ s@(CommentSentence    _)            = s
  -- eqnName is a binding site, not substituted (consistent with DefinitionDef, FixBody, etc.)
  -- The binders scope over the return type, the measure and the clauses, and
  -- each clause's pattern variables over its right-hand side.  The function's
  -- name and its where-clause names scope over the main clauses; a where
  -- clause sees the function's name and its own, not its siblings' (as in
  -- "HsToRocq.Rocq.FreeVars").
  subst f (EquationsSentence d) =
    EquationsSentence d { eqnBinders = binders'
                        , eqnRetType = subst f' <$> eqnRetType d
                        , eqnWf      = fmap (\wf -> wf { wfMeasure = subst f' (wfMeasure wf) }) (eqnWf d)
                          -- wfRelation is a Qualid (e.g., lt); Subst maps Qualid→Term, not Qualid→Qualid, so left unsubstituted
                        , eqnClauses = fmap (substClause (hiding names f')) (eqnClauses d)
                        , eqnWheres  = [ let (wbs, wf') = substBinders f' (ewBinders ew)
                                         in ew { ewBinders = wbs
                                               , ewRetType = subst wf' <$> ewRetType ew
                                               , ewClauses = fmap (substClause (hiding (S.fromList [eqnName d, ewName ew]) wf')) (ewClauses ew) }
                                       | ew <- eqnWheres d] }
    where (binders', f') = substBinders1 f (eqnBinders d)
          names = S.fromList (eqnName d : map ewName (eqnWheres d))
          substClause g (EquationsClause pats rhs) = EquationsClause pats (subst (hiding (foldMap boundBy pats) g) rhs)

instance Subst Assumption where
  subst f (Assumption kwd assumptions) =
    Assumption kwd (subst f assumptions)
    -- The @kwd@ part is pro forma – there are no free variables there

instance Subst Assums where
  subst f (Assums xs ty) = Assums xs (subst f ty)

-- The arguments scope over the type and the body; the name being defined does
-- not (a definition is not recursive).
instance Subst Definition where
  subst f (LetDef x args oty def) =
    let (args', f') = substBinders f args
    in LetDef x args' (subst f' oty) (subst f' def)

  subst f (DefinitionDef isL x args oty def ex) =
    let (args', f') = substBinders f args
    in DefinitionDef isL x args' (subst f' oty) (subst f' def) ex



instance Subst Inductive where
  subst _f (Inductive   _ibs _nots) = error "subst"
  subst _f (CoInductive _cbs _nots) = error "subst"


-- Every fixpoint's name scopes over every body.
instance Subst Fixpoint where
  subst f (Fixpoint   fbs nots) = Fixpoint (substFixBody (S.fromList (map fixName (toList fbs))) f <$> fbs) (subst f nots)
  subst f (CoFixpoint cbs nots) = CoFixpoint (substFixBody (S.fromList (map fixName (toList cbs))) f <$> cbs) (subst f nots)

instance Subst Order where
  subst _f (StructOrder ident)     = StructOrder ident
  subst f  (MeasureOrder expr rel) = MeasureOrder (subst f expr) (subst f rel)
  subst f  (WFOrder rel ident)     = WFOrder      (subst f rel)  ident

instance Subst Assertion where
  subst f (Assertion kwd name args ty) = let (args', f') = substBinders f args
                                         in Assertion kwd name args' (subst f' ty)

instance Subst ModuleSentence where
  subst _ mod = mod

instance Subst LocalModule where
  subst f (LocalModule name sentences) = LocalModule name (map (subst f) sentences)

instance Subst ClassDefinition where
  subst _f (ClassDefinition _cl _params _osrt _fields) = error "subst"

instance Subst RecordDefinition where
  subst _f _ = error "subst"

instance Subst InstanceDefinition where
  subst _f (InstanceDefinition _inst _params _cl _defns _mpf) = error "subst"
  subst _f (InstanceTerm       _inst _params _cl _term _mpf)  = error "subst"
  subst _f (InstanceProof      _inst _params _cl _pf)         = error "subst"

instance Subst Notation where
  subst _f (ReservedNotationIdent _x)                 = error "subst"
  subst _f (NotationBinding _nb)                      = error "subst"
  subst _f (InfixDefinition _op _defn _oassoc _level) = error "subst"
  subst _f (Abbreviation _qid _xs _defn _level)       = error "subst"

instance Subst NotationBinding where
  subst _f _ = error "subst"

-- Every fixpoint's name scopes over every body.
instance Subst FixBodies where
    subst f (FixOne b)        = FixOne  (subst f b)
    subst f (FixMany b neb x) = FixMany (substFixBody names f b) (substFixBody names f <$> neb) x
      where names = S.fromList (map fixName (b : toList neb))

instance Subst FixBody where
    subst f b = substFixBody (S.singleton (fixName b)) f b

instance Subst Arg where
   subst f (PosArg t)     = PosArg (subst f t)
   subst f (NamedArg i t) = NamedArg i (subst f t)

instance Subst DepRetType where
   subst f (DepRetType mn rt) = DepRetType mn (subst (hiding (boundBy mn) f) rt)

instance Subst ReturnType where
   subst f (ReturnType t) = ReturnType (subst f t)

-- The pattern variables scope over the right-hand side.
instance Subst Equation where
   subst f (Equation nep t) = Equation nep (subst (hiding (foldMap boundBy nep) f) t)

instance Subst Term where
  subst f (Forall xs t) = let (xs', f') = substBinders1 f xs in Forall xs' (subst f' t)

  subst f  (Fun xs t) = let (xs', f') = substBinders1 f xs in Fun xs' (subst f' t)

  subst f  (Fix fbs) = Fix (subst f fbs)

  subst f  (Cofix cbs) = Cofix (subst f cbs)

  subst f  (Let x args oty val body) =
    let (args', f') = substBinders f args
    in Let x args' (subst f' oty) (subst f' val) (subst (hiding (S.singleton x) f) body)

  subst f  (LetTuple xs oret val body) =
    LetTuple xs (subst f oret) (subst f val) (subst (hiding (foldMap boundBy xs) f) body)

  subst f  (LetTick pat def body) = LetTick (subst f pat) (subst f def) (subst (hiding (boundBy pat) f) body)

  subst f  (If is c oret t fa) = If is (subst f c) (subst f oret) (subst f t) (subst f fa)

  subst f  (HasType tm ty) = HasType (subst f tm) (subst f ty)

  subst f  (CheckType tm ty) = CheckType (subst f tm) (subst f ty)

  subst f  (ToSupportType tm) = ToSupportType (subst f tm)

  subst f  (Arrow ty1 ty2) = Arrow (subst f ty1) (subst f ty2)

  subst f  (App fu xs) = App (subst f fu) (subst f  xs)

  subst f  (ExplicitApp qid xs) = ExplicitApp qid (subst f  xs)

  subst f  (InScope t scope) =  InScope (subst f  t) scope
    -- The scope is a different sort of identifier, not a term-level variable.

  -- The @as@ and @in@ binders scope over the return type only.
  subst f (Match items oret eqns) =
    Match (subst f items) (subst (hiding (foldMap boundBy items) f) oret) (subst f eqns)

  subst  f x@(Qualid qid) = fromMaybe x (M.lookup qid f)

  subst  f x@(RawQualid qid) = fromMaybe x (M.lookup qid f)

  subst _f x@(Sort _sort) = x

  subst _f x@(Num _num) = x

  subst _f x@(String _str) = x

  subst _f x@(HsString _str) = x

  subst _f x@(HsChar _char) = x

  subst _f x@Underscore = x

  subst f (Parens t) = Parens (subst f  t)

  subst f (Bang t) = Bang (subst f t)

  subst f (Record defns) = Record [ (v, subst f t) | (v,t) <- defns ]

  subst f (Sigma x ty body) = Sigma x (subst f ty) (subst (hiding (S.singleton x) f) body)

instance (Subst a, Functor f) => Subst (f a) where
  subst f = fmap (subst f)
