{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J, what the joint step speaks about: a source program together with the
-- tree that is searched for it, and the proof that the two have the same derivations.
-- CA8's queries and every member of CA10F's family are such programs, at every number.
module CA10J.Linked where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import Search.Certificate using (Translation)
open import Search.Programs using (Query; type; tree)
open import Search.Sources using (source-of)
open import Search.UpTo using (translation-of)
import CA10F.Workload as W
import CA10F.Linked as L

record Linked : Set where
  constructor linked
  field
    ty     : Ty
    source : Exp ∅ ty
    shape  : Tree (Val ty)
    -- ONE translation, so the same at every fuel and for every search (CA10E.Source.translations-matter).
    link   : Translation {ty} source shape
open Linked public

query : Query → Linked
query q = linked (type q) (source-of q) (tree q) (translation-of q)

member : W.Family → Nat → Linked
member f n = linked (W.type f) (L.source-of f n) (W.tree f n) (L.translation-of f n)
