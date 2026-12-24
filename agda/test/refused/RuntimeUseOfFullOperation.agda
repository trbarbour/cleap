{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- An operation defined in a full Cubical module can't run here, even if it uses
-- nothing Cubical: `direct` is a table of two cases.
-- expect: DefinitionIsErased
-- because: direct is declared erased
module RuntimeUseOfFullOperation where

open import Univalence.Selection

@0 erased-use : {B : Set} → Selector B Index
erased-use {B} = direct B

run-time : {B : Set} → Selector B Index
run-time {B} = direct B
