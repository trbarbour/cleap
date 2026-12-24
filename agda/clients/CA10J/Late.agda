{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J: the case that CA10D reports as the trie's loss, a few choices whose
-- identities are very long, met in a GENERATED program. `late n` calls itself n times,
-- chooses nothing on the way, and then draws from 3. Each call stands behind a binding,
-- so its place continues the pattern of `upTo`'s own calls. That is the worst case for
-- a trie: every identity begins with all of the one before, and `put` copies its path.
module CA10J.Late where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import Search.Programs using (numᴸ)

late : Nat → Nat
late zero    = bind x ⇐ 3 inn upTo x
late (suc n) = bind _ ⇐ 0 inn late n

unquoteDecl lateᴸ lateᴱ R-late = certify links (quote late) lateᴸ lateᴱ R-late

late-tree : Nat → Tree Nat
late-tree n = observeNat (lateᴸ (left []) (numᴸ n))

_ : search 3 [] (late-tree 2) ≡ outcome (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl

-- The places are those of the pattern: here is the first identity after two calls.
_ : late-tree 2 ≡ choice (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ []) (ret 3)
    (choice (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ []) (ret 2)
    (choice (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ []) (ret 1) (ret 0)))
_ = refl
