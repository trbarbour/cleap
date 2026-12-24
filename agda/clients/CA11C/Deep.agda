{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C, two GENERATED programs in which the number of choices and the length of
-- what their identities share are set apart. Both call themselves n times and choose
-- nothing on the way, so each identity has more than 2n bits.
--
-- `calls k n` then draws from k. Each identity begins with all of the one before, so
-- the common prefix has more than 2n bits. CA10J.Late is `calls 3`.
-- `pairs k n` then draws twice, the second time below what the first gave. The first
-- identities of the two draws part after a few bits, however long they are.
module CA11C.Deep where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import Search.Programs using (numᴸ)

calls : Nat → Nat → Nat
calls k zero    = bind x ⇐ k inn upTo x
calls k (suc n) = bind _ ⇐ 0 inn calls k n

pairs : Nat → Nat → Nat
pairs k zero    = bind x ⇐ upTo k inn upTo x
pairs k (suc n) = bind _ ⇐ 0 inn pairs k n

unquoteDecl callsᴸ callsᴱ R-calls = certify links (quote calls) callsᴸ callsᴱ R-calls
unquoteDecl pairsᴸ pairsᴱ R-pairs = certify R-calls (quote pairs) pairsᴸ pairsᴱ R-pairs

calls-tree pairs-tree : Nat → Nat → Tree Nat
calls-tree k n = observeNat (callsᴸ (left []) (numᴸ k) (numᴸ n))
pairs-tree k n = observeNat (pairsᴸ (left []) (numᴸ k) (numᴸ n))

_ : search 3 [] (calls-tree 3 2) ≡ outcome (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl

_ : search 4 [] (pairs-tree 2 2) ≡ outcome (2 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) exhausted
_ = refl

-- After one call: the choice of the first draw, and that of the second.
_ : pairs-tree 1 1 ≡ choice (false ∷ false ∷ false ∷ true ∷ false ∷ [])
                             (choice (false ∷ true ∷ false ∷ true ∷ false ∷ []) (ret 1) (ret 0)) (ret 0)
_ = refl
