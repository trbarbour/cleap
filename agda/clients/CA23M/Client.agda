{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M: pages of the arithmetic list, and what they are compared with. A page is `n`
-- payments behind the first `i`, and the status of the whole search. The status is CA19H's
-- rule, so it asks for no payment.
module CA23M.Client where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; decided; Status; Tree; ret; choice; fail)
open import CA18B.Fee using (tree-of)
open import CA19G.Tools using (Result; result)
open import CA19H.Rule using (rule)
open import CA20M.Client using (with-fee)
open import CA23M.Direct

drop take : {A : Set} → Nat → List A → List A
drop zero    xs       = xs
drop (suc i) []       = []
drop (suc i) (x ∷ xs) = drop i xs
take zero    xs       = []
take (suc n) []       = []
take (suc n) (x ∷ xs) = x ∷ take n xs

page : {A : Set} → (i n : Nat) → List A → List A
page i n xs = take n (drop i xs)

data Reply : Set where
  reply : List (Nat × Nat) → Status → Reply

by-arithmetic : (i n t b c m : Nat) → Reply
by-arithmetic i n t b c m = reply (page i n (payments t b c m)) (rule b c m)

page-of : (i n : Nat) → Result (Nat × Nat) → Reply
page-of i n (result xs s) = reply (page i n xs) s

-- CA20M's pruned client, with the solver's budget k
pruned : (i n t b c k m : Nat) → Reply
pruned i n t b c k m = page-of i n (with-fee t b c k m)

-- The search of the generated tree without pruning: its answers alone, one after the other.
-- A second branch is searched only if somebody asks for what comes behind the first.
infixr 5 _then_
_then_ : {A : Set} → List A → List A → List A
[]       then ys = ys
(x ∷ xs) then ys = x ∷ (xs then ys)

plain  : {A : Set} → Nat → Decisions → Tree A → List A
plainC : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List A
plain m δ (ret v)        = v ∷ []
plain m δ (choice i l r) = plainC (decided i δ) m δ i l r
plain m δ fail           = []
plainC (just false) m       δ i l r = plain m δ l
plainC (just true)  m       δ i l r = plain m δ r
plainC nothing      zero    δ i l r = []
plainC nothing      (suc m) δ i l r = plain m ((i , false) ∷ δ) l then plain m ((i , true) ∷ δ) r

searched : (i n t b c m : Nat) → Reply
searched i n t b c m = reply (page i n (plain m [] (tree-of t b c))) (rule b c m)
