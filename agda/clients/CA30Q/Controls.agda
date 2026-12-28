{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30Q, closed cases, each computed by Agda, with results written by hand: a mixed page,
-- a refusal where the search ends, a refusal where it doesn't, and a path that has to be named.
module CA30Q.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA19F.Package using (route)
open import CA28O.Preset using (route-after)
open import CA29Q.Proposal using (Way; without-hints; path-good; path-refused; way-of)
open import CA30C.Path using (path-route?)
open import CA30C.Use using (shown)
open import CA30Q.Desk

-- What is known after the first search, in the order certified, asking, indexed
Three : Set
Three = Told × Told × Told

knows : Ask → Three
knows (ask q k m δ ρ) = of certified , of asking , of indexed
  where
  of : Policy → Told
  of p = snd (first-reply (pose q) k m p δ ρ)

-- And what the four ways give in the end
all-give : Ask → Outcome (Nat × Nat) → Set
all-give a o = (reply certified a ≡ o) × (reply asking a ≡ o) × (reply indexed a ≡ o) × (reply ordinary a ≡ o)

-- Which path is accepted: that of CA29Q, and the one that is named
way : Ask → Way
way (ask q k m δ ρ) = way-of (route-after δ (route (Posed.offer (pose q)) [] (Posed.args (pose q))))

witness : Ask → Bool
witness (ask q k m δ ρ) = shown (path-route? ρ (route-after δ (route (Posed.offer (pose q)) [] (Posed.args (pose q)))))

fresh : Question → Nat → Ask
fresh q m = ask q 9 m [] []

------------------------------------------------------------------------
-- 1. A chain with three keys and two units of fuel: all know that it is cut.

chain : Ask
chain = fresh (change 99 2 1) 2

chain-known : (knows chain ≡ (told-is cut , told-is cut , told-is cut)) × (way chain ≡ path-good) × all-give chain (outcome [] cut)
chain-known = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. THE REFUSAL THAT ENDS. `bundle` lists four keys, and no way meets more than three. With three units the
-- search ends, and nobody knows it after one search. In the end all say so. "Cut" would be wrong.

ended : Ask
ended = fresh (bundle 9 2 0) 3

ended-refused : (knows ended ≡ (not-known , not-known , not-known)) × (way ended ≡ path-refused) × (witness ended ≡ false)
ended-refused = refl , refl , refl

ended-kept : all-give ended (outcome [] exhausted)
ended-kept = refl , refl , refl , refl

-- The same with two draws that exclude each other: three keys, and two are enough.
crossed-kept : (knows (fresh (crossed 9) 2) ≡ (not-known , not-known , not-known)) × all-give (fresh (crossed 9) 2) (outcome [] exhausted)
crossed-kept = refl , refl , refl , refl , refl

-- With one unit less it is really cut, and nobody knows that either.
crossed-cut : (knows (fresh (crossed 9) 1) ≡ (not-known , not-known , not-known)) × all-give (fresh (crossed 9) 1) (outcome [] cut)
crossed-cut = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. A computed number: CA29Q's path is refused, and it is a witness. Only the indexed client knows.

computed : Ask
computed = fresh (weighed 99 2) 1

computed-known : (knows computed ≡ (not-known , not-known , told-is cut)) × (way computed ≡ path-refused) × (witness computed ≡ true) × all-give computed (outcome [] cut)
computed-known = refl , refl , refl , refl , refl , refl , refl

-- A hidden draw that the sum reads too: the desk has no evidence, but both paths are accepted.
hidden : Ask
hidden = fresh (kept-and-read 9 1) 1

hidden-known : (knows hidden ≡ (not-known , told-is cut , told-is cut)) × (way hidden ≡ path-good) × all-give hidden (outcome [] cut)
hidden-known = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. A path that has to be named. In `bundle` the second draw comes with the greater value of the first,
-- so the path must stop there. The one that always goes on misses it.

x₀ : ID
x₀ = false ∷ false ∷ []

unnamed named : Ask
unnamed = fresh (bundle 0 1 0) 1
named = ask (bundle 0 1 0) 9 1 [] ((x₀ , false) ∷ [])

must-be-named : (knows unnamed ≡ (not-known , not-known , not-known)) × (witness unnamed ≡ false)
              × (knows named ≡ (not-known , not-known , told-is cut)) × (witness named ≡ true)
              × all-give named (outcome [] cut)
must-be-named = refl , refl , refl , refl , refl , refl , refl , refl

-- After that decision the path that always goes on is good again.
settled-first : Ask
settled-first = ask (bundle 0 1 0) 9 0 ((x₀ , false) ∷ []) []

after-it : (knows settled-first ≡ (told-is cut , told-is cut , told-is cut)) × (way settled-first ≡ path-good) × all-give settled-first (outcome [] cut)
after-it = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. No package: the first search is the ordinary one.

plain-known : (knows (fresh (area 1 1 1) 2) ≡ (told-is exhausted , told-is exhausted , told-is exhausted)) × (way (fresh (area 1 1 1) 2) ≡ without-hints)
            × all-give (fresh (area 1 1 1) 2) (outcome ((1 , 1) ∷ []) exhausted)
plain-known = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 6. The page. One reply is cut, so there may be more. Without it nothing is missing.

mixed complete : List Ask
complete = ended ∷ fresh (crossed 9) 2 ∷ fresh (area 1 1 1) 2 ∷ fresh (change 2 2 1) 3 ∷ []
mixed    = computed ∷ complete

page-of : (p : Policy) → Nat × Status
page-of p = total (page p mixed)

mixed-page : (page-of certified ≡ (3 , cut)) × (page-of asking ≡ (3 , cut)) × (page-of indexed ≡ (3 , cut)) × (page-of ordinary ≡ (3 , cut))
mixed-page = refl , refl , refl , refl

complete-page : (total (page certified complete) ≡ (3 , exhausted)) × (total (page asking complete) ≡ (3 , exhausted)) × (total (page indexed complete) ≡ (3 , exhausted))
complete-page = refl , refl , refl

-- What a desk would say that takes "not known" for "cut"
hasty : List (Nat × Nat) × Told → Outcome (Nat × Nat)
hasty (xs , told-is s)   = outcome xs s
hasty (xs , not-known) = outcome xs cut

hasty-is-wrong : (hasty (first-reply (pose (bundle 9 2 0)) 9 3 indexed [] []) ≡ outcome [] cut) × (reply indexed ended ≡ outcome [] exhausted)
hasty-is-wrong = refl , refl
