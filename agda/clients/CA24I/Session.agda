{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24I, what runs: a session with one of CA19B's plans. Its user asks for pages of
-- answers and for the status of the whole search, in any order and as often as they like.
--
-- The session knows the status of the blocks that were priced so far. A question for the
-- status prices on, until a block isn't paid or no block is left. The blocks that it found
-- to be paid are kept with their decisions, so a later page doesn't price them again. Only
-- a page solves the conditions of a block, and makes a valuation.
module CA24I.Session where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut ; _≤_)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Bits ; Guards)
open import CA14C.Contract using (≤-or-more)
open import CA15A.Solve using (store)
open import CA15A.Translate using (row)
open import CA18D.Word using (need)
open import CA19B.Told using (told)
open import CA19B.Plan
open import CA23G.Cursor using (first-in ; next-in)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- What the price of one block says
data Judged : Set where
  passed : Judged                                        -- the route is against a decision
  unpaid : Judged
  paid   : Decisions → Judged                            -- with what is decided at the block

data Request : Set where
  a-page     : Nat → Request
  the-status : Request

data Reply (A : Set) : Set where
  these : List A → Reply A
  it-is : Status → Reply A

module _ {A : Set} where

  data Ready : Set where
    ready : Branch A → Decisions → Ready

  -- The valuation that was shown last. The next one is made when it is asked for.
  data Place : Set where
    before : Place
    on     : (β : Branch A) → Store (width β) → Val (width β) → Place

  -- The place, the status of all blocks that were priced, those of them that are paid and
  -- not read, and the blocks that have no price yet
  data Session : Set where
    session : Place → Status → List Ready → List (Branch A) → Session

  data Next : Set where
    gone : Session → Next
    gave : A → Session → Next

  data Priced : Set where
    priced : Status → List Ready → List (Branch A) → Priced

  keep : Ready → Priced → Priced
  keep r (priced s rs βs) = priced s (r ∷ rs) βs

  shown : (β : Branch A) → Val (width β) → A
  shown β ρ = result β (row (width β) ρ)

  solve : (β : Branch A) → Decisions → Maybe (Store (width β))
  solve β ε = store (width β) (told (width β) ε (keys β) ++ guards β)

  -- The answers are handed on one by one. The session behind them is made once.
  shown-first : A → List A × Session → List A × Session
  shown-first x p = x ∷ fst p , snd p

module _ {A : Set} (f : Nat) (δ : Decisions) where

  charged : (p : Nat) → Decisions → (p ≤ f) ⊎ (suc f ≤ p) → Judged
  charged p ε (inl _) = paid ε
  charged p ε (inr _) = unpaid

  judged-at : (β : Branch A) → Entry → Judged
  judged-at β nothing        = passed
  judged-at β (just (t , ε)) = charged (t + need (width β) ε (keys β)) ε (≤-or-more (t + need (width β) ε (keys β)) f)

  judged : Branch A → Judged
  judged β = judged-at β (enter δ (route β))

  ----------------------------------------------------------------------
  -- The next answer

  -- The valuation is shown and kept.
  from-row : (β : Branch A) → Store (width β) → Status → List Ready → List (Branch A) → Val (width β) → Next
  from-row β σ s rs βs ρ = gave (shown β ρ) (session (on β σ ρ) s rs βs)

  start-at : (β : Branch A) → Store (width β) → Status → List Ready → List (Branch A) → Next
  start-at β σ s rs βs = from-row β σ s rs βs (first-in (width β) σ)

  seek   : Status → List (Branch A) → Next
  judge  : (β : Branch A) → Judged → Status → List (Branch A) → Next
  opened : (β : Branch A) → Maybe (Store (width β)) → Status → List (Branch A) → Next
  seek s []       = gone (session before s [] [])
  seek s (β ∷ βs) = judge β (judged β) s βs
  judge β passed   s βs = seek s βs
  judge β unpaid   s βs = seek cut βs
  judge β (paid ε) s βs = opened β (solve β ε) s βs
  opened β nothing  s βs = seek s βs
  opened β (just σ) s βs = start-at β σ s [] βs

  -- First the blocks that are priced
  seek-ready   : Status → List Ready → List (Branch A) → Next
  opened-ready : (β : Branch A) → Maybe (Store (width β)) → Status → List Ready → List (Branch A) → Next
  seek-ready s []               βs = seek s βs
  seek-ready s (ready β ε ∷ rs) βs = opened-ready β (solve β ε) s rs βs
  opened-ready β nothing  s rs βs = seek-ready s rs βs
  opened-ready β (just σ) s rs βs = start-at β σ s rs βs

  moved : (β : Branch A) → Store (width β) → Maybe (Val (width β)) → Status → List Ready → List (Branch A) → Next
  moved β σ nothing  s rs βs = seek-ready s rs βs
  moved β σ (just ρ) s rs βs = from-row β σ s rs βs ρ

  next : Session → Next
  next (session before     s rs βs) = seek-ready s rs βs
  next (session (on β σ ρ) s rs βs) = moved β σ (next-in (width β) σ ρ) s rs βs

  ----------------------------------------------------------------------
  -- The two requests

  page   : Nat → Session → List A × Session
  behind : Nat → Next → List A × Session
  page zero    S = [] , S
  page (suc q) S = behind q (next S)
  behind q (gone S)   = [] , S
  behind q (gave x S) = once (shown-first x) (page q S)

  price-on : List (Branch A) → Priced
  add      : Branch A → Judged → List (Branch A) → Priced
  price-on []       = priced exhausted [] []
  price-on (β ∷ βs) = add β (judged β) βs
  add β passed   βs = price-on βs
  add β unpaid   βs = priced cut [] βs
  add β (paid ε) βs = keep (ready β ε) (price-on βs)

  settled : Place {A} → List (Ready {A}) → Priced {A} → Status × Session {A}
  settled p rs (priced s rs′ βs) = s , session p s (rs ++ rs′) βs

  -- Once the status is known, the question costs nothing.
  ask-status : Session → Status × Session
  ask-status S@(session p cut       rs βs)       = cut , S
  ask-status S@(session p exhausted rs [])       = exhausted , S
  ask-status   (session p exhausted rs (β ∷ βs)) = settled p rs (price-on (β ∷ βs))

  ----------------------------------------------------------------------
  -- Any finite schedule

  answer : Request → Session → Reply A × Session
  answer (a-page q)  S = once (λ p → these (fst p) , snd p) (page q S)
  answer the-status  S = once (λ p → it-is (fst p) , snd p) (ask-status S)

  replies : List Request → Session → List (Reply A)
  replies []       S = []
  replies (r ∷ rs) S = once (λ p → fst p ∷ replies rs (snd p)) (answer r S)

open-session : {A : Set} → Plan A → Session {A}
open-session p = session before exhausted [] (branches p)

served : {A : Set} → Nat → Decisions → Plan A → List Request → List (Reply A)
served f δ p rs = replies f δ rs (open-session p)
