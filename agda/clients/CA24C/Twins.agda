{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24C, the store invariant that a comparison across the stores needs: that each trie
-- answers every lookup as some list of decisions does. Every trie does (`listed`), also one
-- that no search made. So each session of either store has a session of the list beside it
-- (`twin`), and nothing about its history is needed.
module CA24C.Twins where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; node; at)
open import CA11C.Agreement using (_≃_)
open import CA11F.Machine using (Item; item)
open import CA13B.Simulation using (_∼_)
open import CA14G.Machine using (Waiting; waits)
open import CA11J.Rounds using (Session; session)
open import CA11J.RoundsStores using (Keeping; list; compressed; sessionᶜ; SessionIn)
open import CA11J.RoundsStoresCertified using (Alike)
open import CA17D.Same using (_∼ʷ_)
import CA17D.Machine as C

private variable
  A : Set

------------------------------------------------------------------------
-- The decisions that a trie holds, as a list

-- One bit before each key.
under : Bool → Decisions → Decisions
under b []            = []
under b ((i , d) ∷ δ) = ((b ∷ i) , d) ∷ under b δ

here : Maybe Bool → Decisions
here nothing  = []
here (just d) = ([] , d) ∷ []

listing       : Trie Bool → Decisions
listing-below : ID → Decisions → Decisions
listing leaf           = []
listing (node w m l r) = listing-below w (here m ++ (under false (listing l) ++ under true (listing r)))
listing-below []      δ = δ
listing-below (b ∷ w) δ = under b (listing-below w δ)

private
  -- The first that knows the key.
  or-else : Maybe Bool → Maybe Bool → Maybe Bool
  or-else (just d) e = just d
  or-else nothing  e = e

  first-or : (i : ID) (δ ε : Decisions) → decided i (δ ++ ε) ≡ or-else (decided i δ) (decided i ε)
  first-or i []            ε = refl
  first-or i ((j , d) ∷ δ) ε with sameID i j
  ... | true  = refl
  ... | false = first-or i δ ε

  under-none : (b : Bool) (δ : Decisions) → decided [] (under b δ) ≡ nothing
  under-none b []      = refl
  under-none b (_ ∷ δ) = under-none b δ

  under-same : (b : Bool) (j : ID) (δ : Decisions) → decided (b ∷ j) (under b δ) ≡ decided j δ
  under-same b     j []            = refl
  under-same false j ((i , d) ∷ δ) with sameID j i
  ... | true  = refl
  ... | false = under-same false j δ
  under-same true  j ((i , d) ∷ δ) with sameID j i
  ... | true  = refl
  ... | false = under-same true j δ

  other : Bool → Bool
  other false = true
  other true  = false

  under-other : (b : Bool) (j : ID) (δ : Decisions) → decided (other b ∷ j) (under b δ) ≡ nothing
  under-other b     j []      = refl
  under-other false j (_ ∷ δ) = under-other false j δ
  under-other true  j (_ ∷ δ) = under-other true j δ

  here-is : (m : Maybe Bool) → decided [] (here m) ≡ m
  here-is nothing  = refl
  here-is (just d) = refl
  here-later : (b : Bool) (j : ID) (m : Maybe Bool) → decided (b ∷ j) (here m) ≡ nothing
  here-later false j nothing  = refl
  here-later false j (just d) = refl
  here-later true  j nothing  = refl
  here-later true  j (just d) = refl

  right-none : (o : Maybe Bool) → or-else o nothing ≡ o
  right-none nothing  = refl
  right-none (just d) = refl

  both-of : {a a′ b b′ : Maybe Bool} → a ≡ a′ → b ≡ b′ → or-else a b ≡ or-else a′ b′
  both-of refl refl = refl

  three : (i : ID) (m : Maybe Bool) (δ ε : Decisions) → decided i (here m ++ (under false δ ++ under true ε)) ≡ or-else (decided i (here m)) (or-else (decided i (under false δ)) (decided i (under true ε)))
  three i m δ ε = trans (first-or i (here m) _) (both-of refl (first-or i (under false δ) (under true ε)))

  -- By the label, bit by bit.
  at-node : (w : ID) (m : Maybe Bool) (l r : Trie Bool) (δ ε : Decisions) → l ≃ δ → r ≃ ε → node w m l r ≃ listing-below w (here m ++ (under false δ ++ under true ε))
  at-node []          m l r δ ε a b []          = sym (trans (three [] m δ ε) (trans (both-of (here-is m) (both-of (under-none false δ) (under-none true ε))) (right-none m)))
  at-node []          m l r δ ε a b (false ∷ j) = trans (a j) (sym (trans (three (false ∷ j) m δ ε)
    (trans (both-of (here-later false j m) (both-of (under-same false j δ) (under-other true j ε))) (right-none (decided j δ)))))
  at-node []          m l r δ ε a b (true ∷ j)  = trans (b j) (sym (trans (three (true ∷ j) m δ ε)
    (both-of (here-later true j m) (both-of (under-other false j δ) (under-same true j ε)))))
  at-node (false ∷ w) m l r δ ε a b []          = sym (under-none false (listing-below w _))
  at-node (true ∷ w)  m l r δ ε a b []          = sym (under-none true (listing-below w _))
  at-node (false ∷ w) m l r δ ε a b (false ∷ j) = trans (at-node w m l r δ ε a b j) (sym (under-same false j (listing-below w _)))
  at-node (true ∷ w)  m l r δ ε a b (true ∷ j)  = trans (at-node w m l r δ ε a b j) (sym (under-same true j (listing-below w _)))
  at-node (false ∷ w) m l r δ ε a b (true ∷ j)  = sym (under-other false j (listing-below w _))
  at-node (true ∷ w)  m l r δ ε a b (false ∷ j) = sym (under-other true j (listing-below w _))

listed : (τ : Trie Bool) → τ ≃ listing τ
listed leaf           j = refl
listed (node w m l r) j = at-node w m l r (listing l) (listing r) (listed l) (listed r) j

------------------------------------------------------------------------
-- A session of the list beside each session

private
  pendings : List (C.Item A) → List (Item A)
  pendings []                 = []
  pendings (C.item n τ t ∷ p) = item n (listing τ) t ∷ pendings p

  waitings : List (C.Waiting A) → List (Waiting A)
  waitings []                     = []
  waitings (C.waits τ i l r ∷ ws) = waits (listing τ) i l r ∷ waitings ws

  pendings-are : (p : List (C.Item A)) → p ∼ pendings p
  pendings-are []                 = tt
  pendings-are (C.item n τ t ∷ p) = refl , (listed τ , (refl , pendings-are p))

  waitings-are : (ws : List (C.Waiting A)) → ws ∼ʷ waitings ws
  waitings-are []                     = tt
  waitings-are (C.waits τ i l r ∷ ws) = listed τ , (refl , (refl , (refl , waitings-are ws)))

twin : (h : Keeping) → SessionIn h A → Session A
twin list       x                = x
twin compressed (sessionᶜ ps ws) = session (pendings ps) (waitings ws)

twin-alike : (h : Keeping) (x : SessionIn h A) → Alike h x (twin h x)
twin-alike list       x                = refl
twin-alike compressed (sessionᶜ ps ws) = pendings-are ps , waitings-are ws
