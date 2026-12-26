{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23G: the reader gives the answers of CA19B's solver and of the search, in their
-- order and with repetitions, however many are asked for, and it goes on where it ended.
module CA23G.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA13H.Enumerate using (listed ; listed?)
open import CA14C.Program using (Keys ; Bits ; Guards ; map)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA15A.Solve using (store)
open import CA15A.Translate using (row)
open import CA18D.Word using (need)
open import CA19B.Told using (told ; solved)
open import CA19B.Plan
open import CA19B.Exact using (exact-plan)
open import CA23G.Cursor
open import CA23G.Reader

module _ {A : Set} (f : Nat) (δ : Decisions) where

  From : Maybe (At {A} f δ) → List A → Set
  From = Gives (shown f δ) (after f δ)

  private
    -- The rows of a block, and then what the blocks behind it give
    through : (β : Branch A) (σ : Store (width β)) (βs : List (Branch A)) (ys : List A) → From (seek f δ βs) ys
            → (m : Maybe (Val (width β))) (ρs : List (Val (width β))) → Gives itself (next-in (width β) σ) m ρs
            → From (moved f δ β σ m βs) (map (result β) (map (row (width β)) ρs) ++ ys)
    through β σ βs ys h m []       refl                   = h
    through β σ βs ys h m (ρ ∷ ρs) (_ , refl , refl , g) = at β σ ρ βs , refl , refl , through β σ βs ys h (next-in (width β) σ ρ) ρs g

    rows-of : (β : Branch A) (r : Maybe (Store (width β))) (βs : List (Branch A)) (ys : List A) → From (seek f δ βs) ys
            → From (opened f δ β r βs) (map (result β) (map (row (width β)) (listed? (width β) r)) ++ ys)
    rows-of β nothing  βs ys h = h
    rows-of β (just σ) βs ys h = through β σ βs ys h (just (first-in (width β) σ)) (listed (width β) σ) (gives-listed (width β) σ)

  -- For any list of blocks
  gives-observed : (βs : List (Branch A)) → From (seek f δ βs) (answers (all-observed f δ βs))
  gives-observed []       = refl
  gives-observed (β ∷ βs) = into (enter δ (route β))
    where
    into : (e : Entry) → From (entering f δ β e βs) (answers (join (entered e f (width β) (keys β) (guards β) (result β)) (all-observed f δ βs)))
    into nothing        = gives-observed βs
    into (just (t , ε)) = by (≤-or-more (t + need (width β) ε (keys β)) f)
      where
      by : (c : (t + need (width β) ε (keys β) ≤ f) ⊎ (suc f ≤ t + need (width β) ε (keys β)))
         → From (paying f δ β ε (t + need (width β) ε (keys β)) c βs) (answers (at-fuel {n = t + need (width β) ε (keys β)} {f} c (map (result β) (solved (width β) ε (keys β) (guards β)))) ++ answers (all-observed f δ βs))
      by (inl _) = rows-of β (store (width β) (told (width β) ε (keys β) ++ guards β)) βs _ (gives-observed βs)
      by (inr _) = gives-observed βs

  charges-right : (βs : List (Branch A)) → charges f δ βs ≡ status (all-observed f δ βs)
  charges-right []       = refl
  charges-right (β ∷ βs) = trans (cong (both (charge f δ β (enter δ (route β)))) (charges-right βs)) (cong (λ s → both s (status (all-observed f δ βs))) (into (enter δ (route β))))
    where
    into : (e : Entry) → charge f δ β e ≡ status (entered e f (width β) (keys β) (guards β) (result β))
    into nothing        = refl
    into (just (t , ε)) = by (≤-or-more (t + need (width β) ε (keys β)) f)
      where
      by : (c : (t + need (width β) ε (keys β) ≤ f) ⊎ (suc f ≤ t + need (width β) ε (keys β)))
         → charged {A} f δ (t + need (width β) ε (keys β)) c ≡ status (at-fuel {n = t + need (width β) ε (keys β)} {f} c (map (result β) (solved (width β) ε (keys β) (guards β))))
      by (inl _) = refl
      by (inr _) = refl

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  -- The whole list, for the store's account and for the search
  gives-store : From f δ (start-reading f δ p) (answers (from-store f δ p))
  gives-store = gives-observed f δ (branches p)

  gives-search : From f δ (start-reading f δ p) (answers (search f δ (tree p)))
  gives-search = subst (λ o → From f δ (start-reading f δ p) (answers o)) (sym (exact-plan p f δ)) gives-store

  -- A page, and the page after it
  read-store : (q : Nat) → read f δ p q ≡ firsts q (answers (from-store f δ p))
  read-store q = ask-firsts q (start-reading f δ p) _ gives-store

  read-search : (q : Nat) → read f δ p q ≡ firsts q (answers (search f δ (tree p)))
  read-search q = ask-firsts q (start-reading f δ p) _ gives-search

  read-on : (q r : Nat) → ask (shown f δ) (after f δ) r (later-on (shown f δ) (after f δ) q (start-reading f δ p)) ≡ firsts r (without q (answers (search f δ (tree p))))
  read-on q r = ask-firsts r _ _ (goes-on q (start-reading f δ p) _ gives-search)

  ends-right : ends f δ p ≡ status (search f δ (tree p))
  ends-right = trans (charges-right f δ (branches p)) (cong status (sym (exact-plan p f δ)))
