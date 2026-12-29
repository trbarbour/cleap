{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33T, the theorems. What is written depends on the numbers alone: not on the rule for what is kept, nor
-- on the cut into chunks (1). It is the very text that CA33I writes for these numbers (2). Read by any process that
-- has the same request, each number's place leads to its row, and from there to what the search has after it.
-- A number has no place just when there is no such row, and one that is asked for twice leads to one state (3).
module CA33T.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; mapMaybe)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA22B.Text using (Symbol)
open import CA25F.Select using (Won)
open import CA29G.Route using (routed ; solved)
open import CA31H.Chunks using (one-more-than ; flat)
open import CA31H.Exact using (in-chunks-exact)
open import CA31I.Place using (Place ; back)
open import CA31T.Exact using (one-index-exact)
open import CA31T.Index using (Index ; made)
open import CA31T.Readers using (place-at)
open import CA30H.Exact using (batch-exact)
open import CA32H.Exact using (none-fits)
open import CA32H.Levels using (root ; no-levels)
open import CA32I.Saved using (Code ; meaning ; Here)
open import CA32T.Reader using (Reply ; Caches ; with-text ; fresh ; numbered)
open import CA32T.Right using (Good ; by-number ; numbered-exact ; fresh-good)
open import CA33H.Exact using (replacement-exact)
open import CA33I.Right using (own ; Comes-back ; Along ; rows ; rows-come-back)
open import CA33I.Together using (opened ; present ; placed ; text-of-all ; text-of-rows ; Unfit)
open import CA33T.Many

-- The entry with this number, if it is there and isn't missing
entry : {A : Set} → List (Maybe A) → Nat → Maybe A
entry []       _       = nothing
entry (x ∷ xs) zero    = x
entry (x ∷ xs) (suc n) = entry xs n

First-and-rest : {A : Set} → (A → Set) → (List A → Set) → List A → Set
First-and-rest P Q []       = ⊥
First-and-rest P Q (x ∷ xs) = P x × Q xs

private
  map-map : {A B C : Set} (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  one-later : (i n : Nat) → i + suc n ≡ suc (i + n)
  one-later zero    n = refl
  one-later (suc i) n = cong suc (one-later i n)

  only-right : {A B : Set} {x y : B} → _≡_ {A = A ⊎ B} (inr x) (inr y) → x ≡ y
  only-right {x = x} e = cong (λ { (inl _) → x ; (inr z) → z }) e

module _ (c : Code) (f : Nat) (δ : Decisions) (m : Nat) (ws : Keys m) where

  private
    p = meaning c
    bs = solved m ws δ f p
    I = made m ws δ p

  -- The row with this number, and its place
  row : Nat → Maybe (Reply c f δ m ws)
  row = routed m ws δ f p bs

  place-of : Nat → Maybe (Place f δ p)
  place-of k = placed-at c f δ m ws I (row k)

  ------------------------------------------------------------------------
  -- 1. THE RULE AND THE CHUNKS LEAVE NO TRACE

  selected-exact : (r : Rule) (ks : List Nat) → selected c f δ m ws I (root m zero bs) r ks ≡ map row ks
  selected-exact (rule d w u s) ks = trans (replacement-exact m ws δ f p d w u s ks) (trans (one-index-exact m ws δ f p s ks) (trans (in-chunks-exact m ws δ f p s ks) (batch-exact m ws δ f p bs ks)))

  by-numbers : (r : Rule) (ks : List Nat) → write-rows c f δ m ws r ks ≡ as-text c f δ m ws (map place-of ks)
  by-numbers r ks = cong (as-text c f δ m ws) (trans (cong (map (placed-at c f δ m ws I)) (selected-exact r ks)) (map-map (placed-at c f δ m ws I) row ks))

  same-text : (r r′ : Rule) (ks : List Nat) → write-rows c f δ m ws r ks ≡ write-rows c f δ m ws r′ ks
  same-text r r′ ks = trans (by-numbers r ks) (sym (by-numbers r′ ks))

  ------------------------------------------------------------------------
  -- 2. CA33I's TEXT, with its caches of any kind and its own chunks

  private
    known-places : (ks : List Nat) → map (placed c f δ I) (present (map (by-number c f δ m ws) ks)) ≡ present (map place-of ks)
    known-places []       = refl
    known-places (k ∷ ks) = by (row k)
      where
      by : (r : Maybe (Reply c f δ m ws)) → map (placed c f δ I) (present (with-text c f δ m ws I r ∷ map (by-number c f δ m ws) ks)) ≡ present (placed-at c f δ m ws I r ∷ map place-of ks)
      by nothing  = known-places ks
      by (just w) = cong (place-at m ws δ f p I (fst w) ∷_) (known-places ks)

  as-before : (r : Rule) (d s : Nat) (ks : List Nat) → text (write-rows c f δ m ws r ks) ≡ text-of-rows c f δ (fresh c f δ m ws d) s ks
  as-before r d s ks = trans (cong text (by-numbers r ks)) (sym (trans (cong (λ x → text-of-all c f δ (map (placed c f δ I) (present x))) (numbered-exact c f δ m ws (fresh c f δ m ws d) s ks (fresh-good c f δ m ws d))) (cong (text-of-all c f δ) (known-places ks))))

  ------------------------------------------------------------------------
  -- 3. EACH NUMBER AND ITS PLACE

  states : List Nat → List (Maybe (Here c f δ))
  states ks = map (back f δ p) (present (map place-of ks))

  -- The state that a row leads to, and so a number, whatever else is asked for
  state-from : Maybe (Reply c f δ m ws) → Maybe (Here c f δ)
  state-from nothing  = nothing
  state-from (just w) = back f δ p (place-at m ws δ f p I (fst w))

  state-of : Nat → Maybe (Here c f δ)
  state-of k = state-from (row k)

  -- Without a row there is no place. Otherwise the state there is the number's own, shows the row's result and goes on
  -- as the search.
  Found : List (Maybe (Here c f δ)) → Maybe (Reply c f δ m ws) → Maybe Nat → Set
  Found hs nothing  nothing  = ⊤
  Found hs (just w) (just i) = (entry hs i ≡ state-from (just w)) × Comes-back c f δ m ws w (entry hs i)
  Found hs _        _        = ⊥

  Finds : List (Maybe (Here c f δ)) → Nat → Maybe Nat → Set
  Finds hs k = Found hs (row k)

  Each-finds : List (Maybe (Here c f δ)) → List Nat → List (Maybe Nat) → Set
  Each-finds hs []       []      = ⊤
  Each-finds hs []       (_ ∷ _) = ⊥
  Each-finds hs (k ∷ ks) is      = First-and-rest (Finds hs k) (Each-finds hs ks) is

  -- For any function that opens texts: with `opened` itself in these steps, Agda unfolds it and runs out of memory.
  private
    module Opens {A : Set} (opens : List Symbol → Unfit ⊎ A) where

      of-text : (h : List (Place f δ p) → A) → ((xs : List (Place f δ p)) → opens (text-of-all c f δ xs) ≡ inr (h xs))
              → (xs : List (Maybe (Place f δ p))) (w : Written) → w ≡ as-text c f δ m ws xs → opens (text w) ≡ inr (h (present xs))
      of-text h all xs _ refl = all (present xs)

      only-one : (s t : List Symbol) (x y : A) → s ≡ t → opens s ≡ inr x → opens t ≡ inr y → y ≡ x
      only-one s _ x y refl e g = only-right (trans (sym g) e)

    text-back : (r : Rule) (ks : List Nat) → opened c f δ (text (write-rows c f δ m ws r ks)) ≡ inr (states ks)
    text-back r ks = Opens.of-text (opened c f δ) (map (back f δ p)) (own c f δ) (map place-of ks) (write-rows c f δ m ws r ks) (by-numbers r ks)

    goes-on : (ks : List Nat) → Along c f δ m ws (rows c f δ m ws ks) (states ks)
    goes-on ks = by (rows-come-back c f δ m ws (fresh c f δ m ws 0) 0 ks (fresh-good c f δ m ws 0))
      where
      by : Σ (List (Maybe (Here c f δ))) (λ hs → (opened c f δ (text-of-rows c f δ (fresh c f δ m ws 0) 0 ks) ≡ inr hs) × Along c f δ m ws (rows c f δ m ws ks) hs) → Along c f δ m ws (rows c f δ m ws ks) (states ks)
      by (hs , (e , a)) = subst (Along c f δ m ws (rows c f δ m ws ks)) (Opens.only-one (opened c f δ) _ _ (states ks) hs (as-before (rule 0 0 0 0) 0 0 ks) (text-back (rule 0 0 0 0) ks) e) a

    -- `all` has `hs` from place `n` on.
    each : (all : List (Maybe (Here c f δ))) (n : Nat) (ks : List Nat) → ((i : Nat) → entry all (i + n) ≡ entry (states ks) i) → Along c f δ m ws (rows c f δ m ws ks) (states ks) → Each-finds all ks (slots n (map place-of ks))
    each all n []       h a = tt
    each all n (k ∷ ks) h a = by (row k) h a
      where
      Each-found : Maybe (Reply c f δ m ws) → List (Maybe Nat) → Set
      Each-found r = First-and-rest (Found all r) (Each-finds all ks)
      Rest : Maybe (Reply c f δ m ws) → List (Maybe (Here c f δ))
      Rest r = map (back f δ p) (present (placed-at c f δ m ws I r ∷ map place-of ks))
      by : (r : Maybe (Reply c f δ m ws)) → ((i : Nat) → entry all (i + n) ≡ entry (Rest r) i) → Along c f δ m ws (present (r ∷ map row ks)) (Rest r)
         → Each-found r (slots n (placed-at c f δ m ws I r ∷ map place-of ks))
      by nothing  h a       = tt , each all n ks h a
      by (just w) h (b , a) = (h 0 , subst (Comes-back c f δ m ws w) (sym (h 0)) b) , each all (suc n) ks (λ i → trans (cong (entry all) (one-later i n)) (h (suc i))) a

  many-rows : (r : Rule) (ks : List Nat) → (opened c f δ (text (write-rows c f δ m ws r ks)) ≡ inr (states ks)) × Each-finds (states ks) ks (places (write-rows c f δ m ws r ks))
  many-rows r ks = text-back r ks , subst (Each-finds (states ks) ks) (sym (cong places (by-numbers r ks))) (each (states ks) 0 ks (λ i → cong (entry (states ks)) (no-more i)) (goes-on ks))
    where
    no-more : (i : Nat) → i + 0 ≡ i
    no-more zero    = refl
    no-more (suc i) = cong suc (no-more i)
