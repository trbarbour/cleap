{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29C: a client that reads a plan can't see how the keys were told. Any conditions that hold
-- of exactly the consistent rows give CA23G's answers, in their order and with repetitions, for any
-- number of answers. If the request ends inside the first blocks, the others don't matter.
module CA29C.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA13H.Enumerate using (listed ; listed?)
open import CA14C.Program using (Keys ; Bits ; Guards ; satisfies ; map)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA15A.Solve using (store ; by-store)
open import CA15A.Translate using (row)
open import CA18D.Word using (consistent ; need ; length)
open import CA19B.Told using (told ; told-right ; solved)
open import CA19B.Plan
open import CA19B.Exact using (exact-plan)
open import CA23G.Cursor
open import CA23G.Reader using (At ; at ; shown ; read)
open import CA23G.Right using (read-store)
open import CA27D.Exact using (indexed-right)
open import CA27D.Index using (indexed)
open import CA28A.Exact using (same-solutions)
open import CA29C.Reader

-- What the conditions have to say
Right : Telling → Set
Right tell = (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → satisfies n (tell n δ ks) ρ ≡ consistent n δ ks ρ

module _ {tell : Telling} (right : Right tell) {A : Set} (f : Nat) (δ : Decisions) where

  private
    From : Maybe (At {A} f δ) → List A → Set
    From = Gives (shown f δ) (after tell f δ)

    -- The rows of a block, and then what the blocks behind it give
    through : (β : Branch A) (σ : Store (width β)) (βs : List (Branch A)) (ys : List A) → From (seek tell f δ βs) ys
            → (m : Maybe (Val (width β))) (ρs : List (Val (width β))) → Gives itself (next-in (width β) σ) m ρs
            → From (moved tell f δ β σ m βs) (map (result β) (map (row (width β)) ρs) ++ ys)
    through β σ βs ys h m []       refl                   = h
    through β σ βs ys h m (ρ ∷ ρs) (_ , refl , refl , g) = at β σ ρ βs , refl , refl , through β σ βs ys h (next-in (width β) σ ρ) ρs g

    rows-of : (β : Branch A) (r : Maybe (Store (width β))) (βs : List (Branch A)) (ys : List A) → From (seek tell f δ βs) ys
            → From (opened tell f δ β r βs) (map (result β) (map (row (width β)) (listed? (width β) r)) ++ ys)
    rows-of β nothing  βs ys h = h
    rows-of β (just σ) βs ys h = through β σ βs ys h (just (first-in (width β) σ)) (listed (width β) σ) (gives-listed (width β) σ)

  -- For any list of blocks
  gives-observed : (βs : List (Branch A)) → From (seek tell f δ βs) (answers (all-observed f δ βs))
  gives-observed []       = refl
  gives-observed (β ∷ βs) = into (enter δ (route β))
    where
    into : (e : Entry) → From (entering tell f δ β e βs) (answers (join (entered e f (width β) (keys β) (guards β) (result β)) (all-observed f δ βs)))
    into nothing        = gives-observed βs
    into (just (t , ε)) = by (≤-or-more (t + need (width β) ε (keys β)) f)
      where
      by : (c : (t + need (width β) ε (keys β) ≤ f) ⊎ (suc f ≤ t + need (width β) ε (keys β)))
         → From (paying tell f δ β ε (t + need (width β) ε (keys β)) c βs) (answers (at-fuel {n = t + need (width β) ε (keys β)} {f} c (map (result β) (solved (width β) ε (keys β) (guards β)))) ++ answers (all-observed f δ βs))
      by (inl _) = subst (λ ρs → From (opened tell f δ β (store (width β) (tell (width β) ε (keys β) ++ guards β)) βs) (map (result β) ρs ++ answers (all-observed f δ βs)))
        (same-solutions (width β) ε (keys β) (tell (width β) ε (keys β)) (guards β) (right (width β) ε (keys β)))
        (rows-of β (store (width β) (tell (width β) ε (keys β) ++ guards β)) βs _ (gives-observed βs))
      by (inr _) = gives-observed βs

  -- THE FIRST q ANSWERS OF THE STORE'S ACCOUNT, for every q
  reads : (βs : List (Branch A)) (q : Nat) → reading tell f δ βs q ≡ firsts q (answers (all-observed f δ βs))
  reads βs q = ask-firsts q (seek tell f δ βs) _ (gives-observed βs)

  -- A request goes on where the last one ended.
  reads-on : (βs : List (Branch A)) (q r : Nat) → ask (shown f δ) (after tell f δ) r (later-on (shown f δ) (after tell f δ) q (seek tell f δ βs)) ≡ firsts r (without q (answers (all-observed f δ βs)))
  reads-on βs q r = ask-firsts r _ _ (goes-on q (seek tell f δ βs) _ (gives-observed βs))

------------------------------------------------------------------------
-- The two readers, CA23G's, and the search

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  same-as-landed : {tell : Telling} → Right tell → (q : Nat) → read-by tell f δ p q ≡ read f δ p q
  same-as-landed right q = trans (reads right f δ (branches p) q) (sym (read-store f δ p q))

  by-list : (q : Nat) → read-by told f δ p q ≡ read f δ p q
  by-list = same-as-landed told-right

  by-index : (q : Nat) → read-by indexed f δ p q ≡ read f δ p q
  by-index = same-as-landed indexed-right

  by-search : (q : Nat) → read-by indexed f δ p q ≡ firsts q (answers (search f δ (tree p)))
  by-search q = trans (reads indexed-right f δ (branches p) q) (cong (λ o → firsts q (answers o)) (sym (exact-plan p f δ)))

------------------------------------------------------------------------
-- An early cut: if the first blocks have q answers, the blocks behind them aren't seen.

private
  firsts-++ : {A : Set} (q : Nat) (xs ys : List A) → q ≤ length xs → firsts q (xs ++ ys) ≡ firsts q xs
  firsts-++ zero    xs       ys h = refl
  firsts-++ (suc q) (x ∷ xs) ys h = cong (x ∷_) (firsts-++ q xs ys h)

  ++-assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  observed-++ : {A : Set} (f : Nat) (δ : Decisions) (βs γs : List (Branch A)) → answers (all-observed f δ (βs ++ γs)) ≡ answers (all-observed f δ βs) ++ answers (all-observed f δ γs)
  observed-++ f δ []       γs = refl
  observed-++ f δ (β ∷ βs) γs = trans (cong (answers (observed f δ β) ++_) (observed-++ f δ βs γs)) (sym (++-assoc (answers (observed f δ β)) _ _))

early : {tell : Telling} → Right tell → {A : Set} (f : Nat) (δ : Decisions) (βs γs : List (Branch A)) (q : Nat)
      → q ≤ length (answers (all-observed f δ βs)) → reading tell f δ (βs ++ γs) q ≡ reading tell f δ βs q
early right f δ βs γs q h = trans (reads right f δ (βs ++ γs) q) (trans (cong (firsts q) (observed-++ f δ βs γs))
  (trans (firsts-++ q (answers (all-observed f δ βs)) _ h) (sym (reads right f δ βs q))))
