{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18E, the link to CA14G's machine. A round that was recorded for one caller gives
-- the very state in which the machine stands after that round for another caller that fits.
-- So whatever is done with the state next is the same too, one more resume or any other use.
module CA18E.Machine where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA11F.Meaning using (++-assoc ; ++-[] ; onto-[] ; rest)
open import CA13I.Replay using (Trace ; trace ; value ; each-of ; traced)
open import CA14G.Machine
open import CA14G.Bands
open import CA14G.Rounds using (Empty ; module Kept)
open import CA16C.Footprint
open import CA16C.Reuse using (after ; walk-traces ; values)
open import CA18E.Rebase
open import CA18E.Replay
open Keep

private variable
  A B : Set

private
  _⊹_ : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
  refl ⊹ refl = refl

  each-++ : (f : A → B) (xs ys : List A) → each-of f (xs ++ ys) ≡ each-of f xs ++ each-of f ys
  each-++ f []       ys = refl
  each-++ f (x ∷ xs) ys = cong (f x ∷_) (each-++ f xs ys)

  orElse : Maybe Bool → Maybe Bool → Maybe Bool
  orElse nothing  e = e
  orElse (just b) e = just b

  decided-++ : (i : ID) (Δ δ : Decisions) → decided i (Δ ++ δ) ≡ orElse (decided i Δ) (decided i δ)
  decided-++ i []            δ = refl
  decided-++ i ((j , b) ∷ Δ) δ with sameID i j
  ... | true  = refl
  ... | false = decided-++ i Δ δ

------------------------------------------------------------------------
-- What a choice that waits knows in the caller's state: the search's own decisions first,
-- and the caller's on every other key

own-first : (o : Owed A) (ε : Decisions) (j : ID) {b : Bool} → decided j (own o) ≡ just b → decided j (path (at ε o)) ≡ just b
own-first (owes Δ i l r) ε j e = trans (decided-++ j Δ ε) (cong (λ d → orElse d (decided j ε)) e)

caller-kept : (o : Owed A) (ε : Decisions) (j : ID) → decided j (own o) ≡ nothing → decided j (path (at ε o)) ≡ decided j ε
caller-kept (owes Δ i l r) ε j e = trans (decided-++ j Δ ε) (cong (λ d → orElse d (decided j ε)) e)

------------------------------------------------------------------------
-- The pieces are those of the machine

owed-defer    : (n : Nat) (Δ δ : Decisions) (t : Tree A) → each-of (at δ) (owed n Δ δ t) ≡ defer n (Δ ++ δ) t
owed-homeC    : (h : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A)
              → each-of (at δ) (owed-home h n Δ δ i l r) ≡ deferC (orElse h (decided i δ)) n (Δ ++ δ) i l r
owed-incomingC : (d : Maybe Bool) (n : Nat) (Δ δ : Decisions) (i : ID) (l r : Tree A)
              → each-of (at δ) (owed-incoming d n Δ δ i l r) ≡ deferC d n (Δ ++ δ) i l r
owed-defer n Δ δ (ret _)        = refl
owed-defer n Δ δ (choice i l r) = trans (owed-homeC (decided i Δ) n Δ δ i l r) (cong (λ d → deferC d n (Δ ++ δ) i l r) (sym (decided-++ i Δ δ)))
owed-defer n Δ δ fail           = refl
owed-homeC (just false) n Δ δ i l r = owed-defer n Δ δ l
owed-homeC (just true)  n Δ δ i l r = owed-defer n Δ δ r
owed-homeC nothing      n Δ δ i l r = owed-incomingC (decided i δ) n Δ δ i l r
owed-incomingC (just false) n       Δ δ i l r = owed-defer n Δ δ l
owed-incomingC (just true)  n       Δ δ i l r = owed-defer n Δ δ r
owed-incomingC nothing      zero    Δ δ i l r = refl
owed-incomingC nothing      (suc n) Δ δ i l r =
  trans (each-++ (at δ) (owed n ((i , false) ∷ Δ) δ l) _) (owed-defer n ((i , false) ∷ Δ) δ l ⊹ owed-defer n ((i , true) ∷ Δ) δ r)

outputs : Run A → List A
outputs p = each-of value (answers (traces p))

walk-outputs : (n : Nat) (Δ δ : Decisions) (t : Tree A) → outputs (walk n Δ δ t) ≡ answers (search n (Δ ++ δ) t)
walk-outputs n Δ δ t = trans (cong (λ o → each-of value (answers o)) (walk-traces n Δ δ t))
  (trans (same (answers (traced n (Δ ++ δ) t))) (cong answers (sym (values n (Δ ++ δ) t))))
  where
  same : (xs : List (Trace _)) → each-of value (each-of (after Δ) xs) ≡ each-of value xs
  same []                 = refl
  same (trace v _ _ ∷ xs) = cong (v ∷_) (same xs)

next-outputs : (g : Nat) (δ : Decisions) (os : List (Owed A)) → outputs (next-run g δ os) ≡ found (sides g (each-of (at δ) os))
next-outputs g δ []                  = refl
next-outputs g δ (owes Δ i l r ∷ os) =
  trans (each-++ value (answers (traces L)) _) (walk-outputs g ((i , false) ∷ Δ) δ l
    ⊹ trans (each-++ value (answers (traces R)) _) (walk-outputs g ((i , true) ∷ Δ) δ r ⊹ next-outputs g δ os))
  where
  L = walk g ((i , false) ∷ Δ) δ l
  R = walk g ((i , true) ∷ Δ) δ r

next-owed : (g : Nat) (δ : Decisions) (os : List (Owed A)) → each-of (at δ) (next-left g δ os) ≡ left-by (sides g (each-of (at δ) os))
next-owed g δ []                  = refl
next-owed g δ (owes Δ i l r ∷ os) =
  trans (each-++ (at δ) (owed g ((i , false) ∷ Δ) δ l) _) (owed-defer g ((i , false) ∷ Δ) δ l
    ⊹ trans (each-++ (at δ) (owed g ((i , true) ∷ Δ) δ r) _) (owed-defer g ((i , true) ∷ Δ) δ r ⊹ next-owed g δ os))

------------------------------------------------------------------------
-- A finished round is one state, whatever the pauses were

private
  onto-onto : (xs ys zs : List A) → onto (onto xs ys) zs ≡ onto ys (xs ++ zs)
  onto-onto []       ys zs = refl
  onto-onto (x ∷ xs) ys zs = onto-onto xs (x ∷ ys) zs

  turned : (xs : List A) → onto (onto xs []) [] ≡ xs
  turned xs = trans (onto-onto xs [] []) (++-[] xs)

  unturned : {xs ys : List A} → onto xs [] ≡ ys → xs ≡ onto ys []
  unturned {xs = xs} e = trans (sym (turned xs)) (cong (λ ys → onto ys []) e)

  behind : (vs xs : List A) → onto (onto vs xs) [] ≡ onto xs vs
  behind vs xs = trans (onto-onto vs xs []) (cong (onto xs) (++-[] vs))

  state≡ : {vs vs′ : List A} {ws ws′ : List (Waiting A)} → vs ≡ vs′ → ws ≡ ws′ → state vs [] ws ≡ state vs′ [] ws′
  state≡ refl refl = refl

  -- With nothing pending, what is given and what waits are the whole state.
  drained : (vs xs : List A) (us : List (Waiting A)) (σ : State A) → Empty (now σ)
          → Kept.answered σ ≡ onto vs xs → Kept.waiting σ ≡ us → σ ≡ state (onto xs vs) [] (onto us [])
  drained vs xs us (state vs′ [] ws) d a w = state≡ (trans (unturned a) (behind vs xs)) (unturned w)

  over : (vs : List A) (us : List (Waiting A)) (xs : List A) (q : Nat) (σ : State A) → Empty (now (resume q σ))
       → Kept.answered σ ≡ onto vs xs → Kept.waiting σ ≡ us → resume q σ ≡ state (onto xs vs) [] (onto us [])
  over vs us xs q σ d a w = drained vs xs us (resume q σ) d (trans (Kept.resume-answered q σ) a) (trans (Kept.resume-waiting q σ) w)

-- The machine for the caller δ, after its first round
first-state : (n q : Nat) (δ : Decisions) (t : Tree A) → Empty (now (resume q (start n δ t))) → resume q (start n δ t) ≡ restored [] δ (first n δ t)
first-state n q δ t d = over [] (each-of (at δ) (owed n [] δ t)) (given-by (first n δ t)) q (start n δ t) d
  (trans (++-[] _) (sym (walk-outputs n [] δ t))) (trans (++-[] _) (sym (owed-defer n [] δ t)))

-- And after a later one, from any state that stands between two rounds
next-state : (g q : Nat) (δ : Decisions) (vs : List A) (os : List (Owed A))
           → let σ = state vs [] (onto (each-of (at δ) os) []) in Empty (now (resume q (raise g σ))) → resume q (raise g σ) ≡ restored vs δ (next g δ os)
next-state g q δ vs os d = over vs (each-of (at δ) (next-left g δ os)) (given-by (next g δ os)) q (raise g (state vs [] ws)) d
  (cong (onto vs) (trans (cong found opened-now) (sym (next-outputs g δ os))))
  (trans (cong left-by opened-now) (sym (next-owed g δ os)))
  where
  ws = onto (each-of (at δ) os) []
  opened-now : opened g ws [] ≡ sides g (each-of (at δ) os)
  opened-now = trans (Kept.opened-sides g ws []) (cong (sides g) (turned (each-of (at δ) os)))

------------------------------------------------------------------------
-- What another caller may do with a recorded round

module _ (n : Nat) (t : Tree A) (δ ε : Decisions) (fits : Matches (asks (first n δ t)) ε) where

  -- Its machine would stand in this state.
  first-replayed : (q : Nat) → Empty (now (resume q (start n ε t))) → resume q (start n ε t) ≡ restored [] ε (first n δ t)
  first-replayed q d = trans (first-state n q ε t d) (cong (restored [] ε) (same-first n t δ ε fits))

  -- So it can go on from there by itself, and needs no more agreement with δ. `use` can be
  -- one more resume with any quota, a request, or many rounds.
  go-on : (use : State A → B) (q : Nat) → Empty (now (resume q (start n ε t))) → use (resume q (start n ε t)) ≡ use (restored [] ε (first n δ t))
  go-on use q d = cong use (first-replayed q d)

  one-more : (g p q : Nat) → Empty (now (resume q (start n ε t)))
           → resume p (raise g (resume q (start n ε t))) ≡ resume p (raise g (restored [] ε (first n δ t)))
  one-more g p = go-on (λ σ → resume p (raise g σ))

  -- To take the next round from the record too, it must also fit what that round asked.
  next-replayed : (g p q : Nat) → Matches (asks (next g δ (owed n [] δ t))) ε
                → Empty (now (resume q (start n ε t))) → Empty (now (resume p (raise g (resume q (start n ε t)))))
                → resume p (raise g (resume q (start n ε t))) ≡ restored (onto (given-by (first n δ t)) []) ε (next g δ (owed n [] δ t))
  next-replayed g p q more d e = trans (one-more g p q d)
    (trans (next-state g p ε _ (owed n [] δ t) (subst (λ σ → Empty (now (resume p (raise g σ)))) (first-replayed q d) e))
      (cong (restored _ ε) (same-next g (owed n [] δ t) δ ε more)))
