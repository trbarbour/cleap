{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19L, closed cases with results written by hand. Most are about the second number of
-- the generated `loose 2`. Its keys are named here by what they decide.
module CA19L.Controls where

open import Kics.Base
open import Kics.Bag using (cong ; sym ; trans)
open import Kics.Runtime
open import CA13I.Replay using (trace ; each-of)
open import CA14G.Machine
open import CA16C.Footprint using (Need ; matches ; Matches ; footprint)
open import CA17A.Words using (Word ; marked)
open import CA18E.Rebase hiding (at)
open import CA18E.Replay using (same-labels)
open import CA19L.Record
open import CA19L.Query
open Keep

private
  size : {A : Set} → List A → Nat
  size []       = 0
  size (_ ∷ xs) = suc (size xs)

  key-of : Nat → List Need → ID
  key-of _       []             = []
  key-of zero    ((i , _) ∷ _)  = i
  key-of (suc n) (_ ∷ xs)       = key-of n xs

  caller : Nat → List Decisions → Decisions
  caller _       []       = []
  caller zero    (δ ∷ _)  = δ
  caller (suc j) (_ ∷ δs) = caller j δs

  nothing-left : {A : Set} → List A → Bool
  nothing-left []      = true
  nothing-left (_ ∷ _) = false

-- The bound is 2, or 1 or 0 after its first key. The number is the bound, or less.
t : Tree Nat
t = second-number 2

-- Kept at their last places
every-key : List Need
every-key = needs (keep t 9 [])

bound₁ value₂ bound₂ value₁ : ID
bound₁ = key-of 0 every-key
value₂ = key-of 1 every-key
bound₂ = key-of 2 every-key
value₁ = key-of 3 every-key

written-out : t ≡ choice bound₁ (choice value₁ (ret 2) (choice value₂ (ret 1) (ret 0))) (choice bound₂ (choice value₁ (ret 1) (ret 0)) (ret 0))
written-out = refl
-- `value₁` is asked twice, once for each bound above 0.
questions : (size (asks (first 9 [] t)) ≡ 5) × (size every-key ≡ 4)
questions = refl , refl

------------------------------------------------------------------------
-- 1. The generated query itself: the callers are the first numbers 2, 1 and 0

one two three : Decisions
one   = caller 0 (callers 2)
two   = caller 1 (callers 2)
three = caller 2 (callers 2)

-- They have decided one, two and two keys, none of them a key of `t`.
how-long : each-of size (callers 2) ≡ 1 ∷ 2 ∷ 2 ∷ []
how-long = refl

record-one : (n : Nat) → Kept t n
record-one n = keep t n one

all-fit : each-of (λ ε → matches (needs (record-one 1)) ε) (callers 2) ≡ true ∷ true ∷ true ∷ []
all-fit = refl

-- Limit 1: the first keys of both draws are asked, and two choices wait. Each caller gets them with ITS path.
served-three : serve 9 (record-one 1) three
             ≡ state [] [] (waits ((bound₁ , true) ∷ three) bound₂ (choice value₁ (ret 1) (ret 0)) (ret 0)
                          ∷ waits ((bound₁ , false) ∷ three) value₁ (ret 2) (choice value₂ (ret 1) (ret 0)) ∷ [])
served-three = refl
fresh-three : serve 9 (record-one 1) three ≡ resume 9 (start 1 three t)
fresh-three = serve-right 9 (record-one 1) three tt

-- Then the next request, whatever it is
next-three : (g q : Nat) → resume q (raise g (serve 9 (record-one 1) three)) ≡ resume q (raise g (resume 9 (start 1 three t)))
next-three g q = same-request (λ σ → resume q (raise g σ)) 9 (record-one 1) three tt

------------------------------------------------------------------------
-- 2. The limit. Inside one search of the pair with the limit 6 the three callers have 5, 4 and 4 left.

left-of-six : left-over 2 6 ≡ 5 ∷ 4 ∷ 4 ∷ []
left-of-six = refl
-- The record of the first caller fits none of the others, and that of the second one the third.
by-limit : (fits (any 5 (keep t 5 one)) 4 two ≡ false) × (fits (any 4 (keep t 4 two)) 4 three ≡ true)
by-limit = refl , refl
-- The questions alone would let the wrong limit through.
limit-not-asked : matches (needs (keep t 0 one)) (two) ≡ true
limit-not-asked = refl
other-limit : (size (later (restored [] two (page (keep t 0 one)))) ≡ 1) × (size (later (resume 9 (start 1 two t))) ≡ 2)
other-limit = refl , refl

-- In the generated `triangle` the callers differ in keys that are asked. No record serves another caller.
none-fits : each-of (λ δ → each-of (λ ε → matches (needs (keep (same-second 2) 9 δ)) ε) (triangle-callers 2)) (triangle-callers 2)
          ≡ (true ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ []) ∷ []
none-fits = refl

------------------------------------------------------------------------
-- 3. One key of the record changed: open for the record, decided by the caller

changed : Decisions
changed = (value₂ , true) ∷ two

-- With limit 2 it is asked, and left open.
changed-misses : matches (needs (record-one 2)) changed ≡ false
changed-misses = refl
changed-served : (latest (serve 9 (record-one 2) changed) ≡ 0 ∷ 0 ∷ 2 ∷ []) × (latest (restored [] changed (page (record-one 2))) ≡ 0 ∷ 2 ∷ [])
changed-served = refl , refl

------------------------------------------------------------------------
-- 4. The same key with limit 1. The first round doesn't ask for it, and the next one does.

unasked : matches (needs (record-one 1)) changed ≡ true
unasked = refl

two-rounds : History t 1 0
two-rounds = keep-both t 1 0 one

second-page-misses : matches (needs₂ two-rounds) changed ≡ false
second-page-misses = refl
-- What the caller has to get, and what the second page has
next-differs : (latest (serve-both 9 two-rounds 0 changed) ≡ 0 ∷ 0 ∷ 2 ∷ [])
             × (latest (restored (onto (given-by (page (begun two-rounds))) []) changed (page₂ two-rounds)) ≡ 0 ∷ 2 ∷ [])
next-differs = refl , refl
next-right : serve-both 9 two-rounds 0 changed ≡ resume 9 (raise 0 (resume 9 (start 1 changed t)))
next-right = serve-both-right 9 two-rounds 0 changed tt tt

-- A caller of the query fits both pages.
two-fits : matches (needs (begun two-rounds)) two && matches (needs₂ two-rounds) two ≡ true
two-fits = refl

------------------------------------------------------------------------
-- 5. The growth. The second page was made with the step 0, and the caller takes the step 1.

grown : serve-both 9 two-rounds 1 two ≡ resume 9 (raise 1 (resume 9 (start 1 two t)))
grown = serve-both-right 9 two-rounds 1 two tt tt
grown-differs : (latest (serve-both 9 two-rounds 1 two) ≡ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 2 ∷ []) × (latest (serve-both 9 two-rounds 0 two) ≡ 0 ∷ 2 ∷ [])
grown-differs = refl , refl

------------------------------------------------------------------------
-- 6. A key that is asked only on the way to failures. This tree is written by hand, since `loose` never fails.

barren : Tree Nat
barren = choice bound₁ (ret 7) (choice value₁ fail fail)

asked-in-vain : matches (needs (keep barren 1 [])) ((value₁ , false) ∷ []) ≡ false
asked-in-vain = refl
-- The answers are the same, and the end of the search is not.
end-differs : (latest (serve 9 (keep barren 1 []) ((value₁ , false) ∷ [])) ≡ latest (restored [] [] (page (keep barren 1 []))))
            × (nothing-left (later (serve 9 (keep barren 1 []) ((value₁ , false) ∷ []))) ≡ true)
            × (nothing-left (later (restored [] [] (page (keep barren 1 [])))) ≡ false)
end-differs = refl , refl , refl

------------------------------------------------------------------------
-- 7. The path of the caller that was recorded. It has decided a key that the first round doesn't ask for.

made-by-changed : Kept t 1
made-by-changed = keep t 1 changed

-- `two` fits. With its own path it is asked again in the next round, and with the old one it isn't.
old-path-fits : matches (needs made-by-changed) two ≡ true
old-path-fits = refl
own-path : resume 9 (raise 0 (serve 9 made-by-changed two)) ≡ resume 9 (raise 0 (resume 9 (start 1 two t)))
own-path = same-request (λ σ → resume 9 (raise 0 σ)) 9 made-by-changed two tt
old-path : (latest (resume 9 (raise 0 (serve 9 made-by-changed two))) ≡ 0 ∷ 2 ∷ [])
         × (latest (resume 9 (raise 0 (restored [] (made made-by-changed) (page made-by-changed)))) ≡ 0 ∷ 0 ∷ 2 ∷ [])
old-path = refl , refl

------------------------------------------------------------------------
-- 8. Replies with labels: each value with its place in the tree. The two 1s and the three 0s are told apart.

labelled : latest (serve 20 (keep (marked t) 3 one) three)
         ≡ ((true ∷ true ∷ []) , 0) ∷ ((true ∷ false ∷ true ∷ []) , 0) ∷ ((true ∷ false ∷ false ∷ []) , 1)
         ∷ ((false ∷ true ∷ true ∷ []) , 0) ∷ ((false ∷ true ∷ false ∷ []) , 1) ∷ ((false ∷ false ∷ []) , 2) ∷ []
labelled = refl
-- The check made for `t` is enough for the labelled tree.
labels-follow : first 3 three (marked t) ≡ first 3 one (marked t)
labels-follow = same-labels 3 t one three (refl , refl , refl , refl , refl , tt)
