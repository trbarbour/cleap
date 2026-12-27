{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29C, closed cases with numbers written by hand: where the list looks at fewer bits and where
-- the index does, a plan that is left early, and what goes wrong without a part of the account.
module CA29C.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program using (Keys ; Bits ; Guards ; Term ; Var ; map ; var ; bit ; _≐_ ; _≠_)
open import CA18D.Word using (length)
open import CA19B.Plan
open import CA19B.Told using (told ; later)
open import CA23G.Reader using (read ; ends)
open import CA27D.Cost using (asking ; writing)
open import CA27D.Exact using (indexed-right)
open import CA27D.Index using (indexed)
open import CA29C.Cost
open import CA29C.Exact using (early)
open import CA29C.Reader
open import CA29C.Whole
open import Agda.Builtin.Nat using (_<_)

------------------------------------------------------------------------
-- Names. `behind L i` is `i` with L equal bits in front.

behind : Nat → ID → ID
behind zero    i = i
behind (suc L) i = false ∷ behind L i

-- 1 to 8, with the lowest bit first
one two three four five six seven eight : ID
one   = true ∷ []
two   = false ∷ true ∷ []
three = true ∷ true ∷ []
four  = false ∷ false ∷ true ∷ []
five  = true ∷ false ∷ true ∷ []
six   = false ∷ true ∷ true ∷ []
seven = true ∷ true ∷ true ∷ []
eight = false ∷ false ∷ false ∷ true ∷ []

all-behind : (L n : Nat) → Keys n → Keys n
all-behind L zero    _        = tt
all-behind L (suc n) (i , is) = behind L i , all-behind L n is

up-to-four : Nat → Keys 4
up-to-four L = all-behind L 4 (one , two , three , four , tt)
up-to-five : Nat → Keys 5
up-to-five L = all-behind L 5 (one , two , three , four , five , tt)
up-to-eight : Nat → Keys 8
up-to-eight L = all-behind L 8 (one , two , three , four , five , six , seven , eight , tt)

decided-true : (n : Nat) → Keys n → Decisions
decided-true zero    _        = []
decided-true (suc n) (i , is) = (i , true) ∷ decided-true n is

------------------------------------------------------------------------
-- 1. Bits looked at: by the list, and by the index

both-ways : (n : Nat) → Decisions → Keys n → Nat × Nat
both-ways n δ ks = listing n δ ks , indexing n δ ks

pair : {a b c d : Nat} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
pair refl refl = refl

-- Different names with 20 bits in common: the list is ahead up to four, and the index from five on.
four-names : both-ways 4 [] (up-to-four 20) ≡ (128 , 152)
four-names = pair refl refl
five-names : both-ways 5 [] (up-to-five 20) ≡ (214 , 196)
five-names = pair refl refl
eight-names : both-ways 8 [] (up-to-eight 20) ≡ (603 , 335)
eight-names = pair refl refl

-- With no bit in common the list is ahead for longer.
five-short : both-ways 5 [] (up-to-five 0) ≡ (14 , 16)
five-short = pair refl refl
eight-short : both-ways 8 [] (up-to-eight 0) ≡ (43 , 35)
eight-short = pair refl refl

-- One name eight times: the same
one-name : both-ways 8 [] (copies 8 (behind 20 one)) ≡ (154 , 154)
one-name = pair refl refl

-- Eight decisions. The index writes them all, also if the only position has the newest of them. The list
-- finds that one at once.
δ₈ : Decisions
δ₈ = decided-true 8 (up-to-eight 20)

newest-decided : both-ways 1 δ₈ (behind 20 one , tt) ≡ (22 , 202)
newest-decided = pair refl refl
-- The same decisions and four different open names
nine ten eleven twelve : ID
nine   = true ∷ false ∷ false ∷ true ∷ []
ten    = false ∷ true ∷ false ∷ true ∷ []
eleven = true ∷ true ∷ false ∷ true ∷ []
twelve = false ∷ false ∷ true ∷ true ∷ []
after-eight : both-ways 4 δ₈ (all-behind 20 4 (nine , ten , eleven , twelve , tt)) ≡ (824 , 367)
after-eight = pair refl refl

-- An account of the index without the writes for the decisions
without-opening : (n : Nat) → Decisions → Keys n → Nat
without-opening n δ ks = asking n δ ks + writing n δ ks

-- The premises of `enough-names` with equal beginnings of 40 bits: 6 * 45 ≤ 7 * 41
proved-for-eight : indexing 8 [] (up-to-eight 40) ≤ listing 8 [] (up-to-eight 40)
proved-for-eight = enough-names (behind 40 []) 44 7 (up-to-eight 40) refl (tt , tt , tt , tt , tt , tt , tt , tt , tt) (tt , tt , tt , tt , tt , tt , tt , tt , tt) tt

------------------------------------------------------------------------
-- 2. Conditions and places. Without decisions the two are the same. With them CA19B binds a later
-- position to the first one, and the index binds it to the bit.

place : {n : Nat} → Var n → Nat
place {suc n} (inl _) = 0
place {suc n} (inr x) = suc (place x)

place-in : {n : Nat} → Term n → Nat
place-in (var x) = place x
place-in (bit _) = 0

places : {n : Nat} → Guards n → Nat
places []             = 0
places ((s ≐ t) ∷ gs) = place-in s + place-in t + places gs
places ((s ≠ t) ∷ gs) = place-in s + place-in t + places gs

-- two, one, one, one
two-ones : Keys 4
two-ones = two , one , one , one , tt

-- The shortest name there is, and long ones: the same places
no-names : (places (told 8 [] (copies 8 [])) ≡ 28) × (places (told 8 [] (copies 8 (behind 20 one))) ≡ 28) × (places (told 8 [] (up-to-eight 20)) ≡ 0)
no-names = refl , refl , refl

with-a-decision : (places (told 4 [] two-ones) ≡ 7) × (places (indexed 4 [] two-ones) ≡ 7)
                × (places (told 4 ((one , true) ∷ []) two-ones) ≡ 8) × (places (indexed 4 ((one , true) ∷ []) two-ones) ≡ 6)
with-a-decision = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. A plan of three blocks behind two draws, that a client leaves early

names-of : (n : Nat) → Bits n → List Bool
names-of zero    _       = []
names-of (suc n) (b , ρ) = b ∷ names-of n ρ

all-zero : (n : Nat) → Guards n
all-zero zero    = []
all-zero (suc n) = var (inl tt) ≐ bit false ∷ map later (all-zero n)

three-blocks : Plan (List Bool)
three-blocks = split one (block 2 (two , two , tt) [] (names-of 2))
  (split two (block 5 (up-to-five 20) (all-zero 5) (names-of 5)) (block 2 (one , two , tt) [] (names-of 2)))

-- All four answers, in order, by each reader
answers-by-hand : (read-by indexed 7 [] three-blocks 9 ≡ (false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ [])
                × (read-by told 7 [] three-blocks 9 ≡ read-by indexed 7 [] three-blocks 9) × (read 7 [] three-blocks 9 ≡ read-by indexed 7 [] three-blocks 9)
                × (ends 7 [] three-blocks ≡ exhausted)
answers-by-hand = refl , refl , refl , refl

-- With fuel 6 the middle block isn't paid. It costs no name bits then.
middle-unpaid : (read-by indexed 6 [] three-blocks 9 ≡ (false ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ (true ∷ true ∷ []) ∷ []) × (ends 6 [] three-blocks ≡ cut)
              × ((bill indexed indexing 6 [] (branches three-blocks) 9 < bill indexed indexing 7 [] (branches three-blocks) 9) ≡ true)
middle-unpaid = refl , refl , refl

-- The bits for 0, 1, 2, 3, 4 and more answers, by the list and by the index
bills : Nat → Nat × Nat
bills q = bill told listing 7 [] (branches three-blocks) q , bill indexed indexing 7 [] (branches three-blocks) q

for-each-answer : (bills 0 ≡ (0 , 0)) × (bills 1 ≡ (4 , 6)) × (bills 2 ≡ (4 , 6)) × (bills 3 ≡ (233 , 207)) × (bills 4 ≡ (240 , 214)) × (bills 9 ≡ (240 , 214))
for-each-answer = pair refl refl , pair refl refl , pair refl refl , pair refl refl , pair refl refl , pair refl refl

-- The first block has two answers. A request for two of them doesn't see the blocks behind it, by `early`.
first-block others : List (Branch (List Bool))
first-block = branch ((one , false) ∷ []) 2 (two , two , tt) [] (names-of 2) ∷ []
others = map (via one true) (branches (split two (block 5 (up-to-five 20) (all-zero 5) (names-of 5)) (block 2 (one , two , tt) [] (names-of 2))))

left-early : reading indexed 7 [] (first-block ++ others) 2 ≡ reading indexed 7 [] first-block 2
left-early = early {indexed} indexed-right 7 [] first-block others 2 tt

------------------------------------------------------------------------
-- 4. Conditions without the decisions give rows that are not the search's.

forgetful : Telling
forgetful n δ ks = indexed n [] ks

one-again : Plan (List Bool)
one-again = split one (block 0 tt [] (names-of 0)) (block 1 (one , tt) [] (names-of 1))

decision-lost : (length (read-by forgetful 1 [] one-again 9) ≡ 3) × (length (read-by indexed 1 [] one-again 9) ≡ 2) × (length (read 1 [] one-again 9) ≡ 2)
decision-lost = refl , refl , refl
