{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35N, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A line is as in CA34T.Program, whose requests are all answered here too. New are, with the same arguments as `w` there:
--   j s d w u KS NS R      CA34T's text, written with the index
--   e s d w u KS NS R      only how many places the text has and the reference for each number, a dash for a miss: with the index
--   g s d w u KS NS R      the same by CA34T's scan
--   k s d w u KS NS R      how many bits the keys of all these places have together, so that every key is made to its end
module CA35N.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (Plan)
open import CA22B.Text using (Symbol)
open import CA29G.Route using (solved)
open import CA31I.Place using (Place ; slip)
open import CA31T.Index using (Index ; made)
open import CA32H.Levels using (root)
open import CA32H.Pages using (All-blocks)
open import CA32I.Codec using (_then_ ; listed ; name) renaming (number to a-number)
open import CA32I.Program using (parts ; texts ; number)
open import CA32I.Saved using (Code ; saved ; meaning) renaming (decode to decode-one)
open import CA32T.Program using (all-in ; requested) renaming (written to symbols)
open import CA33I.Together using (Bundle ; bundle)
open import CA33T.Many using (Rule ; rule ; selected ; placed-at)
open import CA34T.Once using (Reference ; Shared ; as-shared)
open import CA34T.Program using () renaming (line to earlier-line)
open import CA35N.Indexed
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

amount : {A : Set} → List A → Nat
amount []       = 0
amount (_ ∷ xs) = suc (amount xs)

shown : List Reference → String
shown []             = "\n"
shown (nothing ∷ is) = " -" & shown is
shown (just i ∷ is)  = " " & (primShowNat i & shown is)

references : Shared → String
references (bundle _ zs , is) = primShowNat (amount zs) & (":" & shown is)

key-bits : {A : Set} {f : Nat} {δ : Decisions} {p : Plan A} → Nat → List (Maybe (Place f δ p)) → Nat
key-bits n []             = n
key-bits n (nothing ∷ xs) = key-bits n xs
key-bits n (just x ∷ xs)  = key-bits (bits n (key x)) xs
  where
  bits : Nat → List Bool → Nat
  bits n []       = n
  bits n (_ ∷ bs) = bits (suc n) bs

module _ (c : Code) (f : Nat) (δ : Decisions) (m : Nat) (ws : Keys m) (r : Rule) (ks : List Nat) where

  asked-for : List (Maybe (Place f δ (meaning c)))
  asked-for = from (made m ws δ (meaning c)) (root m zero (solved m ws δ f (meaning c)))
    where
    from : Index m ws δ (meaning c) → All-blocks m ws δ f (meaning c) → List (Maybe (Place f δ (meaning c)))
    from I R = map (placed-at c f δ m ws I) (selected c f δ m ws I R r ks)

  text by-index by-scan of-keys : String
  text     = symbols (write-indexed c f δ m ws r ks) & "\n"
  by-index = references (as-indexed c f δ asked-for)
  by-scan  = references (as-shared c f δ asked-for)
  of-keys  = primShowNat (key-bits 0 asked-for) & "\n"

line : List Char → String
line cs = by (parts cs)
  where
  Way : Set
  Way = (c : Code) (f : Nat) (δ : Decisions) (m : Nat) → Keys m → Rule → List Nat → String
  said : Maybe String → String
  said nothing  = "not a request\n"
  said (just s) = s
  with-rows : Way → Maybe (List (List Symbol)) → String
  with-rows way (just (s ∷ d ∷ w ∷ u ∷ ws ∷ ks ∷ r ∷ [])) = said (number s then λ s → number d then λ d → number w then λ w → number u then λ u →
    all-in (listed name) ws then λ ws → all-in (listed a-number) ks then λ ks → decode-one r then λ (saved _ c (slip f δ _ _)) →
    just (way c f δ (fst (requested ws)) (snd (requested ws)) (rule d w u s) ks))
  with-rows _   _                                         = "not a request\n"
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('j' ∷ []) = with-rows text
  answer ('e' ∷ []) = with-rows by-index
  answer ('g' ∷ []) = with-rows by-scan
  answer ('k' ∷ []) = with-rows of-keys
  answer _          = λ _ → earlier-line cs
  by : List (List Char) → String
  by []       = earlier-line cs
  by (e ∷ ws) = answer e (texts ws)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
