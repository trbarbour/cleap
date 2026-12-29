{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33I, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A line is a letter and then texts, each behind a space, as in CA32I and CA32T: a REQUEST R is a saved text whose
-- place is empty, KS are keys, NS are row numbers, `s` is the size of a chunk less one, and `d` is how many levels may be kept:
--   b s d KS NS R      one text for the rows with these numbers
--   a s d KS NS R      their single texts, a semicolon behind each
--   m k R T            another process: for each place of the text T its status and k answers from there, a semicolon behind each,
--                      or a dash for a place that isn't there; or what is wrong with T
--   f k R T            the same for the first place alone
--   i k R T T ...      the same from single texts. What is wrong is said for each
--   p s d k KS NS R    the same without a text: the rows are asked for again by number, and their places used at once
module CA33I.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (slip)
open import CA31T.Index using (Index ; made)
open import CA31T.Readers using (back-with ; place-at)
open import CA32H.Pages using (with-following-levels)
open import CA32I.Codec using (_then_ ; listed ; name) renaming (number to a-number)
open import CA32I.Program using (parts ; texts ; number)
open import CA32I.Saved
open import CA32T.Program using (all-in ; Request ; requested ; written ; answers)
open import CA32T.Reader
open import CA33I.Together using (Unfit ; opened ; text-of-rows)
import CA33I.Together as All
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

unfit : Unfit → String
unfit All.malformed     = "malformed"
unfit All.other-version = "other version"
unfit All.other-plan    = "other plan"
unfit All.other-run     = "other run"

refused : Refusal → String
refused malformed     = "malformed;"
refused other-version = "other version;"
refused other-plan    = "other plan;"
refused other-run     = "other run;"
refused no-such-place = "-;"

module _ (c : Code) (f : Nat) (δ : Decisions) (k : Nat) where

  each : List (Maybe (Here c f δ)) → String
  each []             = "\n"
  each (nothing ∷ hs) = "-;" & each hs
  each (just s ∷ hs)  = answers c f δ k s (";" & each hs)

  whole : Unfit ⊎ List (Maybe (Here c f δ)) → String
  whole (inl r)  = unfit r & "\n"
  whole (inr hs) = each hs

  first : Unfit ⊎ List (Maybe (Here c f δ)) → String
  first (inr (h ∷ _)) = each (h ∷ [])
  first r             = whole r

  singly : List (List Symbol) → String
  singly []       = "\n"
  singly (t ∷ ts) = by (restore c f δ t)
    where
    by : Refusal ⊎ Here c f δ → String
    by (inl r) = refused r & singly ts
    by (inr s) = answers c f δ k s (";" & singly ts)

  -- One index of the plan for all rows
  again : (m : Nat) (ws : Keys m) (d s : Nat) → List Nat → String
  again m ws d s ks = by (made m ws δ (meaning c))
    where
    by : Index m ws δ (meaning c) → String
    by I = each (map stood (with-following-levels m ws δ f (meaning c) d s ks))
      where
      stood : Maybe (Reply c f δ m ws) → Maybe (Here c f δ)
      stood nothing        = nothing
      stood (just (ρ , _)) = back-with m ws δ f (meaning c) I (place-at m ws δ f (meaning c) I ρ)

line : List Char → String
line [] = ""
line cs = by (parts cs)
  where
  no : String
  no = "not a request\n"
  said : Maybe String → String
  said nothing  = no
  said (just s) = s
  Rows : Set
  Rows = Nat × Nat × Request × List Nat
  rows : List Symbol → List Symbol → List Symbol → List Symbol → Maybe Rows
  rows s d ws ks = number s then λ s → number d then λ d → all-in (listed name) ws then λ ws → all-in (listed a-number) ks then λ ks → just (s , d , requested ws , ks)
  together singles : Rows → Saved → Maybe String
  together (s , d , (m , ws) , ks) (saved _ c (slip f δ _ _)) = just (written (text-of-rows c f δ (fresh c f δ m ws d) s ks) & "\n")
  singles  (s , d , (m , ws) , ks) (saved _ c (slip f δ _ _)) = just (go (numbered c f δ m ws (fresh c f δ m ws d) s ks))
    where
    go : List (Maybe (Told c f δ m ws)) → String
    go []                  = "\n"
    go (nothing ∷ rs)      = go rs
    go (just (_ , t) ∷ rs) = written t & ";" & go rs
  opening only-first : Nat → List Symbol → Saved → Maybe String
  opening    k t (saved _ c (slip f δ _ _)) = just (whole c f δ k (opened c f δ t))
  only-first k t (saved _ c (slip f δ _ _)) = just (first c f δ k (opened c f δ t))
  restoring : Nat → List (List Symbol) → Saved → Maybe String
  restoring k ts (saved _ c (slip f δ _ _)) = just (singly c f δ k ts)
  repeating : Rows → Nat → Saved → Maybe String
  repeating (s , d , (m , ws) , ks) k (saved _ c (slip f δ _ _)) = just (again c f δ k m ws d s ks)
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('b' ∷ []) (just (s ∷ d ∷ ws ∷ ks ∷ r ∷ []))     = said (rows s d ws ks then λ x → decode r then together x)
  answer ('a' ∷ []) (just (s ∷ d ∷ ws ∷ ks ∷ r ∷ []))     = said (rows s d ws ks then λ x → decode r then singles x)
  answer ('m' ∷ []) (just (k ∷ r ∷ t ∷ []))               = said (number k then λ k → decode r then opening k t)
  answer ('f' ∷ []) (just (k ∷ r ∷ t ∷ []))               = said (number k then λ k → decode r then only-first k t)
  answer ('i' ∷ []) (just (k ∷ r ∷ ts))                   = said (number k then λ k → decode r then restoring k ts)
  answer ('p' ∷ []) (just (s ∷ d ∷ k ∷ ws ∷ ks ∷ r ∷ [])) = said (rows s d ws ks then λ x → number k then λ k → decode r then repeating x k)
  answer _          _                                      = no
  by : List (List Char) → String
  by []       = no
  by (e ∷ ws) = answer e (texts ws)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
