{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32T, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A line is a letter and then texts, each behind a space, as in CA32I: digits, and a point behind each number. A REQUEST R is a
-- saved text whose place is empty. KS are keys, how many and then each one, NS are row numbers, how many and then each one, `s`
-- is the size of a chunk less one, and `d` is how many levels may be kept:
--   t s d KS NS R          the replies to the numbers, each with its text
--   n s d KS NS R          the same without the texts
--   r s d KS NS k R T      another process: what is behind the block of T, k answers from there, and then as `t`; or the refusal
--   p s d KS NS k q KS′ R  the same from row q of the request with the keys KS′, without a text: the place is made there and read at once
--   z q k R                k answers after q others, from the start, or "done"
--   o q R                  the text after q others. Taken for the text of row q it is WRONG ON PURPOSE.
-- A reply is its result, and behind it its text. A number without a row gives a dash. A semicolon follows each.
module CA32T.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys)
open import CA22B.Program using (letters)
open import CA22B.Text using (Symbol ; read)
open import CA30I.Reader using (shown ; after)
open import CA31I.Exact using (state-at)
open import CA31I.Place using (slip ; still)
open import CA31T.Index using (made)
open import CA31T.Readers using (back-with ; place-at)
open import CA32H.Pages using (with-following-levels)
open import CA32I.Codec using (Codec ; _then_ ; listed ; name) renaming (number to a-number)
open import CA32I.Program using (parts ; texts ; number ; bits ; letter ; refusal)
open import CA32I.Saved
open import CA32T.Reader
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primStringFromList)

-- The whole text has to be read.
all-in : {A : Set} → Codec A → List Symbol → Maybe A
all-in c t = Codec.get c (read t) then λ { (x , []) → just x ; (_ , _ ∷ _) → nothing }

Request : Set
Request = Σ Nat Keys

requested : List ID → Request
requested []       = zero , tt
requested (i ∷ is) = with-one (requested is)
  where
  with-one : Request → Request
  with-one (m , ws) = suc m , (i , ws)

written : List Symbol → String
written t = primStringFromList (letters t)

module _ (c : Code) (f : Nat) (δ : Decisions) where

  module _ (m : Nat) (ws : Keys m) where

    replies : List (Maybe (Told c f δ m ws)) → String
    replies []                             = "\n"
    replies (nothing ∷ rs)                 = "-;" & replies rs
    replies (just ((_ , _ , v) , t) ∷ rs) = bits v & written t & ";" & replies rs

    results : List (Maybe (Reply c f δ m ws)) → String
    results []                       = "\n"
    results (nothing ∷ rs)           = "-;" & results rs
    results (just (_ , _ , v) ∷ rs) = bits v & ";" & results rs

  -- The status and `k` answers, and then what is given
  answers : Nat → Here c f δ → String → String
  answers k s last = letter (still f s) & go k (just s)
    where
    go : Nat → Maybe (Here c f δ) → String
    go zero    _        = last
    go (suc k) nothing  = last
    go (suc k) (just s) = bits (shown f s) & go k (after f s)

  module _ (m : Nat) (ws : Keys m) (d s : Nat) (ks : List Nat) (k : Nat) where

    resumed : Refusal ⊎ Reader c f δ m ws d → String
    resumed (inl r)            = refusal r
    resumed (inr (reader h C)) = answers k h (" " & replies m ws (numbered c f δ m ws C s ks))

    -- No text: the row is asked for again by its number, and its place is used at once.
    from-row : (m′ : Nat) (ws′ : Keys m′) → Nat → String
    from-row m′ ws′ q = first (with-following-levels m′ ws′ δ f (meaning c) 0 0 (q ∷ []))
      where
      I = made m′ ws′ δ (meaning c)
      stood : Maybe (Here c f δ) → String
      stood nothing  = refusal no-such-place
      stood (just h) = resumed (inr (reader h (fresh c f δ m ws d)))
      first : List (Maybe (Reply c f δ m′ ws′)) → String
      first (just (ρ , _) ∷ _) = stood (back-with m′ ws′ δ f (meaning c) I (place-at m′ ws′ δ f (meaning c) I ρ))
      first _                  = refusal no-such-place

line : List Char → String
line [] = ""
line cs = by (parts cs)
  where
  no : String
  no = "not a request\n"
  said : Maybe String → String
  said nothing  = no
  said (just s) = s
  passing : Nat → Nat → Saved → Maybe String
  passing q k (saved _ c (slip f δ _ _)) = just (by (state-at f δ (meaning c) q))
    where
    by : Maybe (Here c f δ) → String
    by nothing  = "done\n"
    by (just s) = answers c f δ k s "\n"
  storing : Nat → Saved → Maybe String
  storing q (saved _ c (slip f δ _ _)) = just (by (state-at f δ (meaning c) q))
    where
    by : Maybe (Here c f δ) → String
    by nothing  = "done\n"
    by (just s) = written (store c f δ s) & "\n"
  -- What `t`, `n`, `r` and `p` begin with
  Rows : Set
  Rows = Nat × Nat × Request × List Nat
  rows : List Symbol → List Symbol → List Symbol → List Symbol → Maybe Rows
  rows s d ws ks = number s then λ s → number d then λ d → all-in (listed name) ws then λ ws → all-in (listed a-number) ks then λ ks → just (s , d , requested ws , ks)
  telling listing : Rows → Saved → Maybe String
  telling (s , d , (m , ws) , ks) (saved _ c (slip f δ _ _)) = just (replies c f δ m ws (numbered c f δ m ws (fresh c f δ m ws d) s ks))
  listing (s , d , (m , ws) , ks) (saved _ c (slip f δ _ _)) = just (results c f δ m ws (with-following-levels m ws δ f (meaning c) d s ks))
  restoring : Rows → Nat → List Symbol → Saved → Maybe String
  restoring (s , d , (m , ws) , ks) k t (saved _ c (slip f δ _ _)) = just (resumed c f δ m ws d s ks k (restored c f δ m ws d t))
  repeating : Rows → Nat → Nat → List ID → Saved → Maybe String
  repeating (s , d , (m , ws) , ks) k q is (saved _ c (slip f δ _ _)) = just (with-keys (requested is))
    where
    with-keys : Request → String
    with-keys (m′ , ws′) = from-row c f δ m ws d s ks k m′ ws′ q
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('t' ∷ []) (just (s ∷ d ∷ ws ∷ ks ∷ r ∷ []))               = said (rows s d ws ks then λ x → decode r then telling x)
  answer ('n' ∷ []) (just (s ∷ d ∷ ws ∷ ks ∷ r ∷ []))               = said (rows s d ws ks then λ x → decode r then listing x)
  answer ('r' ∷ []) (just (s ∷ d ∷ ws ∷ ks ∷ k ∷ r ∷ t ∷ []))      = said (rows s d ws ks then λ x → number k then λ k → decode r then restoring x k t)
  answer ('p' ∷ []) (just (s ∷ d ∷ ws ∷ ks ∷ k ∷ q ∷ is ∷ r ∷ [])) = said (rows s d ws ks then λ x → number k then λ k → number q then λ q → all-in (listed name) is then λ is → decode r then repeating x k q is)
  answer ('z' ∷ []) (just (q ∷ k ∷ r ∷ []))                           = said (number q then λ q → number k then λ k → decode r then passing q k)
  answer ('o' ∷ []) (just (q ∷ r ∷ []))                                = said (number q then λ q → decode r then storing q)
  answer _          _                                                  = no
  by : List (List Char) → String
  by []       = no
  by (e ∷ ws) = answer e (texts ws)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
