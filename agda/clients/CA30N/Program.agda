{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N, EXECUTABLE SUPPORT: CA29M's measured program with four engines more. The requests,
-- the trees and all other engines are the same: `<engine><query><before><demand> <p> <n> <l> <w> <times>`.
--
--   n  this step's client, with l places and work for w visits
--   c  CA29N's client, with work for w visits and any number of entries
--   r  this step's, with keys that were found before, for the same second tree
--   x  this step's, offered the keys of another tree under another name: they aren't used, and it is as `n`
--
-- Demands are CA29M's. `t`, `h` and `o` are for `n`, `r` and `x` too, and `t` shows all decisions,
-- the caller's last. It imports Agda.Builtin.Strict through CA29M's program, so no module of the
-- verified core may import it.
module CA30N.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Replay using (Trace)
open import CA23R.Routes using (tracing)
open import CA28M.Client using (results)
open import CA28M.Work using (Paid)
open import CA29M.Program using (Pairs-found ; trees ; pairs-only ; values ; first-one ; sums ; shown ; listed ; summary ; noted ; with-traces ; times ; lists ; before ; refusal)
import CA29M.Program as Before
open import CA29M.Scoped using (Event ; only)
open import CA29N.Kept using (module Keeping)
open import CA30N.Both using (module Limited)
open import CA30N.Session
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

Told : Set
Told = Stream (Event (Trace (Nat × Nat)))

-- The tree that is asked for has the name `true`, and the other one `false`.
module _ (t u : Tree Nat) (n l w : Nat) where

  private
    named : Bool → Tree Nat
    named true  = u
    named false = t

    same-name : (a b : Bool) → Decided (a ≡ b)
    same-name true  true  = inl refl
    same-name false false = inl refl
    same-name true  false = inr λ ()
    same-name false true  = inr λ ()

    -- It was found with work for so many visits, in another call.
    plenty : Nat
    plenty = 1000000000

  -- Keys found for the tree of the first name, and offered for that of `u`
  offered : Bool → Decisions → Told
  offered b δ = by (find-keys plenty n δ (named b))
    where
    open Named same-name named n δ
    by : Paid (Known-keys n δ (named b)) → Told
    by (just (k , _)) = carried-on l w n δ u tracing (for-name true (remembered b k)) t
    by nothing        = carried-on l w n δ u tracing nothing t

  told-by : Char → Maybe (Decisions → Told)
  told-by 'n' = just λ δ → Limited.limited tracing l w n δ t u
  told-by 'r' = just (offered true)
  told-by 'x' = just (offered false)
  told-by _   = nothing

  pairs-by : Char → Maybe (Decisions → Pairs-found)
  pairs-by 'c' = just λ δ → values (results (Keeping.asked-once tracing w n δ t u))
  pairs-by e   = only-pairs (told-by e)
    where
    only-pairs : Maybe (Decisions → Told) → Maybe (Decisions → Pairs-found)
    only-pairs (just f) = just λ δ → pairs-only (f δ)
    only-pairs nothing  = nothing

mine : Char → Bool
mine 'n' = true
mine 'c' = true
mine 'r' = true
mine 'x' = true
mine _   = false

answer-mine : Char → Char → Char → Char → (p n l w j : Nat) → String
answer-mine e q b d p n l w j = start-with (trees q p)
  where
  sums-with : (Pairs-found → Pairs-found) → Maybe (Decisions → Pairs-found) → Decisions → String
  sums-with g (just f) δ = shown (times j (λ ε → g (f ε)) δ (sums exhausted 0 0 0))
  sums-with g nothing  δ = refusal
  text-with : {S : Set} → (S → String) → Maybe (Decisions → S) → Decisions → String
  text-with g (just f) δ = lists j (λ ε → g (f ε)) δ
  text-with g nothing  δ = refusal
  start-with : Maybe (Tree Nat × Tree Nat) → String
  start-with nothing        = refusal
  start-with (just (t , u)) = by d (before b t)
    where
    by : Char → Maybe Decisions → String
    by _   nothing  = refusal
    by 's' (just δ) = sums-with (λ s → s) (pairs-by t u n l w e) δ
    by '1' (just δ) = sums-with first-one (pairs-by t u n l w e) δ
    by 'l' (just δ) = text-with listed (pairs-by t u n l w e) δ
    by 't' (just δ) = text-with (λ s → with-traces (decode (only s))) (told-by t u n l w e) δ
    by 'h' (just δ) = text-with summary (told-by t u n l w e) δ
    by 'o' (just δ) = text-with noted (told-by t u n l w e) δ
    by _   (just δ) = refusal

answer : Bool → Char → Char → Char → Char → (p n l w j : Nat) → String
answer true  = answer-mine
answer false = Before.answer

program : String → String
program input = read (primStringToList input)
  where
  numbers : Nat → List Char → Maybe (List Nat)
  numbers zero    cs = one-more (last cs)
    where
    one-more : Maybe Nat → Maybe (List Nat)
    one-more (just n) = just (n ∷ [])
    one-more nothing  = nothing
  numbers (suc k) cs = one-of (number cs)
    where
    put : Nat → Maybe (List Nat) → Maybe (List Nat)
    put n (just ns) = just (n ∷ ns)
    put n nothing   = nothing
    one-of : Maybe (Nat × List Char) → Maybe (List Nat)
    one-of (just (n , ' ' ∷ ds)) = put n (numbers k ds)
    one-of _                     = nothing
  serve : (e q b d : Char) → Maybe (List Nat) → String
  serve e q b d (just (p ∷ n ∷ l ∷ w ∷ j ∷ [])) = answer (mine e) e q b d p n l w j
  serve e q b d _                               = refusal
  read : List Char → String
  read (e ∷ q ∷ b ∷ d ∷ ' ' ∷ cs) = serve e q b d (numbers 4 cs)
  read _                          = refusal
