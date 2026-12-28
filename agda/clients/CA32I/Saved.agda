{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32I, the part that runs: a small language of plans that are data, one fixed meaning for it, and
-- CA31I's slip with the plan it belongs to, as text. CA31I couldn't compare plans, since a block
-- holds a function. Here a block lists the bits of its answer instead, so a plan can be stored and compared.
module CA32I.Saved where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Decisions)
open import CA14C.Program using (Keys ; Guards ; Bits ; Term ; value ; map)
open import CA19B.Plan using (Plan ; block ; split ; Route)
open import CA22B.Text using (Symbol ; write ; read ; same)
open import CA30I.Reader using (At)
open import CA30J.Tied using () renaming (same-code to same-list)
open import CA31I.Place using (Place ; place ; Slip ; slip ; written-out ; admit ; back ; save)
open import CA32I.Codec

------------------------------------------------------------------------
-- 1. Plans as data, and their meaning

data Code : Set where
  block : (n : Nat) → Keys n → Guards n → List (Term n) → Code      -- the answer: the values of these terms
  split : ID → Code → Code → Code                                   -- `false` first

meaning : Code → Plan (List Bool)
meaning (block n ks gs ts) = block n ks gs λ ρ → map (value n ρ) ts
meaning (split i c d)      = split i (meaning c) (meaning d)

-- Splits and blocks. It is written in front, and then it bounds the reading.
size : Code → Nat
size (block _ _ _ _) = 1
size (split _ c d)   = suc (size c + size d)

Block : Set
Block = Σ Nat λ n → Keys n × (Guards n × List (Term n))

blocks : Codec Block
blocks = number and-then λ n → times n name and (listed (atom n) and listed (term n))

private
  as-block : Block × List Nat → Maybe (Code × List Nat)
  as-block ((n , (ks , (gs , ts))) , ns) = just (block n ks gs ts , ns)

put-code : Code → List Nat → List Nat
put-code (block n ks gs ts) ns = 0 ∷ put blocks (n , (ks , (gs , ts))) ns
put-code (split i c d)      ns = 1 ∷ put name i (put-code c (put-code d ns))

get-code : Nat → List Nat → Maybe (Code × List Nat)
get-code zero    _        = nothing
get-code (suc k) (0 ∷ ns) = get blocks ns then as-block
get-code (suc k) (1 ∷ ns) = get name ns then λ (i , ns) → get-code k ns then λ (c , ns) → get-code k ns then λ (d , ns) → just (split i c d , ns)
get-code (suc k) _        = nothing

private
  sum : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  sum zero    b c = refl
  sum (suc a) b c = cong suc (sum a b c)
  onto-zero : (a : Nat) → a + 0 ≡ a
  onto-zero zero    = refl
  onto-zero (suc a) = cong suc (onto-zero a)
  past : (a b : Nat) → a + suc b ≡ suc (a + b)
  past zero    b = refl
  past (suc a) b = cong suc (past a b)
  other-way : (a b : Nat) → a + b ≡ b + a
  other-way zero    b = sym (onto-zero b)
  other-way (suc a) b = trans (cong suc (other-way a b)) (sym (past b a))

  -- With as much as its size, or more, a code is read back.
  code-right : (c : Code) (k : Nat) (ns : List Nat) → get-code (size c + k) (put-code c ns) ≡ just (c , ns)
  code-right (block n ks gs ts) k ns = cong (_then as-block) (right blocks (n , (ks , (gs , ts))) ns)
  code-right (split i c d)      k ns =
    trans (cong (_then λ (i , ns) → get-code m ns then λ (c , ns) → get-code m ns then λ (d , ns) → just (split i c d , ns)) (right name i (put-code c (put-code d ns))))
      (trans (cong (_then λ (c , ns) → get-code m ns then λ (d , ns) → just (split i c d , ns)) left)
        (cong (_then λ (d , ns) → just (split i c d , ns)) other))
    where
    m = (size c + size d) + k
    left : get-code m (put-code c (put-code d ns)) ≡ just (c , put-code d ns)
    left = trans (cong (λ m → get-code m (put-code c (put-code d ns))) (sum (size c) (size d) k)) (code-right c (size d + k) (put-code d ns))
    other : get-code m (put-code d ns) ≡ just (d , ns)
    other = trans (cong (λ m → get-code m (put-code d ns)) (trans (cong (_+ k) (other-way (size c) (size d))) (sum (size d) (size c) k))) (code-right d (size c + k) ns)

  code-front : (c : Code) (ns : List Nat) → put-code c ns ≡ put-code c [] ++ ns
  code-front (block n ks gs ts) ns = cong (0 ∷_) (front blocks (n , (ks , (gs , ts))) ns)
  code-front (split i c d)      ns = cong (1 ∷_) (trans (front name i (put-code c (put-code d ns))) (trans (cong (put name i [] ++_) sides)
      (trans (sym (assoc (put name i []) (put-code c (put-code d [])) ns)) (cong (_++ ns) (sym (front name i (put-code c (put-code d []))))))))
    where
    sides : put-code c (put-code d ns) ≡ put-code c (put-code d []) ++ ns
    sides = trans (code-front c (put-code d ns)) (trans (cong (put-code c [] ++_) (code-front d ns))
      (trans (sym (assoc (put-code c []) (put-code d []) ns)) (cong (_++ ns) (sym (code-front c (put-code d []))))))

code : Codec Code
code = codec (λ c ns → size c ∷ put-code c ns) bounded (λ c ns → trans (cong (λ m → get-code m (put-code c ns)) (sym (onto-zero (size c)))) (code-right c 0 ns))
  λ c ns → cong (size c ∷_) (code-front c ns)
  where
  bounded : List Nat → Maybe (Code × List Nat)
  bounded []       = nothing
  bounded (m ∷ ns) = get-code m ns

------------------------------------------------------------------------
-- 2. What is stored, and its text

record Saved : Set where
  constructor saved
  field
    version : Nat                    -- of the format, of `meaning`, and of the order in which the reader goes
    plan    : Code
    at      : Slip                   -- the fuel, the first decisions, the choices and the row
open Saved public

this-version : Nat
this-version = 1

slips : Codec Slip
slips = through (λ (slip f δ π bs) → f , (δ , (π , bs))) (λ (f , (δ , (π , bs))) → just (slip f δ π bs)) (λ _ → refl)
  (number and (decisions and (decisions and listed one-bit)))

format : Codec Saved
format = through (λ (saved v c z) → v , (c , z)) (λ (v , (c , z)) → just (saved v c z)) (λ _ → refl) (number and (code and slips))

encode : Saved → List Symbol
encode s = write (put format s [])

-- Only the text that `encode` gives, as CA22B: the reading is lenient, and then it is written again.
if-written : Saved → Bool → Maybe Saved
if-written s true  = just s
if-written s false = nothing

alone : List Symbol → Saved × List Nat → Maybe Saved
alone text (s , [])    = if-written s (same (encode s) text)
alone text (_ , _ ∷ _) = nothing

decode : List Symbol → Maybe Saved
decode text = get format (read text) then alone text

------------------------------------------------------------------------
-- 3. Going on in another process. The caller says what the request is; the text has to be of that request.

data Refusal : Set where
  malformed other-version other-plan other-run no-such-place : Refusal

-- Two plans are the same if they have the same numbers.
same-plan : Code → Code → Bool
same-plan c d = same-list (put code c []) (put code d [])

module _ (c : Code) (f : Nat) (δ : Decisions) where

  Here : Set
  Here = At {List Bool} f

  store : Here → List Symbol
  store s = encode (saved this-version c (written-out f δ (save f δ (meaning c) s)))

  standing : Maybe Here → Refusal ⊎ Here
  standing nothing  = inl no-such-place
  standing (just s) = inr s

  arrived : Maybe (Place f δ (meaning c)) → Refusal ⊎ Here
  arrived nothing  = inl other-run
  arrived (just x) = standing (back f δ (meaning c) x)

  compared : Bool → Bool → Slip → Refusal ⊎ Here
  compared false _     z = inl other-version
  compared true  false z = inl other-plan
  compared true  true  z = arrived (admit f δ (meaning c) z)

  known : Maybe Saved → Refusal ⊎ Here
  known nothing              = inl malformed
  known (just (saved v d z)) = compared (v == this-version) (same-plan c d) z

  restore : List Symbol → Refusal ⊎ Here
  restore text = known (decode text)
