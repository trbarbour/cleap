{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17F, EXECUTABLE SUPPORT: the measured program, as a function from a request to
-- what is printed. A request is `<form><way><part><member> <p> <h> <n> <k> <q>`:
--
--   form    p `plain`   f `fixed`   d `boxed`   s `sealed`   h `handed`   t `twice`
--           q k requests of q transitions each, for all answers
--   way     m match   n named   l local   i inner   a apart
--           and for q: w names in a `where`   n passed on
--   part    g what was got   r the rest   b both   n nothing
--   member  h `hidden p h`: one cheap answer beside p failing trees of height h
--           t the generated triangle of p (h is ignored)   f `flood p`: 2^p answers of price p
--   n       the first limit        k, q   answers wanted, transitions allowed
--
-- With the capital letter H, T or F, `bell` is put around every node of that tree. The
-- driver's one counts how many are forced.
-- No proof is imported.
module CA17F.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number; last; _&_)
import CA10F.Workload as W
open import CA14G.Machine using (module Keep)
open import CA14G.Workloads using (hidden; flood)
open import CA17F.Requests using (begin)
open import CA17F.Clients
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

record Client : Set₁ where
  constructor client
  field
    serve : {A : Set} → (k q : Nat) → Keep.Search A → List Nat
open Client

chosen : Char → Char → Char → Maybe Client
chosen 'p' 'm' 'g' = just (client Plain.match-got)
chosen 'p' 'm' 'r' = just (client Plain.match-rest)
chosen 'p' 'm' 'b' = just (client Plain.match-both)
chosen 'p' 'm' 'n' = just (client Plain.match-none)
chosen 'p' 'n' 'g' = just (client Plain.named-got)
chosen 'p' 'n' 'r' = just (client Plain.named-rest)
chosen 'p' 'n' 'b' = just (client Plain.named-both)
chosen 'p' 'n' 'n' = just (client Plain.named-none)
chosen 'p' 'l' 'g' = just (client Plain.local-got)
chosen 'p' 'l' 'r' = just (client Plain.local-rest)
chosen 'p' 'l' 'b' = just (client Plain.local-both)
chosen 'p' 'l' 'n' = just (client Plain.local-none)
chosen 'p' 'i' 'g' = just (client Plain.inner-got)
chosen 'p' 'i' 'r' = just (client Plain.inner-rest)
chosen 'p' 'i' 'b' = just (client Plain.inner-both)
chosen 'p' 'i' 'n' = just (client Plain.inner-none)
chosen 'f' 'm' 'g' = just (client Fixed.match-got)
chosen 'f' 'm' 'r' = just (client Fixed.match-rest)
chosen 'f' 'm' 'b' = just (client Fixed.match-both)
chosen 'f' 'm' 'n' = just (client Fixed.match-none)
chosen 'f' 'n' 'g' = just (client Fixed.named-got)
chosen 'f' 'n' 'r' = just (client Fixed.named-rest)
chosen 'f' 'n' 'b' = just (client Fixed.named-both)
chosen 'f' 'n' 'n' = just (client Fixed.named-none)
chosen 'f' 'l' 'g' = just (client Fixed.local-got)
chosen 'f' 'l' 'r' = just (client Fixed.local-rest)
chosen 'f' 'l' 'b' = just (client Fixed.local-both)
chosen 'f' 'l' 'n' = just (client Fixed.local-none)
chosen 'f' 'i' 'g' = just (client Fixed.inner-got)
chosen 'f' 'i' 'r' = just (client Fixed.inner-rest)
chosen 'f' 'i' 'b' = just (client Fixed.inner-both)
chosen 'f' 'i' 'n' = just (client Fixed.inner-none)
chosen 's' 'm' 'g' = just (client Sealed.match-got)
chosen 's' 'm' 'r' = just (client Sealed.match-rest)
chosen 's' 'm' 'b' = just (client Sealed.match-both)
chosen 's' 'm' 'n' = just (client Sealed.match-none)
chosen 's' 'n' 'g' = just (client Sealed.named-got)
chosen 's' 'n' 'r' = just (client Sealed.named-rest)
chosen 's' 'n' 'b' = just (client Sealed.named-both)
chosen 's' 'n' 'n' = just (client Sealed.named-none)
chosen 's' 'l' 'g' = just (client Sealed.local-got)
chosen 's' 'l' 'r' = just (client Sealed.local-rest)
chosen 's' 'l' 'b' = just (client Sealed.local-both)
chosen 's' 'l' 'n' = just (client Sealed.local-none)
chosen 's' 'i' 'g' = just (client Sealed.inner-got)
chosen 's' 'i' 'r' = just (client Sealed.inner-rest)
chosen 's' 'i' 'b' = just (client Sealed.inner-both)
chosen 's' 'i' 'n' = just (client Sealed.inner-none)
chosen 'p' 'a' 'b' = just (client Plain.apart-both)
chosen 'f' 'a' 'b' = just (client Fixed.apart-both)
chosen 's' 'a' 'b' = just (client Sealed.apart-both)
chosen 'h' 'a' 'b' = just (client Handed.apart-both)
chosen 'd' 'm' 'g' = just (client Boxed.match-got)
chosen 'd' 'm' 'r' = just (client Boxed.match-rest)
chosen 'd' 'm' 'b' = just (client Boxed.match-both)
chosen 'd' 'm' 'n' = just (client Boxed.match-none)
chosen 'd' 'a' 'b' = just (client Boxed.apart-both)
chosen 'h' 'm' 'g' = just (client Handed.match-got)
chosen 'h' 'm' 'r' = just (client Handed.match-rest)
chosen 'h' 'm' 'b' = just (client Handed.match-both)
chosen 'h' 'm' 'n' = just (client Handed.match-none)
chosen 'h' 'l' 'b' = just (client Handed.local-both)
chosen 't' 'n' 'g' = just (client Twice.named-got)
chosen 't' 'n' 'r' = just (client Twice.named-rest)
chosen 't' 'n' 'b' = just (client Twice.named-both)
chosen 't' 'n' 'n' = just (client Twice.named-none)
chosen 'q' 'w' 'b' = just (client Session.listed-both)
chosen 'q' 'n' 'b' = just (client Session.passed-both)
chosen _ _ _ = nothing

print : List Nat → String
print []       = "\n"
print (n ∷ ns) = primShowNat n & " " & print ns

numbers : Nat → List Char → Maybe (List Nat)
numbers zero    cs with last cs
... | just n  = just (n ∷ [])
... | nothing = nothing
numbers (suc m) cs with number cs
... | just (n , ' ' ∷ ds) = more (numbers m ds)
  where
  more : Maybe (List Nat) → Maybe (List Nat)
  more (just ns) = just (n ∷ ns)
  more nothing   = nothing
... | _ = nothing

module _ (bell : {T : Set} → T → T) where

  hung : {A : Set} → Tree A → Tree A
  hung (ret v)        = bell (ret v)
  hung (choice i l r) = bell (choice i (hung l) (hung r))
  hung fail           = bell fail

  answered : Maybe Client → Char → (p h n k q : Nat) → String
  answered (just c) 'h' p h n k q = print (serve c k q (begin n (hidden p h [])))
  answered (just c) 'H' p h n k q = print (serve c k q (begin n (hung (hidden p h []))))
  answered (just c) 't' p h n k q = print (serve c k q (begin n (W.tree W.full p)))
  answered (just c) 'T' p h n k q = print (serve c k q (begin n (hung (W.tree W.full p))))
  answered (just c) 'f' p h n k q = print (serve c k q (begin n (flood p [])))
  answered (just c) 'F' p h n k q = print (serve c k q (begin n (hung (flood p []))))
  answered _        _   p h n k q = "not a request\n"

  program : String → String
  program input = read (primStringToList input)
    where
    go : Maybe Client → Char → Maybe (List Nat) → String
    go c w (just (p ∷ h ∷ n ∷ k ∷ q ∷ [])) = answered c w p h n k q
    go _ _ _                               = "not a request\n"

    read : List Char → String
    read (f ∷ y ∷ d ∷ w ∷ ' ' ∷ cs) = go (chosen f y d) w (numbers 4 cs)
    read _                          = "not a request\n"
