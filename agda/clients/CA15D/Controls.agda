{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15D, closed cases with expected results written by hand, and the wrong ways.
module CA15D.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language
open import CA13H.Store using (Form; start)
open import CA15D.Rows
open import CA15D.Answer
open import CA15D.Exact
open import CA15D.Listed

pattern single a = tt , a
pattern pair a b = (tt , a) , b

-- The two visible bits of a pair. Then private unknowns, the newest one first.
first second : Var 2
first  = inr (inl tt)
second = inl tt

new : {n : Nat} → Form (suc n)
new = false , just (inl tt)

old : {n : Nat} → Form (suc (suc n))
old = false , just (inr (inl tt))

bit : {n : Nat} → Bool → Form n
bit b = b , nothing


-- An answer is there, and this is certain.
surely : {k : Nat} → Maybe (Answer k) → Atom k → Bool
surely nothing  c = false
surely (just a) c = sure c a

------------------------------------------------------------------------
-- 1. (u , u) with one open bit. The caller says what the second component is, and knows
-- the first.

twice apart : Program 2
twice = program 1 [] (pair new new)
apart = program 2 [] (pair old new)

second-true : Maybe (Answer 2) → Maybe (Answer 2)
second-true t = t and-then refine (second is true)

recovers : (surely (run twice) (first is true) ≡ false) × (surely (run twice) (first is false) ≡ false)
         × (surely (second-true (run twice)) (first is true) ≡ true) × (readout? (second-true (run twice)) ≡ pair true true ∷ [])
recovers = refl , refl , refl , refl

-- Two private bits. Each component has the same bits as before, and the first stays open.
no-recovery : (surely (second-true (run apart)) (first is true) ≡ false) × (surely (second-true (run apart)) (first is false) ≡ false)
            × (readout? (second-true (run apart)) ≡ pair false true ∷ pair true true ∷ [])
no-recovery = refl , refl , refl

-- Narrowed twice, once by a relation between the components. The third constraint
-- contradicts the first two together, and neither of them alone.
narrowed-twice : (surely (run apart and-then refine (first ≢ second)) (first is false) ≡ false)
               × (surely (second-true (run apart and-then refine (first ≢ second))) (first is false) ≡ true)
               × (second-true (run apart and-then refine (first ≢ second)) and-then refine (first is true) ≡ nothing)
               × (surely (run apart and-then refine (first ≢ second)) (first is true) ≡ false)
               × (surely (second-true (run apart)) (first is false) ≡ false)
narrowed-twice = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. Going on: a bit shared on purpose, a new one, and a new one taken for an old one

one-open : Program 1
one-open = program 1 [] (single new)

shares adds denies : Next 1 2
shares = next 0 [] (pair new new)
adds   = next 1 [] (pair old new)
denies = next 1 (old′ is true ∷ inl tt ≢ old′ ∷ []) (pair old new)
  where
  old′ : Var 2
  old′ = inr (inl tt)

then : {j k : Nat} → Maybe (Answer j) → Next j k → Maybe (Answer k)
then t N = t and-then λ a → prepare N and-then andThen a

shared : (readout? (then (run one-open) shares) ≡ pair false false ∷ pair true true ∷ []) × (rows-then one-open shares ≡ pair false false ∷ pair true true ∷ [])
shared = refl , refl

added : (readout? (then (run one-open) adds) ≡ pair false false ∷ pair false true ∷ pair true false ∷ pair true true ∷ [])
      × (rows-then one-open adds ≡ pair false false ∷ pair false true ∷ pair true false ∷ pair true true ∷ [])
added = refl , refl

-- A continuation that knows something of the bit it is given narrows the old answer. It
-- can also contradict it.
tells-back : (readout? (then (run one-open) denies) ≡ pair true false ∷ []) × (then (run (program 1 [] (single (bit false)))) denies ≡ nothing)
tells-back = refl , refl

-- Wrong: the continuation's private unknown and the newest one of the answer have the
-- same name, and are taken for the same.
by-name : {j k : Nat} → Row (suc j) k → Answer j → Answer k
by-name     s (answer zero σ r)    = answer 1 (start 1) (put-all _ (older-all _ r , new) s)
by-name {k = k} s (answer (suc n) σ r) = answer (suc n) σ (put-all k (r , new) s)

captured : (readout? (run one-open and-then λ a → just (by-name (pair old new) a)) ≡ pair false false ∷ pair true true ∷ [])
         × (surely (run one-open and-then λ a → just (by-name (pair old new) a)) (first ≐ second) ≡ true)
         × (surely (then (run one-open) adds) (first ≐ second) ≡ false)
captured = refl , refl , refl

-- It doesn't show while the answer has no private unknown.
capture-unseen : (readout? (run (program 0 [] (single (bit true))) and-then λ a → just (by-name (pair old new) a)) ≡ pair true false ∷ pair true true ∷ [])
               × (readout? (then (run (program 0 [] (single (bit true)))) adds) ≡ pair true false ∷ pair true true ∷ [])
capture-unseen = refl , refl

-- The whole way, read out once at the end.
all-steps : (readout? (((run one-open and-then refine (inl tt is true)) and-then λ a → prepare adds and-then andThen a) and-then refine (first ≢ second)) ≡ pair true false ∷ [])
          × (only (first ≢ second) (each (only (inl tt is true) (rows one-open)) (rows-given adds)) ≡ pair true false ∷ [])
all-steps = refl , refl

------------------------------------------------------------------------
-- 3. One pair, two completions; and what is forgotten when the unknown goes

unseen : Program 2
unseen = program 1 [] (pair (bit false) (bit true))

two-completions : (readout? (run unseen) ≡ pair false true ∷ pair false true ∷ []) × (rows unseen ≡ pair false true ∷ pair false true ∷ [])
two-completions = refl , refl

-- After dropping it the pair is the same, and the second completion isn't there. The same
-- answer comes from a program without any unknown.
forgotten : (readout? (run unseen and-then λ a → just (drop a)) ≡ pair false true ∷ [])
          × ((run unseen and-then λ a → just (drop a)) ≡ run (program 0 [] (pair (bit false) (bit true))))
          × ((run unseen and-then λ a → just (halves a)) ≡ just true)
forgotten = refl , refl , refl

-- A defined unknown goes without loss. An open one that is still seen stays.
kept : ((run twice and-then λ a → just (drop a)) ≡ run twice)
     × (readout? (second-true (run twice) and-then λ a → just (drop a)) ≡ pair true true ∷ [])
     × ((second-true (run twice) and-then λ a → just (private′ (drop a))) ≡ just 0)
kept = refl , refl , refl

-- The count of completions isn't a count of derivations. The search below ends twice,
-- each time with an answer that has nothing open. Read out, it can't be told from the one
-- answer of `unseen`, which one derivation has made.
derivations : List (Answer 2)
derivations = answer 0 tt (pair (bit false) (bit true)) ∷ answer 0 tt (pair (bit false) (bit true)) ∷ []

listed-all : List (Answer 2) → List (Val 2)
listed-all as = each as readout

not-derivations : (listed-all derivations ≡ pair false true ∷ pair false true ∷ []) × (readout? (run unseen) ≡ listed-all derivations)
not-derivations = refl , refl

------------------------------------------------------------------------
-- 4. Wrong: hiding the unknown of `twice`, which the caller still sees. Each component
-- gets an open bit of its own. Each one alone has the same bits as before.

hidden-early : Answer 2 → Answer 2
hidden-early _ = answer 2 (start 2) (pair old new)

component : Var 2 → Answer 2 → Answer 1
component x = view (single (false , just x))

each-alone : ((run twice and-then λ a → just (readout (component first a))) ≡ just (single false ∷ single true ∷ []))
           × ((run twice and-then λ a → just (readout (drop (component first (hidden-early a))))) ≡ just (single false ∷ single true ∷ []))
each-alone = refl , refl

not-together : (surely (run twice) (first ≐ second) ≡ true) × (surely (run twice and-then λ a → just (hidden-early a)) (first ≐ second) ≡ false)
not-together = refl , refl

------------------------------------------------------------------------
-- 5. One selected witness isn't the answer

witness : {k : Nat} → Answer k → Answer k
witness {k} a = answer 0 tt (bits k (one a))
  where
  bits : (k : Nat) → Val k → Row 0 k
  bits zero    v       = tt
  bits (suc k) (v , b) = bits k v , bit b

-- The witness is a true instance, and it refuses what the answer allows.
selected : ((run twice and-then λ a → just (one a)) ≡ just (pair false false))
         × (second-true (run twice and-then λ a → just (witness a)) ≡ nothing)
         × (readout? (second-true (run twice)) ≡ pair true true ∷ [])
selected = refl , refl , refl

-- And it is certain of what isn't so.
too-certain : (surely (run twice and-then λ a → just (witness a)) (first is false) ≡ true) × (surely (run twice) (first is false) ≡ false)
too-certain = refl , refl

------------------------------------------------------------------------
-- 6. A stopped run keeps what it owes. These two look alike when stopped, but for that.

fine bad : Problem 2
fine = second is true ∷ first is true ∷ []
bad  = second is true ∷ first is false ∷ []

from : Problem 2 → Nat → Maybe (Narrowed 2)
from cs q = run twice and-then λ a → just (narrow q cs a)

owed : {k : Nat} → Narrowed k → Maybe (List (Val k) × Problem k)
owed (done a)       = nothing
owed impossible     = nothing
owed (owing a c cs) = just (readout a , c ∷ cs)

stopped : ((from fine 1 and-then owed) ≡ just (pair true true ∷ [] , first is true ∷ []))
        × ((from bad  1 and-then owed) ≡ just (pair true true ∷ [] , first is false ∷ []))
stopped = refl , refl

verdict : {k : Nat} → Narrowed k → Maybe (List (Val k))
verdict (done a)       = just (readout a)
verdict impossible     = just []
verdict (owing a c cs) = nothing

resumed-both : ((from fine 1 and-then λ s → verdict (resume 1 s)) ≡ just (pair true true ∷ [])) × ((from bad 1 and-then λ s → verdict (resume 1 s)) ≡ just [])
             × ((from fine 1 and-then λ s → verdict (resume 0 s)) ≡ nothing)
resumed-both = refl , refl , refl

------------------------------------------------------------------------
-- 7. Sixty private bits, all returned. The rows would be 2 ^ 60. The caller narrows
-- twice, and nothing is listed.

sixty : Nat
sixty = 60

itself : (n : Nat) → Row n n
itself zero    = tt
itself (suc n) = older-all n (itself n) , new

oldest : (n : Nat) → Var (suc n)
oldest zero    = inl tt
oldest (suc n) = inr (oldest n)

many : Maybe (Answer sixty)
many = run (program sixty [] (itself sixty))

many-narrowed : (surely many (inl tt is true) ≡ false)
              × (surely (many and-then refine (inl tt ≢ oldest 59)) (inl tt is true) ≡ false)
              × (surely ((many and-then refine (inl tt ≢ oldest 59)) and-then refine (oldest 59 is false)) (inl tt is true) ≡ true)
              × (surely ((many and-then refine (inl tt ≢ oldest 59)) and-then refine (oldest 59 is false)) (inr (inl tt) is true) ≡ false)
many-narrowed = refl , refl , refl , refl
