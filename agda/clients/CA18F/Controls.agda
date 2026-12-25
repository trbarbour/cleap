{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18F, closed runs with results written by hand: pauses before, within and just
-- after the transfer, two requests in a row, the two ways to count, and transfers that
-- are each wrong in one respect.
module CA18F.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; put)
open import CA11E.Controls using (a; b; barren)
open import CA11F.Machine using (length; onto)
open import CA12A.Controls using (c)
open import CA14G.Workloads using (flood)
open import CA17A.Sorting using (map)
open import CA17A.Words using (Word; marked; change)
open import CA17B.Controls using (constant; leaves)
import CA17B.Controls as BC
import CA17B.Asked as BA
import CA17D.Machine as C
open import CA18F.Machine
open import CA18F.Replies
open import CA18F.Same
open import CA18F.Atomic
open import CA18F.Labels

------------------------------------------------------------------------
-- Four waiting choices, whose keys begin one another in part. All eight answers are 7, so
-- only the labels tell which is which.

equals : Tree Nat
equals = change (λ _ → 7) leaves

-- The round with limit 2 is over, and four choices wait.
ended : State (Word × Nat)
ended = resume 100 (start 2 leaf (marked equals))

four-wait : (phase ended ≡ over cut) × (length (C.later (closed ended)) ≡ 4)
four-wait = refl , refl

sevens-from : List Word → List (Word × Nat)
sevens-from = map (_, 7)

F T : Bool
F = false
T = true

first-half second-half : List Word
first-half  = (F ∷ F ∷ F ∷ []) ∷ (F ∷ F ∷ T ∷ []) ∷ (F ∷ T ∷ F ∷ []) ∷ (F ∷ T ∷ T ∷ []) ∷ []
second-half = (T ∷ F ∷ F ∷ []) ∷ (T ∷ F ∷ T ∷ []) ∷ (T ∷ T ∷ F ∷ []) ∷ (T ∷ T ∷ T ∷ []) ∷ []

-- Two requests in a row, for more than there is, with p microsteps in the first.
two : {A : Set} → Nat → State A → List (Reply A)
two p σ = fst (replies constant ((9 , p) ∷ (9 , 100) ∷ []) (search′ 0 σ))

all-eight : List (Word × Nat)
all-eight = sevens-from (first-half ++ second-half)

-- Before the transfer: a quota of zero shows the end of the round.
before : two 0 ended ≡ reply [] (over cut) ∷ reply all-eight (over exhausted) ∷ []
before = refl

-- Within it: 1, 2, 3 or all 4 choices are transferred. No answer comes before all are.
within : (two 1 ended ≡ reply [] preparing ∷ reply all-eight (over exhausted) ∷ []) × ((two 2 ended ≡ reply [] preparing ∷ reply all-eight (over exhausted) ∷ [])
       × ((two 3 ended ≡ reply [] preparing ∷ reply all-eight (over exhausted) ∷ []) × (two 4 ended ≡ reply [] preparing ∷ reply all-eight (over exhausted) ∷ [])))
within = refl , refl , refl , refl

-- Just after it, and in the round.
after : (two 5 ended ≡ reply [] running ∷ reply all-eight (over exhausted) ∷ [])
      × (two 9 ended ≡ reply (sevens-from first-half) running ∷ reply (sevens-from second-half) (over exhausted) ∷ [])
after = refl , refl

-- The untouched choices and the ready items at each of these pauses.
sizes : {A : Set} → State A → Nat × Nat
sizes (searching _ k _)    = 0 , length k
sizes (opening _ _ ws _ k) = length ws , suc (length k)
transferred : map (λ p → sizes (resume p (raise 0 ended))) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ (3 , 2) ∷ (2 , 4) ∷ (1 , 6) ∷ (0 , 8) ∷ (0 , 8) ∷ []
transferred = refl

-- With lists of decisions the replies are the same (also `same-labelled`).
as-with-lists : Nat → List (Reply (Word × Nat)) × List (Reply (Word × Nat))
as-with-lists p = labelled constant 2 0 equals qs , labelledᴸ constant 2 0 equals qs
  where qs = (9 , p) ∷ (9 , 100) ∷ []
both-kinds : (as-with-lists 9 ≡ (reply [] preparing ∷ reply all-eight (over exhausted) ∷ [] , reply [] preparing ∷ reply all-eight (over exhausted) ∷ []))
both-kinds = refl

-- Two requests that both end in the same transfer.
twice-within : fst (replies constant ((1 , 2) ∷ (1 , 1) ∷ (1 , 100) ∷ []) (search′ 0 ended)) ≡ reply [] preparing ∷ reply [] preparing ∷ reply ((F ∷ F ∷ F ∷ [] , 7) ∷ []) running ∷ []
twice-within = refl

------------------------------------------------------------------------
-- None, and many

-- Nothing waits, so there is no transfer and the search stays exhausted.
none : two 0 (resume 100 (start 3 leaf leaves)) ≡ reply (1 ∷ 2 ∷ 1 ∷ 3 ∷ 1 ∷ 4 ∷ 5 ∷ 1 ∷ []) (over exhausted) ∷ reply [] (over exhausted) ∷ []
none = refl
none-raised : raise 0 (resume 100 (start 3 leaf leaves)) ≡ resume 100 (start 3 leaf leaves)
none-raised = refl

-- Sixteen wait. The transfer ends with microstep 17, and the first answer needs one more.
sixteen : State Nat
sixteen = resume 100 (start 4 leaf (flood 5 []))
many : (map (λ p → map stage (fst (replies constant ((1 , p) ∷ []) (search′ 0 sixteen)))) (0 ∷ 1 ∷ 16 ∷ 17 ∷ []) ≡ (over cut ∷ []) ∷ (preparing ∷ []) ∷ (preparing ∷ []) ∷ (running ∷ []) ∷ [])
     × (fst (replies constant ((1 , 18) ∷ []) (search′ 0 sixteen)) ≡ reply (1 ∷ []) running ∷ [])
many = refl , refl

-- All that wait fail. `exhausted` comes only after they were searched.
only-failures : map (λ p → phase (now′ (ask constant 1 p (opening-search {Nat} 0 0 barren)))) (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ≡ over cut ∷ preparing ∷ running ∷ running ∷ over exhausted ∷ []
only-failures = refl

------------------------------------------------------------------------
-- The same number buys less here. From the root of `leaves` the older search finds its
-- first answer with 11 transitions, and this one with 18 microsteps.

old new : Nat → List Nat
old q = C.latest (C.now′ (C.ask constant 1 q (C.opening 0 0 leaves)))
new q = latest (now′ (ask constant 1 q (opening-search 0 0 leaves)))

same-number : (old 11 ≡ 1 ∷ []) × (new 11 ≡ [])
same-number = refl , refl
-- The smallest case: one choice, and a quota of 3.
smallest : (C.latest (C.now′ (C.ask constant 1 3 (C.opening 0 0 (choice a (ret 1) (ret 2))))) ≡ 1 ∷ [])
         × ((latest (now′ (ask constant 1 3 (opening-search 0 0 (choice a (ret 1) (ret 2))))) ≡ []) × (latest (now′ (ask constant 1 4 (opening-search 0 0 (choice a (ret 1) (ret 2))))) ≡ 1 ∷ []))
smallest = refl , refl , refl
translated : (stretched constant 11 (C.opening 0 0 leaves) ≡ 18) × ((new 17 ≡ []) × (new 18 ≡ 1 ∷ []))
translated = refl , refl , refl
translated-back : converted constant 18 (opening-search 0 0 leaves) ≡ 11
translated-back = refl

-- The choices that wait at the beginning count too: one transition of the older search,
-- with four waiting, is five microsteps. That is more than twice one.
four-waiting : C.Search (Word × Nat)
four-waiting = C.search′ 0 (closed ended)
first-raise : (stretched constant 1 four-waiting ≡ 5) × ((1 + 1) + length (C.later (C.now′ four-waiting)) ≡ 6)
first-raise = refl , refl

-- A request that ends within a transfer, and its translation.
two-requests : List (Nat × Nat)
two-requests = (1 , 14) ∷ (2 , 100) ∷ []
translated-requests : (fst (replies constant two-requests (opening-search 0 0 leaves)) ≡ reply [] preparing ∷ reply (1 ∷ 2 ∷ []) running ∷ [])
                    × (converted constant 14 (opening-search 0 0 leaves) ≡ 10)
translated-requests = refl , refl

------------------------------------------------------------------------
-- Wrong transfers

-- What a round finds that begins with these items.
found : {A : Set} → List (Item A) → List A
found k = fst (collect (resume 100 (searching [] k [])))

-- Oldest first. Each choice still goes before those that are ready, so the round is
-- searched from right to left. The answers are the same bag, and with equal values also
-- the same list. The labels show it.
reversed : {A : Set} → List (Waiting A) → List (Waiting A)
reversed ws = onto ws []

plain : State Nat
plain = resume 100 (start 2 leaf equals)

reversed-unseen : found (C.opened 0 (reversed (C.later (closed plain))) []) ≡ found (C.opened 0 (C.later (closed plain)) [])
reversed-unseen = refl
reversed-seen : (map fst (found (C.opened 0 (C.later (closed ended)) [])) ≡ first-half ++ second-half)
              × (map fst (found (C.opened 0 (reversed (C.later (closed ended))) []))
                 ≡ (T ∷ T ∷ F ∷ []) ∷ (T ∷ T ∷ T ∷ []) ∷ (T ∷ F ∷ F ∷ []) ∷ (T ∷ F ∷ T ∷ []) ∷ (F ∷ T ∷ F ∷ []) ∷ (F ∷ T ∷ T ∷ []) ∷ (F ∷ F ∷ F ∷ []) ∷ (F ∷ F ∷ T ∷ []) ∷ [])
reversed-seen = refl , refl

-- Oldest first is right if each choice goes behind those that are ready.
behind : {A : Set} → List (Waiting A) → List (Item A) → List (Item A)
behind []                   k = k
behind (waits t i l r ∷ ws) k = behind ws (k ++ (item 0 (put i false t) l ∷ item 0 (put i true t) r ∷ []))
behind-is-right : behind (reversed (C.later (closed ended))) [] ≡ C.opened 0 (C.later (closed ended)) []
behind-is-right = refl

-- The store of the parent, without the new decision. The same key is then open again
-- below, and answers appear that the tree doesn't have.
stale : {A : Set} → List (Waiting A) → List (Item A) → List (Item A)
stale []                   k = k
stale (waits t i l r ∷ ws) k = stale ws (item 2 t l ∷ item 2 t r ∷ k)

asks-again : Tree Nat
asks-again = choice a (choice a (ret 0) (ret 1)) (choice b (choice a (ret 2) (ret 3)) (choice b (ret 4) (ret 5)))

one-waits : List (Waiting Nat)
one-waits = C.later (closed (resume 100 (start 0 leaf asks-again)))
stale-invents : (found (C.opened 2 one-waits []) ≡ 0 ∷ 3 ∷ 5 ∷ []) × (found (stale one-waits []) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ 5 ∷ [])
stale-invents = refl , refl
