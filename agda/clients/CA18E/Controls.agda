{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18E, closed cases with results written by hand, and six ways to reuse a round
-- that are each wrong in one respect.
module CA18E.Controls where

open import Kics.Base
open import Kics.Bag using (cong ; sym ; trans)
open import Kics.Runtime
open import CA13I.Replay using (trace ; each-of)
open import CA14G.Machine
open import CA14G.Bands using (defer ; band ; sides ; found)
open import CA16C.Footprint
open import CA18E.Rebase
open import CA18E.Replay
open import CA18E.Machine
open Keep

a b c d : ID
a = false ∷ []
b = true ∷ []
c = false ∷ false ∷ []
d = true ∷ true ∷ []

private
  size : {A : Set} → List A → Nat
  size []       = 0
  size (_ ∷ xs) = suc (size xs)

  head-or : {A : Set} → A → List A → A
  head-or x []      = x
  head-or _ (x ∷ _) = x

------------------------------------------------------------------------
-- 1. Two callers that agree on all that the first round asks, and not on `b`

later-b : Tree Nat
later-b = choice a (choice b (ret 0) (ret 1)) (ret 2)

b-left b-right : Decisions
b-left  = (b , false) ∷ []
b-right = (b , true) ∷ []

waiting-a : List (Owed Nat)
waiting-a = owes [] a (choice b (ret 0) (ret 1)) (ret 2) ∷ []

first-round : first 0 b-left later-b ≡ round (run-of (outcome [] cut) ((a , nothing) ∷ [])) waiting-a
first-round = refl
b-right-fits : Matches (asks (first 0 b-left later-b)) b-right
b-right-fits = refl , tt

-- The next round asks for `b` first.
next-asks : asks (next 0 b-left waiting-a) ≡ (b , just false) ∷ []
next-asks = refl
next-differs : (given-by (next 0 b-left waiting-a) ≡ 0 ∷ 2 ∷ []) × (given-by (next 0 b-right waiting-a) ≡ 1 ∷ 2 ∷ [])
next-differs = refl , refl

-- The second caller takes the first round from the record and goes on by itself.
goes-on : (resume 5 (raise 0 (restored [] b-right (first 0 b-left later-b))) ≡ state (2 ∷ 1 ∷ []) [] [])
        × (resume 5 (raise 0 (resume 1 (start 0 b-right later-b))) ≡ state (2 ∷ 1 ∷ []) [] [])
goes-on = refl , refl
by-theorem : (p : Nat) → resume p (raise 0 (resume 1 (start 0 b-right later-b))) ≡ resume p (raise 0 (restored [] b-right (first 0 b-left later-b)))
by-theorem p = one-more 0 later-b b-left b-right b-right-fits 0 p 1 tt

-- Wrong: the check of the first round taken for that of the next one
FirstIsFinal : Set
FirstIsFinal = (n g : Nat) (t : Tree Nat) (δ ε : Decisions) → Matches (asks (first n δ t)) ε → next g ε (owed n [] δ t) ≡ next g δ (owed n [] δ t)
first-is-not-final : FirstIsFinal → ⊥
first-is-not-final h with cong (λ p → head-or 7 (given-by p)) (h 0 0 later-b b-left b-right b-right-fits)
... | ()

-- Wrong: the waiting choices taken with the paths that they had for the first caller
PathsCopied : Set
PathsCopied = (n g : Nat) (t : Tree Nat) (δ ε : Decisions) → Matches (asks (first n δ t)) ε → found (sides g (defer n δ t)) ≡ band n g ε t
paths-not-copied : PathsCopied → ⊥
paths-not-copied h with cong (head-or 7) (h 0 0 later-b b-left b-right b-right-fits)
... | ()

-- The same in the middle of a round. After one transition only `a` was asked, and the
-- items that are pending have the first caller's `b` in their paths.
paused : now (resume 1 (start 1 b-left later-b)) ≡ item 0 ((a , false) ∷ b-left) (choice b (ret 0) (ret 1)) ∷ item 0 ((a , true) ∷ b-left) (ret 2) ∷ []
paused = refl
paused-copied : (latest (resume 4 (start 1 b-left later-b)) ≡ 2 ∷ 0 ∷ []) × (latest (resume 4 (start 1 b-right later-b)) ≡ 2 ∷ 1 ∷ [])
paused-copied = refl , refl

------------------------------------------------------------------------
-- 2. The check of the next round alone

coin : Tree Nat
coin = choice a (ret 0) (ret 1)

a-right : Decisions
a-right = (a , true) ∷ []

-- It asks nothing: `a` was asked by the first round, and is opened without a new question.
coin-next : next 0 [] (owed 0 [] [] coin) ≡ round (run-of (outcome (trace 0 ((a , false) ∷ []) 0 ∷ trace 1 ((a , true) ∷ []) 0 ∷ []) exhausted) []) []
coin-next = refl

-- Wrong: a caller that has decided `a` gets both sides.
NextAlone : Set
NextAlone = (n g : Nat) (t : Tree Nat) (δ ε : Decisions) → Matches (asks (next g δ (owed n [] δ t))) ε → given-by (next g δ (owed n [] δ t)) ≡ band n g ε t
next-not-alone : NextAlone → ⊥
next-not-alone h with h 0 0 coin [] a-right tt
... | ()

------------------------------------------------------------------------
-- 3. The limit belongs to the record

-- The same questions with limits 0 and 1, and other rounds
same-questions : asks (first 0 [] coin) ≡ asks (first 1 [] coin)
same-questions = refl

LimitForgotten : Set
LimitForgotten = (n m : Nat) (t : Tree Nat) (δ ε : Decisions) → Matches (asks (first n δ t)) ε → first m ε t ≡ first n δ t
limit-not-forgotten : LimitForgotten → ⊥
limit-not-forgotten h with cong (λ p → size (owing p)) (h 0 1 coin [] [] (refl , tt))
... | ()

-- So does the step to the next one.
step-matters : (given-by (next 0 [] (owed 0 [] [] later-b)) ≡ 2 ∷ []) × (given-by (next 1 [] (owed 0 [] [] later-b)) ≡ 0 ∷ 1 ∷ 2 ∷ [])
step-matters = refl , refl

------------------------------------------------------------------------
-- 4. Only failures

barren : Tree Nat
barren = choice a (choice b fail fail) fail

-- No answer, and still a question that counts
barren-round : first 1 [] barren ≡ round (run-of (outcome [] cut) ((a , nothing) ∷ (b , nothing) ∷ [])) (owes ((a , false) ∷ []) b fail fail ∷ [])
barren-round = refl
barren-elsewhere : first 1 b-right barren ≡ round (run-of (outcome [] exhausted) ((a , nothing) ∷ (b , just true) ∷ [])) []
barren-elsewhere = refl
barren-refused : matches (asks (first 1 [] barren)) b-right ≡ false
barren-refused = refl

-- Wrong: a round with the same answers taken for the same round
AnswersAlone : Set
AnswersAlone = (n : Nat) (t : Tree Nat) (δ ε : Decisions) → given-by (first n δ t) ≡ given-by (first n ε t) → finished (later (restored [] ε (first n δ t))) ≡ status (search n ε t)
answers-not-enough : AnswersAlone → ⊥
answers-not-enough h with h 1 barren [] b-right refl
... | ()

------------------------------------------------------------------------
-- 5. Nothing waits

coin-done : (first 1 [] coin ≡ round (run-of (outcome (trace 0 ((a , false) ∷ []) 0 ∷ trace 1 ((a , true) ∷ []) 0 ∷ []) exhausted) ((a , nothing) ∷ [])) [])
          × (finished (later (restored [] b-left (first 1 [] coin))) ≡ exhausted)
coin-done = refl , refl

-- Then every later round is empty, for every caller, and asks nothing.
nothing-more : (g : Nat) (ε : Decisions) → next {Nat} g ε [] ≡ round nothing-ran []
nothing-more g ε = refl
machine-rests : (g p : Nat) (ε : Decisions) → resume p (raise g (restored [] ε (first 1 [] coin))) ≡ restored [] ε (first 1 [] coin)
machine-rests g zero    ε = refl
machine-rests g (suc p) ε = refl

------------------------------------------------------------------------
-- 6. Two choices wait, with different decisions of the search's own

two-sided : Tree Nat
two-sided = choice a (choice b (ret 0) (ret 1)) (choice c (choice a (ret 2) (ret 3)) (choice d (ret 4) (ret 5)))

-- A caller with a binding that the first round doesn't ask for. It is kept behind the search's own.
d-right : Decisions
d-right = (d , true) ∷ []
in-order : each-of (at d-right) (owing (first 1 [] two-sided))
         ≡ waits ((a , false) ∷ (d , true) ∷ []) b (ret 0) (ret 1)
         ∷ waits ((a , true) ∷ (d , true) ∷ []) c (choice a (ret 2) (ret 3)) (choice d (ret 4) (ret 5)) ∷ []
in-order = refl
-- `a` is answered by the search's own decision, `d` by the caller's.
both-used : resume 9 (raise 0 (restored [] d-right (first 1 [] two-sided))) ≡ state (5 ∷ 3 ∷ 1 ∷ 0 ∷ []) [] []
both-used = refl

-- Wrong: only the caller's decisions, without the search's own
OwnForgotten : Set
OwnForgotten = (n g : Nat) (t : Tree Nat) (δ : Decisions) → found (sides g (each-of (λ o → waits δ (at-key o) (if-left o) (if-right o)) (owed n [] δ t))) ≡ band n g δ t
own-needed : OwnForgotten → ⊥
own-needed h with cong size (h 1 1 two-sided d-right)
... | ()

------------------------------------------------------------------------
-- 7. A caller that fits both rounds takes both from the record

both-rounds : Matches (all-asks (rounds (0 ∷ 0 ∷ []) b-left waiting-a)) ((d , true) ∷ b-left)
both-rounds = refl , tt
taken : resume 5 (raise 0 (resume 1 (start 0 ((d , true) ∷ b-left) later-b))) ≡ restored [] ((d , true) ∷ b-left) (next 0 b-left waiting-a)
taken = next-replayed 0 later-b b-left ((d , true) ∷ b-left) (refl , tt) 0 5 1 (refl , tt) tt tt
