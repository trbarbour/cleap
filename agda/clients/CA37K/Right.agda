{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37K, the theorems for CA36K's client with a memory.
--
-- * What is paid is what CA36K's client pays for some of the moves, so nothing is paid twice (1).
-- * The number is always between the limits (2), and they never get wider (3).
-- * As long as no pair changes, the last look tells as much as the best number of all looks after these moves (4).
module CA37K.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; subst)
open import Kics.Runtime using (_≤_)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose ; smaller-greatest)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (module Solve)
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_ ; ⊒-trans ; ⊒-refl)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (narrower-is)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros)
open import CA32E.Right using (Empty ; zeros-empty)
open import CA32P.Right using (module Finish)
open import CA32R.Combined using (many-bounds)
open import CA33F.Right using (learns)
open import CA33F.Tail using (ledger ; Asked ; question ; module Answer)
open import CA34K.Once using (Different)
open import CA34K.Right using (SameKey)
open import CA35K.Record as Record using (Kept-under ; module Keep)
open import CA36K.Inside
open import CA36K.Paid using (moves-keep)
open import CA36K.Right using (Learned ; learned-refl ; learned-trans ; between-them) renaming (module Around to Before)
open import CA37K.Client
open import CA37K.Recall
open import CA37K.Wider
import CA37K.Safe as Safe

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. What is paid

module Any (how : Kept-under) (which : Choice n) (more : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Remembering how which more meet number xs ns steps period

  private
    state-after : (w : Move) (s : State) (L : Look n) (l : Nat) → itself (after-move w s L l) ≡ s
    state-after (turns (first _))  s L l = refl
    state-after (turns (second _)) s L l = refl
    state-after (turns (offer _))  s L l = refl
    state-after (group _)          s L l = refl

  SOME-MOVES : (ws : List Move) (b : Both) → Σ (List Move) λ vs → itself (all ws b) ≡ moves vs (itself b)
  SOME-MOVES []       b              = [] , refl
  SOME-MOVES (w ∷ ws) b@(both s L l) = by (meets (between L))
    where
    by : (d : Bool) → Σ (List Move) λ vs → itself (all ws (choose d (both s L (credit w + l)) (after-move w (move w s) L l))) ≡ moves vs s
    by true  = SOME-MOVES ws (both s L (credit w + l))
    by false = let vs , e = SOME-MOVES ws (after-move w (move w s) L l) in w ∷ vs , trans e (subst (λ s′ → moves vs (itself (after-move w (move w s) L l)) ≡ moves vs s′) (state-after w (move w s) L l) refl)

  NO-REPEAT-HERE : (zs : Hints n) (ws : List Move) → Different SameKey (paid (itself (all ws (started zs))))
  NO-REPEAT-HERE zs ws = let vs , e = SOME-MOVES ws (started zs) in subst (λ s → Different SameKey (paid s)) (sym e) (NO-REPEAT zs vs)

  ----------------------------------------------------------------------
  -- 3. No move makes the limits wider.

  reading-narrows : (s : State) (L : Look n) → between L ⊒ between (reading s L)
  reading-narrows s L = ⊒-trans (between L) k (between (reading s L)) (narrower-is (between L) (best (client s))) (fst (NARROWS which ns (look-is k (memory L)) (ledger-in s)))
    where k = narrower (between L) (best (client s))

  NEVER-WIDER : (ws : List Move) (b : Both) → between (seen b) ⊒ between (seen (all ws b))
  NEVER-WIDER []       b              = ⊒-refl (between (seen b))
  NEVER-WIDER (w ∷ ws) b@(both s L l) = ⊒-trans (between L) (between (seen (one w b))) (between (seen (all ws (one w b)))) (by (meets (between L))) (NEVER-WIDER ws (one w b))
    where
    after : (w : Move) (s : State) → between L ⊒ between (seen (after-move w s L l))
    after (turns (first _))  s = reading-narrows s L
    after (turns (second _)) s = reading-narrows s L
    after (turns (offer _))  s = ⊒-refl (between L)
    after (group _)          s = reading-narrows s L
    by : (d : Bool) → between L ⊒ between (seen (choose d (both s L (credit w + l)) (after-move w (move w s) L l)))
    by true  = ⊒-refl (between L)
    by false = after w (move w s)

------------------------------------------------------------------------
-- 2. The number is between the limits.

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two-tight d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open Before d Shows listed meet meet-exact number number-right using (ANSWERED ; GOOD ; START ; Good)
  open Safe.Around d Shows listed meet meet-exact number number-right using (SAFE-TOO)

  module _ {n : Nat} (xs : Family X n) (steps : List Step) (period : Maybe Nat) (how : Kept-under) (which : Choice n) (more : Nat) where
    private
      N = each number xs
    open Remembering how which more meet number xs N steps period
    open Any how which more meet number xs N steps period
    open Solve meet number xs N using (solved)

    module _ (us : List A) (U : Listing d (Some xs) us) where
      private
        Fine : State → Set
        Fine = Good xs us U steps period how which more

        both-hold : (k m : Limits) (z : Nat) → Inside k z → Inside m z → Inside (narrower k m) z
        both-hold (from-to l h) (from-to l′ h′) z (p , p′) (q , q′) = larger-least l l′ z p q , smaller-greatest h h′ z p′ q′

        reading-holds : (s : State) (L : Look n) → Fine s → Inside (between L) (size us) → Inside (between (reading s L)) (size us)
        reading-holds s L g i = SAFE-TOO xs which (ledger-in s) (fst (fst g)) us U (look-is (narrower (between L) (best (client s))) (memory L)) (both-hold (between L) (best (client s)) (size us) i (snd g))

        AllFine : Both → Set
        AllFine b = Fine (itself b) × Inside (between (seen b)) (size us)

        after-fine : (w : Move) (s : State) (L : Look n) (l : Nat) → Fine s → Inside (between L) (size us) → AllFine (after-move w s L l)
        after-fine (turns (first _))  s L l g i = g , reading-holds s L g i
        after-fine (turns (second _)) s L l g i = g , reading-holds s L g i
        after-fine (turns (offer _))  s L l g i = g , i
        after-fine (group _)          s L l g i = g , reading-holds s L g i

        all-fine : (ws : List Move) (b : Both) → AllFine b → AllFine (all ws b)
        all-fine []       b              h       = h
        all-fine (w ∷ ws) b@(both s L l) (g , i) = all-fine ws (one w b) (by (meets (between L)))
          where
          by : (d : Bool) → AllFine (choose d (both s L (credit w + l)) (after-move w (move w s) L l))
          by true  = g , i
          by false = after-fine w (move w s) L l (GOOD xs us U steps period how which more (w ∷ []) s g) i

      BETWEEN : (zs : Hints n) → Empty meet number xs N zs → (ws : List Move) → Inside (between (seen (all ws (started zs)))) (size us)
      BETWEEN zs e ws = snd (all-fine ws (started zs) (g , reading-holds (begin zs) (look-is (best (client (begin zs))) (nothing-yet (ledger-in (begin zs)))) g (snd g)))
        where g = START xs us U steps period how which more zs e

    --------------------------------------------------------------------
    -- 4. Histories that change no pair

    LEARNS : (ws : List Move) (s : State) → Sound xs (ledger-in s) → Sound xs (ledger-in (moves ws s)) × Learned (ledger-in s) (ledger-in (moves ws s))
    LEARNS ws s g = moves-keep C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with (λ z _ → Known-from (ledger (fst z))) (λ _ _ h → h)
        (λ z _ q _ h → by-client z q h) (λ z _ q _ h → by-queue z q h) ws s (g , learned-refl (ledger-in s))
      where
      Known-from : Ledger n → Set
      Known-from l = Sound xs l × Learned (ledger-in s) l
      by-client : (z : _) (q : Asked n) → Known-from (ledger (fst z)) → Known-from (ledger (fst (C.solve-with z q)))
      by-client (t , _) q (s′ , l) = subst Known-from (sym (learns meet number xs N t q))
        (solved-sound xs (ledger t) (question q) s′ , learned-trans (ledger-in s) (ledger t) (solved (ledger t) (question q)) l (ANSWERED xs (ledger t) (question q) s′))
      by-queue : (z : _) (q : Asked n) → Known-from (ledger (fst z)) → Known-from (ledger (fst (pay-with z q)))
      by-queue (t , _) q h = each-answer how xs Known-from
        (λ l q (s′ , l′) → solved-sound xs l q s′ , learned-trans (ledger-in s) l (solved l q) l′ (ANSWERED xs l q s′)) t q h

    -- The ledger after each move
    ledgers : List Move → State → List (Ledger n)
    ledgers []       s = []
    ledgers (w ∷ ws) s = ledger-in (move w s) ∷ ledgers ws (move w s)

    GROWING : (ws : List Move) (s : State) → Sound xs (ledger-in s) → SamePairs (ledger-in s) (ledger-in (moves ws s)) → Growing which N (ledger-in s) (ledgers ws s)
    GROWING []       s g e = tt
    GROWING (w ∷ ws) s g e = ((λ a b → trans (fst (e a b)) (sym (fst (e′ a b))) , trans (snd (e a b)) (sym (snd (e′ a b)))) , snd (snd one-on)) , GROWING ws (move w s) (fst one-on) e′
      where
      one-on = LEARNS (w ∷ []) s g
      e′ : SamePairs (ledger-in (move w s)) (ledger-in (moves ws (move w s)))
      e′ = fst (between-them (ledger-in s) (ledger-in (move w s)) (ledger-in (moves ws (move w s))) (snd one-on) (snd (LEARNS ws (move w s) (fst one-on))) e)

    -- **If a history changes no pair, a look after each move, with the memory alone, ends with limits that are as good as the best number of all of them.**
    MEMORY-ENOUGH : (ws : List Move) (s : State) → Sound xs (ledger-in s) → SamePairs (ledger-in s) (ledger-in (moves ws s)) → (M : Memory n) →
                    numbers which N (many-bounds which N (ledger-in s)) (ledgers ws s) ⊒ between (looks which N (recalled which N M (ledger-in s)) (ledgers ws s))
    MEMORY-ENOUGH ws s g e M = ALL-LOOKS which N (ledger-in s) M (ledgers ws s) (GROWING ws s g e)

------------------------------------------------------------------------
-- 5. CA27F's blocks

module OfBlocks (how : Kept-under) (which : Choice n) (more : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  open Remembering how which more joint tuples as (each tuples as) steps period

  after : List Move → Both
  after ws = all ws (started (Zeros.proved way as tried))

  UNION-BETWEEN : (us : List (Val j)) → Lists (D.Some as) us → (ws : List Move) → let k = between (seen (after ws)) in (lowest k ≤ size us) × (size us ≤ highest k)
  UNION-BETWEEN us U = Around.BETWEEN (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as steps period how which more us U (Zeros.proved way as tried) (zeros-empty way as tried)
