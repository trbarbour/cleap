{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L, a look with no test of the whole ledger (`sum-limits`): the client's own limits, cut by the sum of its queues, also if there is only one queue.
--   1. The number of the union is between them, after any looks (`sum-right`).
--   2. Unless the test has a number, they are at least as good as what CA37S reads (`as-good`), and the same if there are two queues or more (`the-same`).
-- That the sum is as good also if the test has a number isn't proved here. The comparison finds no exception (REPORT-CA38L, section 5).
module CA38L.Simpler where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (_⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; lowest ; highest ; fresh ; planned)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_ ; ⊒-refl ; sum)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (Empty) renaming (module Around to Zero)
open import CA32P.Right using (module Finish)
open import CA32R.Combined using (many-bounds)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; in-round)
open import CA35D.Triples using (Verdict ; number-is ; uncovered ; lacking ; verdict ; closed-by)
open import CA35K.Record as Record using (all-orders)
open import CA35S.Spent using (module Kept)
open import CA36D.Regions using (regions ; all-in ; plus)
open import CA36D.Right using () renaming (module Around to By-regions)
open import CA36H.Carried using (How ; count-of)
open import CA36H.FollowRight using (parts)
open import CA37D.Turns using (Policy ; Region ; opening-turns ; ask-by-region ; places)
open import CA37H.Paced using (Force ; Pace)
open import CA37H.Right using (Lawful)
open import CA37S.Published using (Inside ; cut-first ; cut-inside)
open import CA37S.Queues
open import CA37S.Right using (module Alike)
open import CA38L.Client
open import CA38L.Served using (module Of)

private variable
  n : Nat

------------------------------------------------------------------------
-- 1. Against what CA37S reads. For any queues

module Against (force : Force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Carrying force which policy last meet number xs ns steps period

  private
    left-open : (v : Verdict n) (k : Limits) → count-of v ≡ nothing → closed-by v k ≡ k
    left-open (number-is _)   k ()
    left-open (uncovered _ _) k e = refl
    left-open (lacking _ _)   k e = refl

    -- Without a number the limits are the client's own ones.
    own : (s : State) → count-of (verdict ns (its-ledger s)) ≡ nothing → limits s ≡ best (client s)
    own s e = by (meets (best (client s)))
      where
      k = best (client s)
      by : (m : Bool) → choose m k (closed-by (verdict ns (its-ledger s)) k) ≡ k
      by true  = refl
      by false = left-open (verdict ns (its-ledger s)) k e

    no-wider : (m : Bool) (ws : List (Queue n)) (k : Limits) → choose m k (cut-with ws k) ⊒ choose m k (narrower k (sum-of ws))
    no-wider true  ws          k = ⊒-refl k
    no-wider false []          k = cut-first k _
    no-wider false (_ ∷ [])    k = cut-first k _
    no-wider false (v ∷ w ∷ ws) k = ⊒-refl (narrower k (sum-of (v ∷ w ∷ ws)))

  as-good : (s : State) (ws : List (Queue n)) → count-of (verdict ns (its-ledger s)) ≡ nothing → queue-limits (queued s ws) ⊒ sum-limits (queued s ws)
  as-good s ws e = subst (λ k → by-queues ws k ⊒ sum-limits (queued s ws)) (sym (own s e)) (no-wider (meets (best (client s))) ws (best (client s)))

  the-same : (s : State) (v w : Queue n) (ws : List (Queue n)) → count-of (verdict ns (its-ledger s)) ≡ nothing → queue-limits (queued s (v ∷ w ∷ ws)) ≡ sum-limits (queued s (v ∷ w ∷ ws))
  the-same s v w ws e = cong (by-queues (v ∷ w ∷ ws)) (own s e)

------------------------------------------------------------------------
-- 2. The number of the union is between them.

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where
  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open By-regions d Shows listed meet meet-exact number number-right using (regions-right)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs (each number xs) zs)
           (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) (steps : List Step) (period : Maybe Nat) (b : Nat) where
    open Carrying force which policy last meet number xs (each number xs) steps period
    open Of force law which policy last meet number xs (each number xs) steps period using (its-run-is)
    open Alike force law which policy last meet number xs (each number xs) steps period using (As-fresh ; is-so ; with-fresh ; fresh-queues)

    private
      N = each number xs
      limited : Known n → Limits
      limited t = many-bounds which N (ledger t)

      Good : Known n → Limits → Set
      Good t k = Sound xs (ledger t) × Inside k (size us)

      enclosed : (t : Known n) → Sound xs (ledger t) → Inside (limited t) (size us)
      enclosed t s = many-enclosed xs which (ledger t) s (planned (ledger t)) us U

      checked : (t : Known n) (k : Limits) → Good t k → Good t (narrower k (limited t))
      checked t k (s , i) = s , cut-inside k (limited t) (size us) i (enclosed t s)

      after-solve : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (learn t q) k
      after-solve t k q _ (s , i) = subst (Sound xs) (sym (learns meet number xs N t q)) (solved-sound xs (ledger t) (question q) s) , i

      after-probe : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (keep t q) k
      after-probe t k q _ (s , i) = each-answer all-orders xs (Sound xs) (λ l q s → solved-sound xs l q s) t q s , i

      good : (a : Nat) → let s = fst (spend a (opening zs b)) in Good (its-known s) (best (client s))
      good a = Kept.spend-keeps (worth N) limited (in-round which 0 N) last period learn keep (ask-by-region which policy N) Good checked after-solve after-probe a (opening zs b)
        (Keeps.next-keeps (worth N) limited (in-round which 0 N) last period Good checked steps _ _ (zeros-sound xs zs e , enclosed (known (with-zeros zs (fresh N)) 0 0) (zeros-sound xs zs e)))

      -- The queues that a fresh reading makes
      sums : (t : Known n) (hs : _) (gs : List (Region n)) → sum-of (map-list (new-queue which N t hs) gs) ≡ all-in which N (ledger t) gs
      sums t hs []       = refl
      sums t hs (g ∷ gs) = cong (plus (its-limits (new-queue which N t hs g))) (sums t hs gs)

      fresh-right : (s : State) → Good (its-known s) (best (client s)) → Inside (sum-limits (queued s (fresh-queues s))) (size us)
      fresh-right s (h , i) = by (meets (best (client s)))
        where
        k = best (client s)
        all = sum-of (fresh-queues s)
        by : (m : Bool) → Inside (choose m k (narrower k all)) (size us)
        by true  = i
        by false = cut-inside k all (size us) i (subst (λ l → Inside l (size us)) (sym (sums (its-known s) (places (place s)) (regions (its-ledger s)))) (regions-right xs (its-ledger s) h which us U))

    -- A record, so that Agda compares clients and not limits
    record Around-it (w : Queued) : Set where
      constructor around
      field
        its : Inside (sum-limits w) (size us)

    private
      -- For any state first, so that Agda needn't look into the one after these solves
      at-state : (w : State × Nat) → Good (its-known (fst w)) (best (client (fst w))) → Around-it (fst (with-fresh w))
      at-state (s , _) h = around (fresh-right s h)

      after-solves : (a : Nat) → Around-it (fst (with-fresh (spend a (opening zs b))))
      after-solves a = at-state (spend a (opening zs b)) (good a)

      moved : (w : State × Nat) (r : Running) → As-fresh w r → Around-it (fst (with-fresh w)) → Around-it (fst (without-pace r))
      moved w r e h = subst (λ v → Around-it (fst v)) (sym (is-so e)) h

    sum-right : (pace : Pace) (how : How) (gs : List (Nat × How)) → Around-it (fst (without-pace (its-run (without-it (grants gs (begin-carrying how pace zs b))))))
    sum-right pace how gs = moved (spend (sum (parts gs)) (opening zs b)) (its-run (without-it (grants gs (begin-carrying how pace zs b)))) (its-run-is how pace zs b gs) (after-solves (sum (parts gs)))
