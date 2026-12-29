{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33L, the part that runs: CA31L's families with clears that are remembered. A clear is
-- a wish: this session gives up this part of the index that it has now. The wish names the
-- version of the index, which is its entry. As soon as each session that has this version
-- wishes it, the part that all of them give up goes, if that gives places back. So the last
-- wish can do it, and so can the release of the last session that keeps the version.
--
-- A wish ends when its session looks up again, asks for another clear, or is released, and
-- when the version is replaced, by a longer index or by a smaller one. No wish outlives its
-- version, so it never clears another one.
--
-- When a clear is made is CA32L's rule (`keepers`, `clearing`), as it is there. Words, entries,
-- families and the charge are CA31L's. No proof is here.
module CA33L.Wishes where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _==_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA30K.Pool using (Question ; Live ; live ; taken ; is ; Tagged ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; released ; cleared ; declined ; no-session)
open import CA31L.Common public
open import CA32L.Thrift using (keepers ; Clearing ; left ; frees ; clearing)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Wishes

record Wish : Set where
  constructor wish
  field
    who     : Nat          -- the session
    version : Nat          -- the entry it had when it asked
    part    : List Bool    -- the way down to what it gives up; the empty way is the whole index

record Wishing (A : Set) : Set where
  constructor wishing
  field
    wishes : List Wish     -- at most one for each session, the newest first
    pool   : Commons A

no-wishes : (slots budget : Nat) → Wishing A
no-wishes s b = wishing [] (none-yet s b)

kept-unless : Bool → Wish → List Wish → List Wish
kept-unless true  w ws = ws
kept-unless false w ws = w ∷ ws

unless : (Wish → Bool) → List Wish → List Wish
unless t []       = []
unless t (w ∷ ws) = kept-unless (t w) w (unless t ws)

-- What this session asked for is forgotten.
without : Nat → List Wish → List Wish
without n = unless (λ w → n == Wish.who w)

-- What was asked about this version is forgotten.
beyond : Nat → List Wish → List Wish
beyond j = unless (λ w → j == Wish.version w)

-- The same value, once all wishes are there
with-wishes : {B : Set} → List Wish → B → B
with-wishes []       x = x
with-wishes (_ ∷ ws) x = with-wishes ws x

-- The sessions that give up something of this version
askers    : Nat → List Wish → List Nat
askers-if : Bool → Nat → List Nat → List Nat
askers j []                = []
askers j (wish n i _ ∷ ws) = askers-if (j == i) n (askers j ws)
askers-if true  n ns = n ∷ ns
askers-if false n ns = ns

------------------------------------------------------------------------
-- 2. The part that all of them give up

-- Two parts lie one inside the other, and the smaller one is common, or they lie apart.
common : List Bool → List Bool → Maybe (List Bool)
common-below : Bool → Bool → Maybe (List Bool) → Maybe (List Bool)
common []       cs       = just cs
common (b ∷ bs) []       = just (b ∷ bs)
common (b ∷ bs) (c ∷ cs) = common-below b c (common bs cs)
common-below true  true  (just ds) = just (true ∷ ds)
common-below false false (just ds) = just (false ∷ ds)
common-below _     _     _         = nothing

with-part : List Bool → Maybe (List Bool) → Maybe (List Bool)
with-part bs nothing   = nothing
with-part bs (just cs) = common bs cs

agreed    : Nat → List Wish → Maybe (List Bool)
agreed-if : Bool → List Bool → Maybe (List Bool) → Maybe (List Bool)
agreed j []                 = just []
agreed j (wish _ i bs ∷ ws) = agreed-if (j == i) bs (agreed j ws)
agreed-if true  bs r = with-part bs r
agreed-if false bs r = r

------------------------------------------------------------------------
-- 3. A version is given back

-- The first session that has this version, and so its request and its places
holder    : Nat → List (Member A) → Maybe (Member A)
holder-if : Bool → Member A → Maybe (Member A) → Maybe (Member A)
holder j []       = nothing
holder j (U ∷ Us) = holder-if (is j (entry-of U)) U (holder j Us)
holder-if true  U r = just U
holder-if false U r = r

module _ {A : Set} where

  -- The smaller index goes to all sessions that had this version, and to those of the family
  -- that had none. All stay in their order.
  settled-as : List Wish → (j : Nat) → Clearing → (q : Question A) → Bounded A (Question.width q) → (family : Nat) → Commons A → Wishing A
  settled-as ws j left  q S′ f P                     = wishing ws P
  settled-as ws j frees q S′ f (commons s b x i all) = wishing (beyond j ws) (commons s b x (suc i) (map (given f (just j) q S′ i) all))

  settled-by : List Wish → (j : Nat) → Maybe (List Bool) → Member A → Commons A → Wishing A
  settled-by ws j nothing   _                              P = wishing ws P
  settled-by ws j (just bs) (member (tagged (live _ q S) _) f) P = go (evict bs S)
    where
    go : Bounded A (Question.width q) → Wishing A
    go S′ = settled-as ws j (clearing (keepers (askers j ws) j (Commons.members P)) (Bounded.used S) (Bounded.used S′)) q S′ f P

  settled-for : List Wish → (j : Nat) → Maybe (Member A) → Commons A → Wishing A
  settled-for ws j nothing  P = wishing ws P
  settled-for ws j (just M) P = settled-by ws j (agreed j ws) M P

  settle : List Wish → Nat → Commons A → Wishing A
  settle ws j P = settled-for ws j (holder j (Commons.members P)) P

  settle-at : List Wish → Maybe Nat → Commons A → Wishing A
  settle-at ws nothing  P = wishing ws P
  settle-at ws (just j) P = settle ws j P

------------------------------------------------------------------------
-- 4. Commands

Answer : Set → Set
Answer A = Outcome A × Wishing A

-- If a lookup replaced the index, the old version is gone.
replaced-if : Bool → Maybe Nat → List Wish → List Wish
replaced-if true  (just j) ws = beyond j ws
replaced-if true  nothing  ws = ws
replaced-if false _        ws = ws

module _ {A : Set} where

  private
    Found : Set
    Found = Maybe (Member A × List (Member A))

  after-lookup : List Wish → (identity : Nat) → (n : Nat) → Found → Told A → Answer A
  after-lookup ws i n nothing        (o , P) = o , wishing ws P
  after-lookup ws i n (just (M , _)) (o , P) = o , wishing (replaced-if (i < Commons.fresh-id P) (entry-of M) (without n ws)) P

  on-wish : List Wish → (s b x i : Nat) → List Bool → List (Member A) → Found → Answer A
  on-wish ws s b x i bs all nothing                                                = declined no-session , wishing ws (commons s b x i all)
  on-wish ws s b x i bs all (just (M@(member (tagged (live n q S) nothing) f) , Ms))  = cleared , wishing ws (commons s b x i (M ∷ Ms))
  on-wish ws s b x i bs all (just (M@(member (tagged (live n q S) (just j)) f) , Ms)) = cleared , settle (wish n j bs ∷ without n ws) j (commons s b x i (M ∷ Ms))

  on-leave : List Wish → (s b x i : Nat) → (n : Nat) → List (Member A) → Found → Answer A
  on-leave ws s b x i n all nothing         = declined no-session , wishing ws (commons s b x i all)
  on-leave ws s b x i n all (just (M , Ms)) = released , settle-at (without n ws) (entry-of M) (commons s b x i Ms)

  unwished : List Wish → Told A → Answer A
  unwished ws (o , P) = o , wishing ws P

  step : Command A → Wishing A → Answer A
  step (open-new q)  (wishing ws P)                     = unwished ws (told (open-new q) P)
  step (fork n)      (wishing ws P)                     = unwished ws (told (fork n) P)
  step (lookup n k)  (wishing ws (commons s b x i all)) = go (taken called n all)
    where
    go : Found → Answer A
    go r = after-lookup ws i n r (on-lookup s b x i k all r)
  step (release n)   (wishing ws (commons s b x i all)) = on-leave ws s b x i n all (taken called n all)
  step (clear n bs)  (wishing ws (commons s b x i all)) = on-wish ws s b x i bs all (taken called n all)

  -- The wishes are made up before the next command, or a history that asks for none would keep
  -- all that was put off, and with it old versions.
  steps  : List (Command A) → Wishing A → List (Answer A)
  onward : List (Command A) → Answer A → List (Answer A)
  steps []       W = []
  steps (c ∷ cs) W = onward cs (step c W)
  onward cs (o , W) = with-wishes (Wishing.wishes W) ((o , W) ∷ steps cs W)
