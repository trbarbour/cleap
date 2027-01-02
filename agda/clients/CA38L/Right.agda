{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L, the theorems, for blocks with any conditions and hidden names, and for any credit, budget, pace, policy, parts and looks:
--
-- * without what is carried, all is as in CA37S: client, queues, credit, and everything that is published (`same-publishing`). So CA37S's theorems hold here;
-- * after each look the carried test has the number that a fresh test of this ledger has, or neither has one (`Fresh-at.whole`), unless the client's own limits
--   meet and nobody reads it. The limits that are read are CA37D's, from the whole ledger and by region (`Fresh-at.limits-too`, `reading`);
-- * so what is published holds the number of the union and never gets wider (`published-around`, `Always.never-wider`).
module CA38L.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; Limits ; fresh)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros-empty) renaming (module Around to Zero)
open import CA32R.Combined using (many-bounds)
open import CA33D.Classes using (all-singles)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; in-round)
open import CA34H.Cliques using (names)
open import CA35D.Triples using (Verdict ; number-is ; uncovered ; lacking ; verdict ; closed-by)
open import CA35K.Record as Record using (all-orders)
open import CA35S.Spent using (module Kept)
open import CA36H.Carried hiding (left)
open import CA36H.FollowRight using (parts)
open import CA36H.Right using (module Around⁗)
open import CA37D.Client using (module Regional)
open import CA37D.Turns using (Policy ; Turns ; opening-turns ; ask-by-region)
open import CA37H.Paced using (Force ; Pace)
open import CA37H.Right using (Lawful)
open import CA37S.Queues using (by-queues)
open import CA37S.Right using (module Alike)
import CA37S.Published as P
open import CA38L.Client

private variable
  j n : Nat

private
  same-closed : (v : Verdict n) (k : Limits) → closed-with (count-of v) k ≡ closed-by v k
  same-closed (number-is _)   k = refl
  same-closed (uncovered _ _) k = refl
  same-closed (lacking _ _)   k = refl

  -- What holds if the client's own limits meet, and if they don't
  unless : (m : Bool) (c c′ : Carried n) (v : Verdict n) → number-of c′ ≡ count-of v → m ≡ false → number-of (choose m c c′) ≡ count-of v
  unless true  c c′ v e ()
  unless false c c′ v e _ = e

  with-it : (k : Limits) (c c′ : Carried n) (v : Verdict n) → number-of c′ ≡ count-of v → choose (meets k) k (closed-with (number-of (choose (meets k) c c′)) k) ≡ choose (meets k) k (closed-by v k)
  with-it k c c′ v e = by (meets k)
    where
    by : (m : Bool) → choose m k (closed-with (number-of (choose m c c′)) k) ≡ choose m k (closed-by v k)
    by true  = refl
    by false = trans (cong (λ u → closed-with u k) e) (same-closed v k)

------------------------------------------------------------------------
-- 1. A caller sees CA36H's test and the limits at the same ledger.
module Fresh (force : Force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Carrying force which policy last meet number xs ns steps period

  -- It is a record, so that Agda compares states and not what the limits unfold to.
  record Fresh-at (s : State) (c : Carried n) : Set where
    constructor fresh-at
    field
      whole       : meets (best (client s)) ≡ false → number-of c ≡ count-of (verdict ns (its-ledger s))
      limits-too  : whole-limits s c ≡ limits s
  open Fresh-at public

  -- Without what is carried, the client is this one of CA37S. A record over any two clients: Agda runs out of memory on a record with the clients inside.
  record Without (x : Carrying) (y : Publishing) : Set where
    constructor as-in
    field
      same-publishing : without-it x ≡ y
  open Without public

  -- What is said of a client from the beginning
  module _ (pace : Pace) (zs : Hints n) (b : Nat) (how : How) (gs : List (Nat × How)) where
    -- It publishes the same as CA37S's client, and is the same but for what it carries.
    As-in-CA37S : Set
    As-in-CA37S = Without (grants gs (begin-carrying how pace zs b)) (publish-all (parts gs) (begin-publishing pace zs b))

    -- The test is as fresh as if it had been made now, from the ledger that CA37D has after these parts.
    Always-fresh : Set
    Always-fresh = Fresh-at (fst (spend-all (parts gs) (opening zs b , 0))) (what-is-carried (grants gs (begin-carrying how pace zs b)))

-- What is carried looks at the client's ledger and its own limits. Whose turn it is, what was paid by whom, the budget and the next question don't matter.
module Requests (force : Force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Carrying force which policy last meet number xs ns steps period

  another-request : (how : How) (k : Client) (p p′ : Turns n) (b b′ l l′ : Nat) (qs qs′ : List (Asked n)) (c : Carried n) → carry how (state k p b l qs) c ≡ carry how (state k p′ b′ l′ qs′) c
  another-request how k p p′ b b′ l l′ qs qs′ c = refl

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where
  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open Around⁗ d Shows listed meet meet-exact number number-right using (Stands ; untouched-stands ; look-stands ; stands-still ; same-count)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs (each number xs) zs)
           (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) (steps : List Step) (period : Maybe Nat) (b : Nat) (pace : Pace) where
    private
      ms  = names (everyone n)
      all = all-singles (each number xs)
    open Carrying force which policy last meet number xs (each number xs) steps period
    open Fresh force which policy last meet number xs (each number xs) steps period
    open Alike force law which policy last meet number xs (each number xs) steps period using (As-fresh ; as-fresh ; is-so ; more-is)

    private
      -- The ledger is sound, and what is carried fits it.
      Fits : Ledger n → Carried n → Set
      Fits t c = Sound xs t × Stands xs us U all ms t c

      one-more : (c : Carried n) (t : Ledger n) (q : _) → Fits t c → Fits _ c
      one-more c t q (z , h) = solved-sound xs t q z , stands-still xs us U all ms t z q c h

      -- Any solves between two looks, whoever asks: nothing is done for what is carried.
      spend-fits : (c : Carried n) (a : Nat) (s : State) → Fits (its-ledger s) c → Fits (its-ledger (fst (spend a s))) c
      spend-fits c a s h = Kept.spend-keeps (worth (each number xs)) (λ t → many-bounds which (each number xs) (ledger t)) (in-round which 0 (each number xs)) last period learn keep (ask-by-region which policy (each number xs))
          (λ t _ → Fits (ledger t) c) (λ _ _ h → h) after-solve after-probe a s h
        where
        after-solve : (t : Known n) (k : Limits) (q : Asked n) → worth (each number xs) t q ≡ true → Fits (ledger t) c → Fits (ledger (learn t q)) c
        after-solve t k q _ h = subst (λ t → Fits t c) (sym (learns meet number xs (each number xs) t q)) (one-more c (ledger t) (question q) h)
        after-probe : (t : Known n) (k : Limits) (q : Asked n) → worth (each number xs) t q ≡ true → Fits (ledger t) c → Fits (ledger (keep t q)) c
        after-probe t k q _ h = each-answer all-orders xs (λ t → Fits t c) (one-more c) t q h

      looked-at : (how : How) (s : State) (c : Carried n) → Fits (its-ledger s) c → Fresh-at s (carry how s c)
      looked-at how s c (z , h) = fresh-at (unless (meets (best (client s))) c _ (verdict (each number xs) (its-ledger s)) same) (with-it (best (client s)) c _ (verdict (each number xs) (its-ledger s)) same)
        where same = same-count xs us U all ms (its-ledger s) z how c h

      carry-fits : (how : How) (s : State) (c : Carried n) → Fits (its-ledger s) c → Fits (its-ledger s) (carry how s c)
      carry-fits how s c (z , h) = z , if-met (meets (best (client s)))
        where
        if-met : (m : Bool) → Stands xs us U all ms (its-ledger s) (choose m c (looked (each number xs) (its-ledger s) how c))
        if-met true  = h
        if-met false = look-stands xs us U all ms (its-ledger s) z how c h

      -- `w` is CA37D's state and its credit.
      record Fine (w : State × Nat) (x : Carrying) : Set where
        constructor fine
        field
          alike : As-fresh w (its-run (without-it x))
          fits  : Fits (its-ledger (fst w)) (what-is-carried x)
          is-now : Fresh-at (fst w) (what-is-carried x)
      open Fine

      record Seen (w : State × Nat) (cut : Limits → Limits) (r : Running) (x : Carrying) : Set where
        constructor seen-so
        field
          is-fine : Fine w x
          same    : without-it x ≡ publishing r (cut (queue-limits (fst (without-pace r))))
      open Seen

      seen-right : (cut : Limits → Limits) (how : How) (w : State × Nat) (r : Running) (c : Carried n) → As-fresh w r → Fits (its-ledger (fst w)) c → Seen w cut r (seen cut how c r)
      seen-right cut how (s , _) r@(running _ (queued s′ ws) _) c e h = seen-so (fine e (carry-fits′ one-state h) (looked-at′ one-state h))
          (cong (λ k → publishing r (cut (by-queues ws k))) (limits-too (looked-at how s′ c (subst (λ s → Fits (its-ledger s) c) (sym one-state) h))))
        where
        one-state : s′ ≡ s
        one-state = cong (λ v → its-state (fst v)) (is-so e)
        carry-fits′ : {s s′ : State} → s′ ≡ s → Fits (its-ledger s) c → Fits (its-ledger s) (carry how s′ c)
        carry-fits′ {s} refl h = carry-fits how s c h
        looked-at′ : {s s′ : State} → s′ ≡ s → Fits (its-ledger s) c → Fresh-at s (carry how s′ c)
        looked-at′ {s} refl h = looked-at how s c h

      grant-right : (g : Nat × How) (w : State × Nat) (x : Carrying) → Fine w x → Fine (spend-more (fst g) w) (grant g x) × (without-it (grant g x) ≡ publish (fst g) (without-it x))
      grant-right (a , how) w (carrying (publishing (running p q left) k) c) h = by (run (left + a) p q) (more-is a w p q left (alike h))
        where
        by : (r : Running) → As-fresh (spend-more a w) r → Fine (spend-more a w) (seen (narrower k) how c r) × (without-it (seen (narrower k) how c r) ≡ look k r)
        by r@(running _ _ _) e = is-fine s , same s
          where s = seen-right (narrower k) how (spend-more a w) r c e (spend-fits c (snd w + a) (fst w) (fits h))

      grants-right : (gs : List (Nat × How)) (w : State × Nat) (x : Carrying) → Fine w x → Fine (spend-all (parts gs) w) (grants gs x) × (without-it (grants gs x) ≡ publish-all (parts gs) (without-it x))
      grants-right []       w x h = h , refl
      grants-right (g ∷ gs) w x h = let f , e = grant-right g w x h ; f′ , e′ = grants-right gs (spend-more (fst g) w) (grant g x) f in
        f′ , trans e′ (cong (publish-all (parts gs)) e)

      -- For any ledger, so that Agda needn't work out the first one
      opened-fits : (t : Known n) → Fits (ledger t) (untouched (each number xs)) → Fits (its-ledger (state (opened steps t) opening-turns b 0 [])) (untouched (each number xs))
      opened-fits t h = Keeps.next-keeps (worth (each number xs)) (λ t → many-bounds which (each number xs) (ledger t)) (in-round which 0 (each number xs)) last period (λ t _ → Fits (ledger t) (untouched (each number xs))) (λ _ _ h → h)
        steps t (many-bounds which (each number xs) (ledger t)) h

      begins : (how : How) → Seen (opening zs b , 0) (λ k → k) (running pace (begin-queued zs b) 0) (begin-carrying how pace zs b)
      begins how = seen-right (λ k → k) how (opening zs b , 0) (running pace (begin-queued zs b) 0) (untouched (each number xs)) (as-fresh refl)
        (opened-fits (known (with-zeros zs (fresh (each number xs))) 0 0) (zeros-sound xs zs e , untouched-stands xs us U all ms (with-zeros zs (fresh (each number xs)))))

      -- What is published at first is the first reading. For any queues, for the same reason
      at-first : (w : Queued) (x : Carrying) {v : State × Nat} → Seen v (λ k → k) (running pace w 0) x → without-it x ≡ publishing (running pace w 0) (queue-limits w)
      at-first w x h = same h

    module _ (how : How) (gs : List (Nat × How)) where
      private
        end : Fine (spend-all (parts gs) (opening zs b , 0)) (grants gs (begin-carrying how pace zs b)) × (without-it (grants gs (begin-carrying how pace zs b)) ≡ publish-all (parts gs) (without-it (begin-carrying how pace zs b)))
        end = grants-right gs (opening zs b , 0) (begin-carrying how pace zs b) (is-fine (begins how))
        first : without-it (begin-carrying how pace zs b) ≡ begin-publishing pace zs b
        first = at-first (begin-queued zs b) (begin-carrying how pace zs b) (begins how)

      publishes-the-same : Fresh.As-in-CA37S force which policy last meet number xs (each number xs) steps period pace zs b how gs
      publishes-the-same = as-in (trans (snd end) (cong (publish-all (parts gs)) first))

      fresh-after-each : Fresh.Always-fresh force which policy last meet number xs (each number xs) steps period pace zs b how gs
      fresh-after-each = is-now (fst end)

