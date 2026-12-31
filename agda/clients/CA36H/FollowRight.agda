{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H, the theorems for CA35S's client. For any parts of the credit, any budget, and any look after each part:
--
-- * the client's own state is that of CA35S (`same-client`), so it pays for the same questions;
-- * the limits after each part are those of CA35S, which makes the verdict again (`same-limits`);
-- * the number is that of a fresh verdict, unless the client's own limits meet and nobody looks (`after-each-part`).
module CA36H.FollowRight where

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
open import CA31P.Hints using (Hints)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros-empty) renaming (module Around to Zero)
open import CA33D.Classes using (all-singles)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA34H.Cliques using (names)
open import CA35D.Right using (module Covering)
open import CA35D.Triples using (Verdict ; number-is ; uncovered ; lacking ; verdict ; closed-by)
open import CA35K.Record as Record using (all-orders)
open import CA35S.Spent using (module Kept)
open import CA35S.Triples using (look-for ; start)
open import CA36H.Carried hiding (left)
open import CA36H.Follow
open import CA36H.Right using (module Around⁗)

private variable
  j n : Nat

-- The credit without the looks
parts : List (Nat × How) → List Nat
parts []             = []
parts ((a , _) ∷ ps) = a ∷ parts ps

private
  same-closed : (v : Verdict n) (k : Limits) → closed-with (count-of v) k ≡ closed-by v k
  same-closed (number-is _)   k = refl
  same-closed (uncovered _ _) k = refl
  same-closed (lacking _ _)   k = refl

  unless : (m : Bool) (c c′ : Carried n) (v : Verdict n) → number-of c′ ≡ count-of v → m ≡ false → number-of (choose m c c′) ≡ count-of v
  unless true  c c′ v e ()
  unless false c c′ v e _ = e

  with-it : (k : Limits) (c c′ : Carried n) (v : Verdict n) → number-of c′ ≡ count-of v → choose (meets k) k (closed-with (number-of (choose (meets k) c c′)) k) ≡ choose (meets k) k (closed-by v k)
  with-it k c c′ v e = by (meets k)
    where
    by : (m : Bool) → choose m k (closed-with (number-of (choose m c c′)) k) ≡ choose m k (closed-by v k)
    by true  = refl
    by false = trans (cong (λ u → closed-with u k) e) (same-closed v k)

-- The limits here are those that CA35S finds with a fresh verdict at this state. A record, so that Agda compares states and not what the limits
-- unfold to.
module _ (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  private
    module C = Following which group meet number xs ns steps period

  record Limits-as-in (w : C.State × Nat) (f : C.Followed) : Set where
    constructor as-in
    field
      same : C.limits-now f ≡ C.limits (fst w)

  Limits-stay : Hints n → (budget : Nat) → List (Nat × How) → Set
  Limits-stay zs b ps = Limits-as-in (C.spend-all (parts ps) (C.opening zs b , 0)) (C.after ps (C.opened-with zs b))

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Covering d Shows listed meet meet-exact number number-right using (verdict-right)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open Around⁗ d Shows listed meet meet-exact number number-right using (Stands ; untouched-stands ; look-stands ; stands-still ; same-count)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs (each number xs) zs)
           (steps : List Step) (period : Maybe Nat) (which : Choice n) (group : Nat) (b : Nat) where
    private
      N   = each number xs
      ms  = names (everyone n)
      all = all-singles N
    open Following which group meet number xs N steps period

    -- The ledger is sound, and what was carried fits it.
    Fits : Ledger n → Carried n → Set
    Fits t c = Sound xs t × Stands xs us U all ms t c

    -- What was carried has the number that a fresh verdict has here, unless the client's own limits meet, and the limits are those of CA35S.
    -- It is a record, so that Agda compares states and not what the limits unfold to.
    record Up-to-date (f : Followed) : Set where
      constructor up-to-date
      field
        the-number : meets (best (client (fst (reached f)))) ≡ false → number-of (carried f) ≡ count-of (verdict N (known-in (fst (reached f))))
        the-limits : limits-now f ≡ limits (fst (reached f))
    open Up-to-date public

    private
      looked-at : (how : How) (w : State × Nat) (c : Carried n) → Fits (known-in (fst w)) c → Up-to-date (seen how w c)
      looked-at how (s , left) c (z , h) = up-to-date (unless (meets (best (client s))) c _ (verdict N (known-in s)) same) (with-it (best (client s)) c _ (verdict N (known-in s)) same)
        where
        same = same-count xs us U all ms (known-in s) z how c h

      -- Whatever the client and the test ask between two looks
      spend-fits : (c : Carried n) (a : Nat) (s : State) → Fits (known-in s) c → Fits (known-in (fst (spend a s))) c
      spend-fits c a s h = Kept.spend-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn keep (look-for N)
          Good (λ _ _ h → h) after-solve after-probe a s h
        where
        Good : Known n → Limits → Set
        Good t _ = Fits (ledger t) c
        one-more : (t : Ledger n) (q : _) → Fits t c → Fits _ c
        one-more t q (z , h) = solved-sound xs t q z , stands-still xs us U all ms t z q c h
        after-solve : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (learn t q) k
        after-solve t k q _ h = subst (λ t → Fits t c) (sym (learns meet number xs N t q)) (one-more (ledger t) (question q) h)
        after-probe : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (keep t q) k
        after-probe t k q _ h = each-answer all-orders xs (λ t → Fits t c) one-more t q h

      record Fine (f : Followed) : Set where
        constructor fine
        field fits : Fits (known-in (fst (reached f))) (carried f)
      open Fine

      onwards-fine : (p : Nat × How) (f : Followed) → Fine f → Fine (onwards p f)
      onwards-fine (a , how) f h = by (spend-more a (reached f)) (spend-fits (carried f) (snd (reached f) + a) (fst (reached f)) (fits h))
        where
        by : (w : State × Nat) → Fits (known-in (fst w)) (carried f) → Fine (seen how w (carried f))
        by (s , left) (z , h) = fine (z , if-met (meets (best (client s))))
          where
          if-met : (m : Bool) → Stands xs us U all ms (known-in s) (choose m (carried f) (looked N (known-in s) how (carried f)))
          if-met true  = h
          if-met false = look-stands xs us U all ms (known-in s) z how (carried f) h

      opened-fits : (t : Known n) → Fits (ledger t) (untouched N) → Fits (known-in (state (Original.opened steps t) start b 0 [])) (untouched N)
      opened-fits t h = Keeps.next-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period (λ t _ → Fits (ledger t) (untouched N)) (λ _ _ h → h)
        steps t (bounds-of which group N t) h

      opened-fine : Fine (opened-with zs b)
      opened-fine = fine (opened-fits (known (with-zeros zs (fresh N)) 0 0) (zeros-sound xs zs e , untouched-stands xs us U all ms (with-zeros zs (fresh N))))

      onwards-date : (p : Nat × How) (f : Followed) → Fine f → Up-to-date (onwards p f)
      onwards-date (a , how) f h = looked-at how (spend-more a (reached f)) (carried f) (spend-fits (carried f) (snd (reached f) + a) (fst (reached f)) (fits h))

      after-date : (ps : List (Nat × How)) (f : Followed) → Fine f → Up-to-date f → Up-to-date (after ps f)
      after-date []       f h u = u
      after-date (p ∷ ps) f h _ = after-date ps (onwards p f) (onwards-fine p f h) (onwards-date p f h)

    -- After one part or more, with any look after each
    after-each-part : (p : Nat × How) (ps : List (Nat × How)) → Up-to-date (after (p ∷ ps) (opened-with zs b))
    after-each-part p ps = after-date ps _ (onwards-fine p (opened-with zs b) opened-fine) (onwards-date p (opened-with zs b) opened-fine)

    -- The looks change nothing for the client.
    same-client : (ps : List (Nat × How)) → reached (after ps (opened-with zs b)) ≡ spend-all (parts ps) (opening zs b , 0)
    same-client ps = by ps (opened-with zs b)
      where
      by : (ps : List (Nat × How)) (f : Followed) → reached (after ps f) ≡ spend-all (parts ps) (reached f)
      by []       f = refl
      by (p ∷ ps) f = by ps (onwards p f)

    -- So the limits are those that CA35S finds with a fresh verdict.
    same-limits : (p : Nat × How) (ps : List (Nat × How)) → Limits-stay which group meet number xs N steps period zs b (p ∷ ps)
    same-limits p ps = as-in (trans (the-limits (after-each-part p ps)) (cong (λ w → limits (fst w)) (same-client (p ∷ ps))))

    -- A number that is carried is the number of the union.
    is-the-union : (t : Ledger n) (c : Carried n) → Fits t c → (how : How) (u : Nat) → number-of (looked N t how c) ≡ just u → size us ≡ u
    is-the-union t c (z , h) how u e = from (verdict N t) refl (trans (sym (same-count xs us U all ms t z how c h)) e)
      where
      from : (v : Verdict n) → verdict N t ≡ v → count-of v ≡ just u → size us ≡ u
      from (number-is w)   f e = trans (verdict-right xs t z us U w f) (cong (λ { (just w) → w ; nothing → u }) e)
      from (uncovered _ _) f ()
      from (lacking _ _)   f ()

------------------------------------------------------------------------
-- CA27F's blocks

module _ (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (b : Nat)
         (us : List (Val j)) (U : Lists (D.Some as) us) where
  private
    module F = Around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    zs = Zeros.proved way as tried

  blocks-same-limits : (p : Nat × How) (ps : List (Nat × How)) → Limits-stay which group joint tuples as (each tuples as) steps period zs b (p ∷ ps)
  blocks-same-limits = F.same-limits as us U zs (zeros-empty way as tried) steps period which group b
