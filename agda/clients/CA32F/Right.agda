{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32F, the theorems, for any members that each show finitely many things, and then for
-- CA27F's blocks.
--
-- * A sweep doesn't touch the solved triples. So a ledger that CA31D's proof covers stays one:
--   after any sweep no solved triple is too low, and the pairs are right by CA31F.
-- * After any parts the number is between the best limits, for every rule, rounds and checkpoints.
-- * No question is paid twice, and none that a sweep has answered. "Known" says that the two
--   limits of a pair are equal, as in CA31E. A sweep moves them, and they stay equal because the
--   ledger is right.
-- * How the solves are divided doesn't matter, and the best limits only get narrower. Both are
--   CA31R's theorems, which hold for any way to answer.
-- * Without a sweep this is CA31R's client.

module CA32F.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller-greatest)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Once using (Closed ; Has ; NoneLike ; AllUnlike ; onto ; has-still ; has-now ; not-again)
open import CA31E.Resume using (unasked ; is-third)
open import CA31E.Splits using (sum ; _⊒_)
open import CA31F.Right using (passed-on-keeps ; module Sweeps ; narrows ; module Kept)
open import CA31F.Sweep using (Rule ; no-sweep ; swept ; passed-on ; module Swept)
open import CA31R.Client using (narrower)
open import CA31R.Splits
import CA31R.Tight as T
open import CA31R.Tight using (Step ; bounds ; asked-in ; one-each)
open import CA32F.Sweeping

private variable
  n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    () _
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

-- A sweep moves the two limits of pairs, and nothing else.
same-triples : (ns : Family Nat n) (rule : Rule) (a b : Var n) (t : Ledger n) (i j : Var n) → thirds (look (swept rule ns a b t) i j) ≡ thirds (look t i j)
same-triples {n} ns rule a b t = Sweeps.swept-keeps ns Same (λ x y t _ → passed-on-keeps (λ i j c → thirds c ≡ thirds₀ i j) x y (λ _ _ _ _ e → e) (λ _ _ _ _ e → e) (λ _ _ _ _ e → e) (λ _ _ _ _ e → e) t)
    rule a b t (λ _ _ → refl)
  where
  thirds₀ : Var n → Var n → List (Var n × Nat)
  thirds₀ i j = thirds (look t i j)
  Same : Ledger n → Set
  Same t′ = (i j : Var n) → thirds (look t′ i j) ≡ thirds₀ i j

------------------------------------------------------------------------
-- 1. Without a sweep, for any members and numbers

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where

  private
    module S = Sweeping meet number xs ns no-sweep steps period
    module Old = T.Tight meet number xs ns steps period

    same-answer : (t : Ledger n) (q : Question n) → Swept.answered meet number xs ns no-sweep t q ≡ Solve.solved meet number xs ns t q
    same-answer t (pair _ _)     = refl
    same-answer t (triple _ _ _) = refl

  same-as-CA31R : (as : List Nat) → S.add-all as (S.start , 0) ≡ Old.add-all as (Old.start , 0)
  same-as-CA31R as = trans (parts-don't-matter (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period (Swept.answered meet number xs ns no-sweep) as S.start)
    (trans (same-answers (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period (Swept.answered meet number xs ns no-sweep) (Solve.solved meet number xs ns) same-answer (sum as) S.start)
      (sym (parts-don't-matter (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period (Solve.solved meet number xs ns) as Old.start)))

------------------------------------------------------------------------
-- 2. The whole client, for any members and numbers

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (rule : Rule) (steps : List Step) (period : Maybe Nat) where

  private
    module S = Sweeping meet number xs ns rule steps period

  -- The ledger, the best limits, the solves until the next checkpoint, the question and the rest are the same.
  any-division : (as bs : List Nat) → sum as ≡ sum bs → S.add-all as (S.start , 0) ≡ S.add-all bs (S.start , 0)
  any-division as bs = same-total (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period (Swept.answered meet number xs ns rule) as bs S.start

  ever-narrower : (a : Nat) (c : S.Client) → S.best c ⊒ S.best (fst (S.resume a c))
  ever-narrower = nested (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period (Swept.answered meet number xs ns rule)

------------------------------------------------------------------------
-- 3. For members that show finitely many things

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; Above ; fresh-sound ; solved-sound ; two-enclosed)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (Right ; limits-meet)
  open Kept d Shows listed meet meet-exact number number-right using (swept-right)

  Inside : Limits → Nat → Set
  Inside k u = (lowest k ≤ u) × (u ≤ highest k)

  module _ {n : Nat} (xs : Family X n) (rule : Rule) where
    private
      N = each number xs

    open Swept meet number xs N rule using (answered)
    open Solve meet number xs N using (solved)

    -- CA31D's condition, that no solved triple is below its number, survives each sweep.
    sweep-sound : (a b : Var n) (t : Ledger n) → Sound xs t → Sound xs (swept rule N a b t)
    sweep-sound a b t (r , h) = swept-right xs rule a b t r , λ i j → subst (Above xs i j) (sym (same-triples N rule a b t i j)) (h i j)

    answered-sound : (t : Ledger n) (q : Question n) → Sound xs t → Sound xs (answered t q)
    answered-sound t (pair a b)     h = sweep-sound a b (solved t (pair a b)) (solved-sound xs t (pair a b) h)
    answered-sound t (triple a b c) h = solved-sound xs t (triple a b c) h

    ------------------------------------------------------------------
    -- What is known stays known.

    private
      closed-still : (a b : Var n) (t : Ledger n) → Sound xs t → (i j : Var n) → Closed (look t i j) → Closed (look (swept rule N a b t) i j)
      closed-still a b t (r , _) i j e = both-ways (low c′) (high c′) (≤-trans (low c′) v (high c′) (fst (r′ i j)) (fst (snd (r′ i j))))
          (≤-trans (high c′) (high c) (low c′) (snd (narrows N rule a b t i j)) (subst (_≤ low c′) e (fst (narrows N rule a b t i j))))
        where
        c  = look t i j
        c′ = look (swept rule N a b t) i j
        r′ = swept-right xs rule a b t r
        v  = number (meet (at xs i) (at xs j))

      sweep-still : (a b : Var n) (t : Ledger n) → Sound xs t → (p : Question n) → Has t p → Has (swept rule N a b t) p
      sweep-still a b t s (pair i j)     (e , e′) = closed-still a b t s i j e , closed-still a b t s j i e′
      sweep-still a b t s (triple i j k) e        = subst (λ ts → is-third i ts ≡ true) (sym (same-triples N rule a b t j k)) e

    still-known : (t : Ledger n) (q p : Question n) → Sound xs t → Has t p → Has (answered t q) p
    still-known t (pair a b)     p s h = sweep-still a b (solved t (pair a b)) (solved-sound xs t (pair a b) s) p (has-still meet number xs N t (pair a b) p h)
    still-known t (triple a b c) p s h = has-still meet number xs N t (triple a b c) p h

    now-known : (t : Ledger n) (q : Question n) → Sound xs t → Has (answered t q) q
    now-known t (pair a b)     s = sweep-still a b (solved t (pair a b)) (solved-sound xs t (pair a b) s) (pair a b) (has-now meet number xs N t (pair a b))
    now-known t (triple a b c) s = has-now meet number xs N t (triple a b c)

    AllHave : Ledger n → List (Question n) → Set
    AllHave t []       = ⊤
    AllHave t (p ∷ ps) = Has t p × AllHave t ps

    NoneOf : List (Question n) → List (Question n) → Set
    NoneOf ps []       = ⊤
    NoneOf ps (q ∷ qs) = NoneLike q ps × NoneOf ps qs

    private
      all-still : (t : Ledger n) (q : Question n) (ps : List (Question n)) → Sound xs t → AllHave t ps → AllHave (answered t q) ps
      all-still t q []       s h        = tt
      all-still t q (p ∷ ps) s (h , hs) = still-known t q p s h , all-still t q ps s hs

      none-like : (t : Ledger n) (q : Question n) (ps : List (Question n)) → unasked N t q ≡ true → AllHave t ps → NoneLike q ps
      none-like t q []       u h        = tt
      none-like t q (p ∷ ps) u (h , hs) = not-again meet number xs N t q p u h , none-like t q ps u hs

    module _ (steps : List Step) (period : Maybe Nat) where
      private
        module S = Sweeping meet number xs N rule steps period

        ledger-after : (rs : List Step) (qs : List (Question n)) (t : Ledger n) (k : Limits) (e : Maybe Nat) (u : _) → S.ledger-of (S.onward rs qs t k e u) ≡ t
        ledger-after = onward-ledger (unasked N) (bounds N) (asked-in N) (one-each N) period answered

        -- The ledger of the client after the next solve
        carried : (P : Ledger n → Set) (rs : List Step) (qs : List (Question n)) (t : Ledger n) (k : Limits) (e : Maybe Nat) (u : _) → P t → P (S.ledger-of (S.onward rs qs t k e u))
        carried P rs qs t k e u = subst P (sym (ledger-after rs qs t k e u))

      paid : Nat → S.Client → List (Question n)
      paid = bill (unasked N) (bounds N) (asked-in N) (one-each N) period answered

      once-more : (a : Nat) (c : S.Client) (ps : List (Question n)) → Sound xs (S.ledger-of c) → AllHave (S.ledger-of c) ps → AllUnlike ps → AllUnlike (onto (paid a c) ps)
      once-more a       (S.done _ _)                  ps s h u = u
      once-more zero    (S.waiting _ _ _ _ _ _ _ _)   ps s h u = u
      once-more (suc a) (S.waiting t k e q qs rs m o) ps s h u = once-more a (S.onward rs qs (answered t q) k e m) (q ∷ ps)
        (carried (Sound xs) rs qs (answered t q) k e m (answered-sound t q s))
        (carried (λ t → AllHave t (q ∷ ps)) rs qs (answered t q) k e m (now-known t q s , all-still t q ps s h)) (none-like t q ps o h , u)

      -- Whatever is known to a client, by a solve or by a sweep, is never paid for later.
      known-never-paid : (a : Nat) (c : S.Client) (ps : List (Question n)) → Sound xs (S.ledger-of c) → AllHave (S.ledger-of c) ps → NoneOf ps (paid a c)
      known-never-paid a       (S.done _ _)                  ps s h = tt
      known-never-paid zero    (S.waiting _ _ _ _ _ _ _ _)   ps s h = tt
      known-never-paid (suc a) (S.waiting t k e q qs rs m o) ps s h = none-like t q ps o h
        , known-never-paid a (S.onward rs qs (answered t q) k e m) ps (carried (Sound xs) rs qs (answered t q) k e m (answered-sound t q s))
            (carried (λ t → AllHave t ps) rs qs (answered t q) k e m (all-still t q ps s h))

      opened-sound : Sound xs (S.ledger-of S.start)
      opened-sound = Keeps.next-keeps (unasked N) (bounds N) (asked-in N) (one-each N) period (λ t _ → Sound xs t) (λ _ _ p → p) steps (fresh N) (bounds N (fresh N)) (fresh-sound xs)

      paid-once : (a : Nat) → AllUnlike (onto (paid a S.start) [])
      paid-once a = once-more a S.start [] opened-sound tt tt

      ----------------------------------------------------------------
      -- Around the number

      module _ (us : List A) (U : Listing d (Some xs) us) where
        private
          Good : Ledger n → Limits → Set
          Good t k = Sound xs t × Inside k (size us)

          checked : (t : Ledger n) (k : Limits) → Good t k → Good t (narrower k (bounds N t))
          checked t k (h , l , m) = h , larger-least (lowest k) (lowest k′) (size us) l (fst e) , smaller-greatest (highest k) (highest k′) (size us) m (snd e)
            where
            k′ = bounds N t
            e = two-enclosed xs t h (planned t) us U

          open Keeps (unasked N) (bounds N) (asked-in N) (one-each N) period Good checked

          after : (a : Nat) → Holds (fst (S.resume a S.start))
          after a = resume-keeps answered (λ t k q _ (h , e) → answered-sound t q h , e) a S.start
            (next-keeps steps (fresh N) (bounds N (fresh N)) (fresh-sound xs , two-enclosed xs (fresh N) (fresh-sound xs) (planned (fresh N)) us U))

        -- Each client on the way has a sound ledger. So `known-never-paid` holds for it.
        on-the-way : (a : Nat) → Sound xs (S.ledger-of (fst (S.resume a S.start)))
        on-the-way a = fst (after a)

        around : (as : List Nat) → Inside (Opened.after-parts meet number rule steps period as xs) (size us)
        around as = subst (λ w → Inside (S.best (fst w)) (size us)) (sym (parts-don't-matter (unasked N) (bounds N) (asked-in N) (one-each N) period answered as S.start)) (snd (after (sum as)))

        known-number : (as : List Nat) → let k = Opened.after-parts meet number rule steps period as xs in highest k ≤ lowest k → size us ≡ highest k
        known-number as = limits-meet xs (Opened.after-parts meet number rule steps period as xs) us (around as)

------------------------------------------------------------------------
-- 4. CA27F's blocks

module OfBlocks {j : Nat} = Around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) (rule : Rule) (steps : List Step) (period : Maybe Nat) (parts : List Nat) where

  union-around : (lowest (Blocks.after-parts rule steps period parts as) ≤ size us) × (size us ≤ highest (Blocks.after-parts rule steps period parts as))
  union-around = OfBlocks.around as rule steps period us U parts

  union-known : highest (Blocks.after-parts rule steps period parts as) ≤ lowest (Blocks.after-parts rule steps period parts as) → size us ≡ highest (Blocks.after-parts rule steps period parts as)
  union-known = OfBlocks.known-number as rule steps period us U parts
