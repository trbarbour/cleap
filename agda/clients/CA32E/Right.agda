{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32E, the theorems.
--
-- * What a way proves to be apart has the number 0. So a zero in the ledger is the answer that a
--   solve would give, and the ledger is one that CA31D's proof covers, for both limits.
-- * After any parts the number is between the best limits, whatever pairs were tried, whatever
--   the hints and weights are, and in whatever rounds.
-- * A pair that was proved to be apart is never paid for.

module CA32E.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller-greatest)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
import CA29D.OfBlocks as D
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question ; pair ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Once using (Has ; NoneLike ; has-still ; has-now ; not-again)
open import CA31E.Resume using (unasked)
open import CA31E.Splits using (sum ; _⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits
open import CA31R.Tight using (Step ; bounds ; one-each)
open import CA32E.Apart
open import CA32E.Ready

private variable
  j n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

pairs-of : Hints n → List (Question n)
pairs-of []             = []
pairs-of ((a , b) ∷ ps) = pair a b ∷ pairs-of ps

------------------------------------------------------------------------
-- 1. For any members: pairs that have the number 0

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Solve meet number xs ns using (solved)

  Empty : Hints n → Set
  Empty []             = ⊤
  Empty ((a , b) ∷ ps) = (number (meet (at xs a) (at xs b)) ≡ 0) × Empty ps

  answered-with : List (Question n) → Ledger n → Ledger n
  answered-with []       t = t
  answered-with (q ∷ qs) t = answered-with qs (solved t q)

  -- The zeros are the answers that the solves would give.
  zeros-are-answers : (zs : Hints n) (t : Ledger n) → Empty zs → with-zeros zs t ≡ answered-with (pairs-of zs) t
  zeros-are-answers []             t _        = refl
  zeros-are-answers ((a , b) ∷ zs) t (e , es) = trans (zeros-are-answers zs (pair-solved t a b 0) es) (cong (λ v → answered-with (pairs-of zs) (pair-solved t a b v)) (sym e))

  AllHave : Ledger n → List (Question n) → Set
  AllHave t []       = ⊤
  AllHave t (p ∷ ps) = Has t p × AllHave t ps

  all-still : (t : Ledger n) (q : Question n) (ps : List (Question n)) → AllHave t ps → AllHave (solved t q) ps
  all-still t q []       h        = tt
  all-still t q (p ∷ ps) (h , hs) = has-still meet number xs ns t q p h , all-still t q ps hs

  private
    still-after : (qs : List (Question n)) (t : Ledger n) (p : Question n) → Has t p → Has (answered-with qs t) p
    still-after []       t p h = h
    still-after (q ∷ qs) t p h = still-after qs (solved t q) p (has-still meet number xs ns t q p h)

    all-answered : (qs : List (Question n)) (t : Ledger n) → AllHave (answered-with qs t) qs
    all-answered []       t = tt
    all-answered (q ∷ qs) t = still-after qs (solved t q) q (has-now meet number xs ns t q) , all-answered qs (solved t q)

  zeros-known : (zs : Hints n) (t : Ledger n) → Empty zs → AllHave (with-zeros zs t) (pairs-of zs)
  zeros-known zs t e = subst (λ t → AllHave t (pairs-of zs)) (sym (zeros-are-answers zs t e)) (all-answered (pairs-of zs) t)

  ----------------------------------------------------------------------
  -- 2. No solve is paid for a pair that is apart, in either order of its members.

  module _ (hs : Hints n) (steps : List Step) (period : Maybe Nat) where
    private
      module P = Prepared meet number xs ns hs steps period

    paid : Nat → P.Client → List (Question n)
    paid = bill (unasked ns) (bounds ns) (asked-with hs ns) (one-each ns) period solved

    NoneOf : List (Question n) → List (Question n) → Set
    NoneOf ps []       = ⊤
    NoneOf ps (q ∷ qs) = NoneLike q ps × NoneOf ps qs

    private
      none-like : (t : Ledger n) (q : Question n) (ps : List (Question n)) → unasked ns t q ≡ true → AllHave t ps → NoneLike q ps
      none-like t q []       u h        = tt
      none-like t q (p ∷ ps) u (h , hs) = not-again meet number xs ns t q p u h , none-like t q ps u hs

      never : (a : Nat) (c : P.Client) (ps : List (Question n)) → AllHave (P.ledger-of c) ps → NoneOf ps (paid a c)
      never a       (P.done _ _)                 ps h = tt
      never zero    (P.waiting _ _ _ _ _ _ _ _)   ps h = tt
      never (suc a) (P.waiting t k e q qs rs u o) ps h = none-like t q ps o h
        , never a (P.onward rs qs (solved t q) k e u) ps (subst (λ t → AllHave t ps)
            (sym (onward-ledger (unasked ns) (bounds ns) (asked-with hs ns) (one-each ns) period solved rs qs (solved t q) k e u)) (all-still t q ps h))

    zeros-never-paid : (zs : Hints n) → Empty zs → (a : Nat) → NoneOf (pairs-of zs) (paid a (P.start zs))
    zeros-never-paid zs e a = never a (P.start zs) (pairs-of zs)
      (subst (λ t → AllHave t (pairs-of zs)) (sym (Keeps.next-keeps (unasked ns) (bounds ns) (asked-with hs ns) (one-each ns) period (λ t _ → t ≡ with-zeros zs (fresh ns)) (λ _ _ p → p)
        (hints-first steps) (with-zeros zs (fresh ns)) (bounds ns (with-zeros zs (fresh ns))) refl)) (zeros-known zs (fresh ns) e))

------------------------------------------------------------------------
-- 3. Around the number, for any members that each show finitely many things

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; fresh-sound ; solved-sound ; two-enclosed)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (limits-meet)

  Inside : Limits → Nat → Set
  Inside k u = (lowest k ≤ u) × (u ≤ highest k)

  module _ {n : Nat} (xs : Family X n) where
    private
      N = each number xs

      all-sound : (qs : List (Question n)) (t : Ledger n) → Sound xs t → Sound xs (answered-with meet number xs N qs t)
      all-sound []       t h = h
      all-sound (q ∷ qs) t h = all-sound qs (Solve.solved meet number xs N t q) (solved-sound xs t q h)

    zeros-sound : (zs : Hints n) → Empty meet number xs N zs → Sound xs (with-zeros zs (fresh N))
    zeros-sound zs e = subst (Sound xs) (sym (zeros-are-answers meet number xs N zs (fresh N) e)) (all-sound (pairs-of zs) (fresh N) (fresh-sound xs))

    module _ (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs N zs) (hs : Hints n) (steps : List Step) (period : Maybe Nat) where
      private
        module P = Prepared meet number xs N hs steps period

        Good : Ledger n → Limits → Set
        Good t k = Sound xs t × Inside k (size us)

        checked : (t : Ledger n) (k : Limits) → Good t k → Good t (narrower k (bounds N t))
        checked t k (h , l , m) = h , larger-least (lowest k) (lowest k′) (size us) l (fst i) , smaller-greatest (highest k) (highest k′) (size us) m (snd i)
          where
          k′ = bounds N t
          i = two-enclosed xs t h (planned t) us U

        open Keeps (unasked N) (bounds N) (asked-with hs N) (one-each N) period Good checked

        t₀ = with-zeros zs (fresh N)

        after : (a : Nat) → Holds (fst (P.resume a (P.start zs)))
        after a = resume-keeps (Solve.solved meet number xs N) (λ t k q _ (h , i) → solved-sound xs t q h , i) a (P.start zs)
          (next-keeps (hints-first steps) t₀ (bounds N t₀) (zeros-sound zs e , two-enclosed xs t₀ (zeros-sound zs e) (planned t₀) us U))

      around : (as : List Nat) → Inside (P.best (fst (P.add-all as (P.start zs , 0)))) (size us)
      around as = subst (λ w → Inside (P.best (fst w)) (size us))
        (sym (parts-don't-matter (unasked N) (bounds N) (asked-with hs N) (one-each N) period (Solve.solved meet number xs N) as (P.start zs))) (snd (after (sum as)))

      known-number : (as : List Nat) → let k = P.best (fst (P.add-all as (P.start zs , 0))) in highest k ≤ lowest k → size us ≡ highest k
      known-number as = limits-meet xs (P.best (fst (P.add-all as (P.start zs , 0)))) us (around as)

------------------------------------------------------------------------
-- 4. CA27F's blocks: the ways of Apart.agda, and any others with a proof

-- Two blocks that show no tuple together
apart-empty : (a b : Block j) → ((v : Val j) → Shows a v → Shows b v → ⊥) → tuples (joint a b) ≡ 0
apart-empty a b h = sym (tuples-right (joint a b) [] ((λ _ ()) , λ v → (λ ()) , λ p → ⊥-elim (let q , r = fst (joint-exact a b v) p in h v q r)))

module _ (way : Way j) (as : Family (Block j) n) (tried : Hints n) where

  zeros : Hints n
  zeros = Zeros.proved way as tried

  zeros-empty : Empty joint tuples as (each tuples as) zeros
  zeros-empty = from tried
    where
    S = each (sight way) as

    empty : (a b : Var n) → apart way (at S a) (at S b) ≡ true → tuples (joint (at as a) (at as b)) ≡ 0
    empty a b e = apart-empty (at as a) (at as b) (right way (at as a) (at as b) (trans (sym (same a b)) e))
      where
      same : (a b : Var n) → apart way (at S a) (at S b) ≡ apart way (sight way (at as a)) (sight way (at as b))
      same a b = trans (cong (λ s → apart way s (at S b)) (at-each (sight way) as a)) (cong (apart way (sight way (at as a))) (at-each (sight way) as b))

    from : (ps : Hints n) → Empty joint tuples as (each tuples as) (Zeros.proved-with way S ps)
    from []             = tt
    from ((a , b) ∷ ps) = by (apart way (at S a) (at S b)) refl
      where
      by : (d : Bool) → apart way (at S a) (at S b) ≡ d → Empty joint tuples as (each tuples as) (choose d ((a , b) ∷ Zeros.proved-with way S ps) (Zeros.proved-with way S ps))
      by true  e = empty a b e , from ps
      by false _ = from ps

  module _ (hs : Hints n) (steps : List Step) (period : Maybe Nat) where

    -- What was proved to be apart is never paid for.
    never-paid : (a : Nat) → NoneOf joint tuples as (each tuples as) hs steps period (pairs-of zeros)
                               (paid joint tuples as (each tuples as) hs steps period a (Prepared.start joint tuples as (each tuples as) hs steps period zeros))
    never-paid = zeros-never-paid joint tuples as (each tuples as) hs steps period zeros zeros-empty

    module _ (us : List (Val j)) (U : Lists (D.Some as) us) (parts : List Nat) where
      private
        module A = Around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
        k = after-parts way tried hs steps period parts as

      union-around : (lowest k ≤ size us) × (size us ≤ highest k)
      union-around = A.around as us U zeros zeros-empty hs steps period parts

      union-known : highest k ≤ lowest k → size us ≡ highest k
      union-known = A.known-number as us U zeros zeros-empty hs steps period parts
