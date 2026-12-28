{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31R, theorems with CA31D's proof about ledgers, for any members that each show finitely
-- many things, and then for CA27F's blocks.
--
-- * After any parts the best limits are around the number, though the plan changes in between.
-- * With the same solves they are within the limits of CA31E's client.
-- * No question is paid twice.
-- * If two families give the same number for each member and each question, their clients are the
--   same after any parts, and both numbers are within the limits. So if the numbers differ, no
--   solve of a pair or a triple ever decides.

module CA31R.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; Means ; tested ; choose ; smaller ; smaller-fits ; smaller-greatest)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
import CA29D.OfBlocks as D
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31D.Right using (no-higher) renaming (module Tight to Two)
open import CA31D.Two using (two-limits)
open import CA31E.Once using (Has ; Alike ; NoneLike ; AllUnlike ; onto ; has-still ; has-now ; not-again)
open import CA31E.Resume using (Round ; rounds ; questions ; meets ; unasked ; module Client)
open import CA31E.Splits using (sum ; _⊒_ ; ⊒-refl ; ⊒-trans)
import CA31E.Resume
import CA31E.Right
import CA31E.Splits as E
open import CA31R.Client
open import CA31R.Splits
open import CA31R.Tight

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-first : (a b : Nat) → a ≤ larger a b
  larger-first a b = fst (narrower-is (from-to a 0) (from-to b 0))

  larger-second : (a b : Nat) → b ≤ larger a b
  larger-second a b = by (a ≤ᵇ b) (tested a b)
    where
    weaker : (b a : Nat) → suc b ≤ a → b ≤ a
    weaker zero    a       _ = tt
    weaker (suc b) zero    ()
    weaker (suc b) (suc a) p = weaker b a p

    by : (d : Bool) → Means a b d → b ≤ choose d b a
    by true  _ = ≤-refl b
    by false p = weaker b a p

  if-true : {a b : Nat} → (a ≤ᵇ b) ≡ true → a ≤ b
  if-true {zero}  {b}     e = tt
  if-true {suc a} {zero}  ()
  if-true {suc a} {suc b} e = if-true {a} {b} e

  -- Narrower with narrower gives narrower.
  narrower-both : (k k′ m m′ : Limits) → k ⊒ k′ → m ⊒ m′ → narrower k m ⊒ narrower k′ m′
  narrower-both (from-to l h) (from-to l′ h′) (from-to e g) (from-to e′ g′) (p , q) (r , s) =
      larger-least l e (larger l′ e′) (≤-trans l l′ (larger l′ e′) p (larger-first l′ e′)) (≤-trans e e′ (larger l′ e′) r (larger-second l′ e′))
    , smaller-greatest h g w (≤-trans w h′ h (fst both) q) (≤-trans w g′ g (snd both) s)
    where
    w = smaller h′ g′
    both = smaller-fits h′ g′ w (≤-refl w)

-- CA31D's limits are within CA30R's.
within-CA30R : {n : Nat} (ns : Family Nat n) (t : Ledger n) → limits ns t ⊒ bounds ns t
within-CA30R ns t = ≤-refl (lowest (limits ns t)) , no-higher ns t (planned t)

------------------------------------------------------------------------
-- 1. Side by side with CA31E's client, for any members and numbers

module Beside {X : Set} {n : Nat} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (period : Maybe Nat) where

  open Solve meet number xs ns using (solved)
  private
    module Old = Client meet number xs ns (unasked ns) period
    module New = Tight meet number xs ns three-first period

  before : List Round → List Step
  before []       = []
  before (r ∷ rs) = as-before r ∷ before rs

  -- Both wait with the same question and the same ledger.
  InStep : Old.Client → New.Client → Set
  InStep (Old.done _ _)                    _                                         = ⊥
  InStep (Old.waiting _ _ _ _ _ _ _ _)     (Clients.done _ _)                        = ⊥
  InStep (Old.waiting t k d q qs rs _ _) (Clients.waiting t′ k′ d′ q′ qs′ rs′ _ _) =
    (t ≡ t′) × ((k ⊒ k′) × ((d ≡ d′) × ((q ≡ q′) × ((qs ≡ qs′) × (before rs ≡ rs′)))))

  Over : Old.Client → New.Client → Set
  Over (Old.done _ k)                c = k ⊒ New.best c
  Over (Old.waiting _ _ _ _ _ _ _ _) c = ⊥

  -- Or the new one knows the number.
  Beside : Old.Client → New.Client → Set
  Beside c c′ = InStep c c′ ⊎ (Over c c′ ⊎ (meets (New.best c′) ≡ true))

  private
    module Keep (k : Limits) = Keeps (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period (λ _ k′ → k ⊒ k′)
                                 (λ t k′ p → ⊒-trans k k′ (narrower k′ (bounds ns t)) p (narrower-is k′ (bounds ns t)))

    checkpoint : (t : Ledger n) (k k′ : Limits) → k ⊒ k′ → narrower k (limits ns t) ⊒ narrower k′ (bounds ns t)
    checkpoint t k k′ p = narrower-both k k′ (limits ns t) (bounds ns t) p (within-CA30R ns t)

    mutual

      next-beside : (rs : List Round) (t : Ledger n) (k k′ : Limits) → k ⊒ k′ → (b b′ : Bool) (u : meets k ≡ b) (u′ : meets k′ ≡ b′) →
                    Beside (Old.next-if rs t k b u) (New.next-if (before rs) t k′ b′ u′)
      next-beside rs       t k k′ p true  b′    u u′ = inr (inl (Keep.next-if-keeps k (before rs) t k′ b′ u′ p))
      next-beside rs       t k k′ p false true  u u′ = inr (inr u′)
      next-beside []       t k k′ p false false u u′ = inr (inl (Keep.next-if-keeps k [] t k′ false u′ p))
      next-beside (r ∷ rs) t k k′ p false false u u′ = go-beside rs (questions ns r t) t k k′ p period u u′

      go-beside : (rs : List Round) (qs : List (Question n)) (t : Ledger n) (k k′ : Limits) → k ⊒ k′ → (d : Maybe Nat) (u : meets k ≡ false) (u′ : meets k′ ≡ false) →
                  Beside (Old.go rs qs t k d u) (New.go (before rs) t k′ d u′ (New.search t qs))
      go-beside rs []       t k k′ p d u u′ = next-beside rs t (narrower k (limits ns t)) (narrower k′ (bounds ns t)) (checkpoint t k k′ p) _ _ refl refl
      go-beside rs (q ∷ qs) t k k′ p d u u′ = go-if-beside rs q qs t k k′ p d u u′ (unasked ns t q) refl

      go-if-beside : (rs : List Round) (q : Question n) (qs : List (Question n)) (t : Ledger n) (k k′ : Limits) → k ⊒ k′ → (d : Maybe Nat) (u : meets k ≡ false) (u′ : meets k′ ≡ false) →
                     (b : Bool) (o : unasked ns t q ≡ b) → Beside (Old.go-if rs q qs t k d u b o) (New.go (before rs) t k′ d u′ (New.search-if t q qs b o))
      go-if-beside rs q qs t k k′ p d u u′ true  o = inl (refl , p , refl , refl , refl , refl)
      go-if-beside rs q qs t k k′ p d u u′ false o = go-beside rs qs t k k′ p d u u′

    check-beside : (rs : List Round) (qs : List (Question n)) (t : Ledger n) (k k′ : Limits) → k ⊒ k′ → (b b′ : Bool) (u : meets k ≡ b) (u′ : meets k′ ≡ b′) →
                   Beside (Old.check-if rs qs t k b u) (New.check-if (before rs) qs t k′ b′ u′)
    check-beside rs qs t k k′ p true  b′    u u′ = inr (inl (Keep.check-keeps k (before rs) qs t k′ b′ u′ p))
    check-beside rs qs t k k′ p false true  u u′ = inr (inr u′)
    check-beside rs qs t k k′ p false false u u′ = go-beside rs qs t k k′ p period u u′

    onward-beside : (rs : List Round) (qs : List (Question n)) (t : Ledger n) (k k′ : Limits) → k ⊒ k′ → (d : Maybe Nat) (u : meets k ≡ false) (u′ : meets k′ ≡ false) →
                    Beside (Old.onward rs qs t k d u) (New.onward (before rs) qs t k′ d u′)
    onward-beside rs qs t k k′ p nothing        u u′ = go-beside rs qs t k k′ p nothing u u′
    onward-beside rs qs t k k′ p (just (suc d)) u u′ = go-beside rs qs t k k′ p (just d) u u′
    onward-beside rs qs t k k′ p (just zero)    u u′ = check-beside rs qs t (narrower k (limits ns t)) (narrower k′ (bounds ns t)) (checkpoint t k k′ p) _ _ refl refl

    new-nested : (a : Nat) (c : New.Client) → New.best c ⊒ New.best (fst (New.resume a c))
    new-nested = nested (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period solved

    -- What is over stays so, and a known number too.
    settled : (a : Nat) (c : Old.Client) (c′ : New.Client) → Over c c′ ⊎ (meets (New.best c′) ≡ true) →
              Beside (fst (Old.resume a c)) (fst (New.resume a c′))
    settled a (Old.done t k)                c′ (inl p) = inr (inl (⊒-trans k (New.best c′) (New.best (fst (New.resume a c′))) p (new-nested a c′)))
    settled a (Old.waiting _ _ _ _ _ _ _ _) c′ (inl ())
    settled a c                             c′ (inr m) = inr (inr (subst (λ w → meets (New.best (fst w)) ≡ true)
      (sym (done-if-known (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period solved c′ m a)) m))

  opened-beside : Beside Old.opened New.start
  opened-beside = next-beside rounds (fresh ns) (limits ns (fresh ns)) (bounds ns (fresh ns)) (within-CA30R ns (fresh ns)) _ _ refl refl

  stays-beside : (a : Nat) (c : Old.Client) (c′ : New.Client) → Beside c c′ → Beside (fst (Old.resume a c)) (fst (New.resume a c′))
  stays-beside a       c                                c′                                         (inr r) = settled a c c′ r
  stays-beside a       (Old.done _ _)                   c′                                         (inl ())
  stays-beside a       (Old.waiting _ _ _ _ _ _ _ _)    (Clients.done _ _)                         (inl ())
  stays-beside zero    (Old.waiting _ _ _ _ _ _ _ _)    (Clients.waiting _ _ _ _ _ _ _ _)          (inl r) = inl r
  stays-beside (suc a) (Old.waiting t k d q qs rs u o) (Clients.waiting .t k′ .d .q .qs ._ u′ o′) (inl (refl , p , refl , refl , refl , refl)) =
    stays-beside a (Old.onward rs qs (solved t q) k d u) (New.onward (before rs) qs (solved t q) k′ d u′) (onward-beside rs qs (solved t q) k k′ p d u u′)

  -- With the same solves. If the new client knows the number, that lies within the old limits.
  within-old : (a : Nat) (u : Nat) → let k = Old.best (fst (Old.resume a Old.opened)) ; k′ = New.best (fst (New.resume a New.start)) in
               (lowest k ≤ u) × (u ≤ highest k) → (lowest k′ ≤ u) × (u ≤ highest k′) → k ⊒ k′
  within-old a u (l , h) (l′ , h′) = by (fst (Old.resume a Old.opened)) (fst (New.resume a New.start)) (stays-beside a Old.opened New.start opened-beside) l h l′ h′
    where
    by : (c : Old.Client) (c′ : New.Client) → Beside c c′ → lowest (Old.best c) ≤ u → u ≤ highest (Old.best c) → lowest (New.best c′) ≤ u → u ≤ highest (New.best c′) →
         Old.best c ⊒ New.best c′
    by (Old.done _ _)                (Clients.done _ _)                (inl ())
    by (Old.done _ _)                (Clients.waiting _ _ _ _ _ _ _ _) (inl ())
    by (Old.waiting _ _ _ _ _ _ _ _) (Clients.done _ _)                (inl ())
    by (Old.waiting _ _ _ _ _ _ _ _) (Clients.waiting _ _ _ _ _ _ _ _) (inl (_ , p , _)) l h l′ h′ = p
    by (Old.done _ _)                c′ (inr (inl p)) l h l′ h′ = p
    by (Old.waiting _ _ _ _ _ _ _ _) c′ (inr (inl ()))
    by c c′ (inr (inr m)) l h l′ h′ = ≤-trans (lowest k) u (lowest k′) l (≤-trans u (highest k′) (lowest k′) h′ (if-true {highest k′} {lowest k′} m))
                                    , ≤-trans (highest k′) (lowest k′) (highest k) (if-true {highest k′} {lowest k′} m) (≤-trans (lowest k′) u (highest k) l′ h)
      where
      k  = Old.best c
      k′ = New.best c′

------------------------------------------------------------------------
-- 2. No question is paid twice, in any order of its members, whatever the rounds are.

module Paid {X : Set} {n : Nat} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where

  open Solve meet number xs ns using (solved)
  private
    module New = Tight meet number xs ns steps period

  AllHave : Ledger n → List (Question n) → Set
  AllHave t []       = ⊤
  AllHave t (p ∷ ps) = Has t p × AllHave t ps

  private
    all-still : (t : Ledger n) (q : Question n) (ps : List (Question n)) → AllHave t ps → AllHave (solved t q) ps
    all-still t q []       h        = tt
    all-still t q (p ∷ ps) (h , hs) = has-still meet number xs ns t q p h , all-still t q ps hs

    none-like : (t : Ledger n) (q : Question n) (ps : List (Question n)) → unasked ns t q ≡ true → AllHave t ps → NoneLike q ps
    none-like t q []       u h        = tt
    none-like t q (p ∷ ps) u (h , hs) = not-again meet number xs ns t q p u h , none-like t q ps u hs

  paid : Nat → New.Client → List (Question n)
  paid = bill (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period solved

  once-more : (a : Nat) (c : New.Client) (ps : List (Question n)) → AllHave (New.ledger-of c) ps → AllUnlike ps → AllUnlike (onto (paid a c) ps)
  once-more a       (Clients.done _ _)                  ps h d = d
  once-more zero    (Clients.waiting _ _ _ _ _ _ _ _)   ps h d = d
  once-more (suc a) (Clients.waiting t k e q qs rs u o) ps h d = once-more a (New.onward rs qs (solved t q) k e u) (q ∷ ps)
    (subst (λ t → AllHave t (q ∷ ps)) (sym (onward-ledger (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period solved rs qs (solved t q) k e u))
      (has-now meet number xs ns t q , all-still t q ps h)) (none-like t q ps o h , d)

  paid-once : (a : Nat) → AllUnlike (onto (paid a New.start) [])
  paid-once a = once-more a New.start [] tt tt

------------------------------------------------------------------------
-- 3. Around the number

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; fresh-sound ; solved-sound ; two-enclosed)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (limits-meet)

  Inside : Limits → Nat → Set
  Inside k u = (lowest k ≤ u) × (u ≤ highest k)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (steps : List Step) (period : Maybe Nat) where
    private
      N = each number xs
      module T = Tight meet number xs N steps period

      Good : Ledger n → Limits → Set
      Good t k = Sound xs t × Inside k (size us)

      checked : (t : Ledger n) (k : Limits) → Good t k → Good t (narrower k (bounds N t))
      checked t k (h , l , m) = h , larger-least (lowest k) (lowest k′) (size us) l (fst e) , smaller-greatest (highest k) (highest k′) (size us) m (snd e)
        where
        k′ = bounds N t
        e = two-enclosed xs t h (planned t) us U

      open Keeps (unasked N) (bounds N) (asked-in N) (one-each N) period Good checked

      after : (a : Nat) → Holds (fst (T.resume a T.start))
      after a = resume-keeps (Solve.solved meet number xs N) (λ t k q _ (h , e) → solved-sound xs t q h , e) a T.start
        (next-keeps steps (fresh N) (bounds N (fresh N)) (fresh-sound xs , two-enclosed xs (fresh N) (fresh-sound xs) (planned (fresh N)) us U))

    around-total : (a : Nat) → Inside (T.best (fst (T.resume a T.start))) (size us)
    around-total a = snd (after a)

    around-now : (a : Nat) → Inside (T.now (fst (T.resume a T.start))) (size us)
    around-now a = snd (checked (T.ledger-of c) (T.best c) (after a))
      where
      c = fst (T.resume a T.start)

    in-parts : (as : List Nat) → T.add-all as (T.start , 0) ≡ T.resume (sum as) T.start
    in-parts as = parts-don't-matter (unasked N) (bounds N) (asked-in N) (one-each N) period (Solve.solved meet number xs N) as T.start

    around : (as : List Nat) → Inside (Opened.after-parts meet number steps period as xs) (size us)
    around as = subst (λ w → Inside (T.best (fst w)) (size us)) (sym (in-parts as)) (around-total (sum as))

    known-number : (as : List Nat) → let k = Opened.after-parts meet number steps period as xs in highest k ≤ lowest k → size us ≡ highest k
    known-number as = limits-meet xs (Opened.after-parts meet number steps period as xs) us (around as)

  -- The limits of CA31E's client contain those of the new one with CA30R's three rounds first, after the same parts.
  within-CA31E : {n : Nat} (xs : Family X n) (us : List A) → Listing d (Some xs) us → (period : Maybe Nat) (as : List Nat) →
                 CA31E.Resume.Opened.after-parts meet number period as xs ⊒ Opened.after-parts meet number three-first period as xs
  within-CA31E {n} xs us U period as = subst (λ w → Old.best (fst w) ⊒ Opened.after-parts meet number three-first period as xs) (sym old-parts)
    (subst (λ w → Old.best (fst (Old.resume (sum as) Old.opened)) ⊒ New.best (fst w)) (sym (in-parts xs us U three-first period as))
      (Beside.within-old meet number xs N period (sum as) (size us) old-around (around-total xs us U three-first period (sum as))))
    where
    N = each number xs
    module Old = Client meet number xs N (unasked N) period
    module New = Tight meet number xs N three-first period
    module F = CA31E.Right.Around d Shows listed meet meet-exact number number-right

    old-parts : Old.add-all as (Old.opened , 0) ≡ Old.resume (sum as) Old.opened
    old-parts = E.parts-don't-matter meet number xs N (unasked N) period as Old.opened

    old-around : Inside (Old.best (fst (Old.resume (sum as) Old.opened))) (size us)
    old-around = subst (λ w → Inside (Old.best (fst w)) (size us)) old-parts (F.around xs us U (unasked N) period as)

  ----------------------------------------------------------------------
  -- 4. What pairs and triples can't decide

  -- The number that a question gets as its answer
  answer : {n : Nat} → Family X n → Question n → Nat
  answer xs (pair a b)     = number (meet (at xs a) (at xs b))
  answer xs (triple a b c) = number (meet (meet (at xs a) (at xs b)) (at xs c))

  module _ {n : Nat} (xs ys : Family X n) (singles : each number ys ≡ each number xs) (same : (q : Question n) → answer xs q ≡ answer ys q)
           (steps : List Step) (period : Maybe Nat) where
    private
      solved-same : (ns : Family Nat n) (t : Ledger n) (q : Question n) → Solve.solved meet number xs ns t q ≡ Solve.solved meet number ys ns t q
      solved-same ns t q@(pair a b)     = cong (pair-solved t a b) (same q)
      solved-same ns t q@(triple a b c) = cong (triple-solved t a b c) (same q)

    -- After any parts the two clients have the same limits.
    same-limits : (as : List Nat) → Opened.after-parts meet number steps period as xs ≡ Opened.after-parts meet number steps period as ys
    same-limits as = trans (from-family N xs) (trans (cong (λ w → best (fst w)) (same-answers (unasked N) (bounds N) (asked-in N) (one-each N) period
        (Solve.solved meet number xs N) (Solve.solved meet number ys N) (solved-same N) (sum as) (start xs)))
      (trans (sym (from-family N ys)) (cong (λ ns → limits-of ns ys) (sym singles))))
      where
      N = each number xs
      open Clients {Ledger n} Step (unasked N) using (best)

      start : (zs : Family X n) → Tight.Client meet number zs N steps period
      start zs = Tight.start meet number zs N steps period

      limits-of : (ns : Family Nat n) → Family X n → Limits
      limits-of ns zs = Tight.best meet number zs ns steps period (fst (Tight.add-all meet number zs ns steps period as (Tight.start meet number zs ns steps period , 0)))

      from-family : (ns : Family Nat n) (zs : Family X n) → limits-of ns zs ≡ Tight.best meet number zs ns steps period (fst (Tight.resume meet number zs ns steps period (sum as) (Tight.start meet number zs ns steps period)))
      from-family ns zs = cong (λ w → Tight.best meet number zs ns steps period (fst w))
        (parts-don't-matter (unasked ns) (bounds ns) (asked-in ns) (one-each ns) period (Solve.solved meet number zs ns) as (Tight.start meet number zs ns steps period))

    -- Nor does it help to ask in another way: any questions in any order give the same ledger.
    all-solved : Family X n → List (Question n) → Ledger n → Ledger n
    all-solved zs = answers (unasked (each number xs)) (bounds (each number xs)) (asked-in (each number xs)) (one-each (each number xs)) nothing (Solve.solved meet number zs (each number xs))

    same-ledger : (qs : List (Question n)) (t : Ledger n) → all-solved xs qs t ≡ all-solved ys qs t
    same-ledger []       t = refl
    same-ledger (q ∷ qs) t = trans (same-ledger qs (Solve.solved meet number xs (each number xs) t q)) (cong (all-solved ys qs) (solved-same (each number xs) t q))

    -- So no rule that reads the ledger gives the number for both.
    no-rule : (u v : Nat) → (u ≡ v → ⊥) → (rule : Ledger n → Nat) (qs : List (Question n)) →
              rule (all-solved xs qs (fresh (each number xs))) ≡ u → rule (all-solved ys qs (fresh (each number xs))) ≡ v → ⊥
    no-rule u v apart rule qs e f = apart (trans (sym e) (trans (cong rule (same-ledger qs (fresh (each number xs)))) f))

    module _ (us vs : List A) (U : Listing d (Some xs) us) (V : Listing d (Some ys) vs) (as : List Nat) where

      both-inside : let k = Opened.after-parts meet number steps period as xs in Inside k (size us) × Inside k (size vs)
      both-inside = around xs us U steps period as , subst (λ k → Inside k (size vs)) (sym (same-limits as)) (around ys vs V steps period as)

      -- So with two numbers the limits never meet.
      never-decided : (size us ≡ size vs → ⊥) → let k = Opened.after-parts meet number steps period as xs in highest k ≤ lowest k → ⊥
      never-decided apart m = apart (trans (known-number xs us U steps period as m)
        (trans (cong highest (same-limits as)) (sym (known-number ys vs V steps period as (subst (λ k → highest k ≤ lowest k) (same-limits as) m)))))

------------------------------------------------------------------------
-- 5. CA27F's blocks

module OfBlocks {j : Nat} = Around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) (period : Maybe Nat) (parts : List Nat) where

  module _ (steps : List Step) where

    union-around : (lowest (Blocks.after-parts steps period parts as) ≤ size us) × (size us ≤ highest (Blocks.after-parts steps period parts as))
    union-around = OfBlocks.around as us U steps period parts

    union-known : highest (Blocks.after-parts steps period parts as) ≤ lowest (Blocks.after-parts steps period parts as) → size us ≡ highest (Blocks.after-parts steps period parts as)
    union-known = OfBlocks.known-number as us U steps period parts

  union-within-CA31E : CA31E.Resume.Blocks.after-parts period parts as ⊒ Blocks.after-parts three-first period parts as
  union-within-CA31E = OfBlocks.within-CA31E as us U period parts
