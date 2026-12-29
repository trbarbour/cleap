{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33F, the theorems. They hold for every choice of earlier members, every number of triples
-- between two looks, every way to see that pairs are apart, all rounds and any parts.
--
-- * When nothing is promised beyond the discount that counts, then with these answers, and
--   whatever the others are, the choice gives no larger discount. So nothing is lost by dropping them.
-- * The number is between the best limits.
-- * No question is paid twice, and none for a pair that was proved to be apart.
-- * It doesn't matter how the solves are divided, and more of them only narrow the limits.
-- * With the same solves this client is never behind CA31R's.

module CA33F.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; reflexive ; +-mono ; +-comm ; +-assoc ; +-zero ; _≤ᵇ_ ; choose ; smaller-greatest ; difference-least ; difference-covers ; restores)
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
open import CA31D.Two using (Near)
open import CA31E.Once using (Has ; Alike ; NoneLike ; AllUnlike ; onto ; has-now ; not-again)
open import CA31E.Resume using (unasked ; answered ; meets)
open import CA31E.Splits using (sum ; _⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client
open import CA31R.Splits
open import CA31R.Tight using (Step ; bounds ; asked-in ; one-each ; module Tight)
open import CA32D.Many using (Choice ; Shared ; kept ; lows ; with-all ; overlaps ; gain)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (pairs-of ; Empty ; AllHave ; all-still ; zeros-known ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32R.Behind
open import CA32R.Combined using (many-bounds)
open import CA32R.Right using (closer ; NoneOf)
open import CA33F.Plain
open import CA33F.Tail

private variable
  j n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

------------------------------------------------------------------------
-- 1. Nothing is lost.

private
  -- What a triple has by the answer, and not by what was certain
  above : Shared n → Both n → Nat
  above answer p = answer (later p) (sooner p) - certainly p

-- What is still promised after the answers for these
after-answers : Shared n → Nat → List (Both n) → Nat
after-answers answer k []       = k
after-answers answer k (p ∷ ps) = after-answers answer (k - above answer p) ps

-- That is what the client keeps, from the first triple of a choice on, and a look asks if it is 0.
module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (t : Known n) (s : Nat) (a b c : Var n) where
  private
    more-than-certain = number (meet (meet (at xs a) (at xs b)) (at xs c)) - s

  kept-by : Role → Nat
  kept-by r = beyond (Answer.learn meet number xs ns t (wanted r s a b c))

  first-kept : (k : Nat) → kept-by (opens k) ≡ k - more-than-certain
  first-kept k = refl

  later-kept : (i : Nat) → (kept-by looks ≡ beyond t - more-than-certain) × (kept-by (follows i) ≡ beyond t - more-than-certain)
  later-kept i = refl , refl

a-look : (beyond asked : Nat) → (still-wanted beyond asked looks ≡ false) ⇔ (beyond ≡ 0)
a-look zero    asked = (λ _ → refl) , (λ _ → refl)
a-look (suc _) asked = (λ ()) , (λ ())

private
  aboves : Shared n → List (Both n) → Nat
  aboves answer []       = 0
  aboves answer (p ∷ ps) = above answer p + aboves answer ps

  answers-of : Shared n → List (Both n) → Nat
  answers-of answer []       = 0
  answers-of answer (p ∷ ps) = answers-of answer ps + answer (later p) (sooner p)

  All : (Both n → Set) → List (Both n) → Set
  All P []       = ⊤
  All P (p ∷ ps) = P p × All P ps

  taken-together : (answer : Shared n) (k z : Nat) (ps : List (Both n)) → after-answers answer k ps ≤ z → k ≤ aboves answer ps + z
  taken-together answer k z []       h = h
  taken-together answer k z (p ∷ ps) h = subst (k ≤_) (sym (+-assoc (above answer p) (aboves answer ps) z))
    (difference-covers k (above answer p) (aboves answer ps + z) (taken-together answer (k - above answer p) z ps h))

  Fine : Shared n → Both n → Set
  Fine answer p = certainly p ≤ answer (later p) (sooner p)

  with-answers : (answer : Shared n) (bs : List Bool) (ps : List (Both n)) → All (Fine answer) ps → total ps + aboves answer (kept bs ps) ≤ answers-of answer ps
  with-answers answer []           []       f        = tt
  with-answers answer (_ ∷ _)      []       f        = tt
  with-answers answer []           (p ∷ ps) (f , fs) = subst (_≤ answers-of answer ps + w) (sym (+-zero (total ps + certainly p)))
    (+-mono (total ps) (answers-of answer ps) (certainly p) w (subst (_≤ answers-of answer ps) (+-zero (total ps)) (with-answers answer [] ps fs)) f)
    where w = answer (later p) (sooner p)
  with-answers answer (true ∷ bs)  (p ∷ ps) (f , fs) = subst (_≤ answers-of answer ps + w)
    (trans (cong (total ps + A +_) (sym (restores w (certainly p) f))) (arrange (total ps ∷ A ∷ certainly p ∷ above answer p ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 3 ⊕ # 1)) refl))
    (+-mono (total ps + A) (answers-of answer ps) w w (with-answers answer bs ps fs) (≤-refl w))
    where
    w = answer (later p) (sooner p)
    A = aboves answer (kept bs ps)
  with-answers answer (false ∷ bs) (p ∷ ps) (f , fs) = subst (_≤ answers-of answer ps + w)
    (arrange (total ps ∷ A ∷ certainly p ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) ((# 0 ⊕ # 2) ⊕ # 1) refl)
    (+-mono (total ps + A) (answers-of answer ps) (certainly p) w (with-answers answer bs ps fs) f)
    where
    w = answer (later p) (sooner p)
    A = aboves answer (kept bs ps)

  answers-with : (over answer : Shared n) (a : Near n) (bs : List (Near n)) (ps : List (Both n)) → answers-of answer (both-with over a bs ps) ≡ answers-of answer ps + with-all answer a bs
  answers-with over answer a []       ps = sym (+-zero (answers-of answer ps))
  answers-with over answer a (b ∷ bs) ps = trans (cong (_+ answer a b) (answers-with over answer a bs ps)) (+-assoc (answers-of answer ps) (with-all answer a bs) (answer a b))

  answers-are : (over answer : Shared n) (as : List (Near n)) → answers-of answer (all-both over as) ≡ overlaps answer as
  answers-are over answer []       = refl
  answers-are over answer (a ∷ as) = trans (answers-with over answer a as (all-both over as)) (cong (_+ with-all answer a as) (answers-are over answer as))

  module _ (over answer : Shared n) (h : (a b : Near n) → over a b ≤ answer a b) where

    fine-with : (a : Near n) (bs : List (Near n)) (ps : List (Both n)) → All (Fine answer) ps → All (Fine answer) (both-with over a bs ps)
    fine-with a []       ps f = f
    fine-with a (b ∷ bs) ps f = h a b , fine-with a bs ps f

    all-fine : (as : List (Near n)) → All (Fine answer) (all-both over as)
    all-fine []       = tt
    all-fine (a ∷ as) = fine-with a as (all-both over as) (all-fine as)

-- `over` says what is certain, and `answer` what is so. The answers are known for some triples of
-- the choice, those marked in `bs`. If nothing is promised any more, the whole choice gives no
-- more than `best`, whatever the other answers are.
nothing-lost : (over answer : Shared n) → ((a b : Near n) → over a b ≤ answer a b) → (cs : List (Near n)) (best : Nat) (bs : List Bool) →
               after-answers answer ((lows cs - total (all-both over cs)) - best) (kept bs (all-both over cs)) ≡ 0 → gain answer cs ≤ best
nothing-lost over answer h cs best bs e = difference-least (lows cs) (overlaps answer cs) best
  (≤-trans (lows cs) ((T + A) + best) (overlaps answer cs + best)
    (subst (lows cs ≤_) (arrange (T ∷ best ∷ A ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) ((# 0 ⊕ # 2) ⊕ # 1) refl)
      (difference-covers (lows cs) T (best + A) (difference-covers (lows cs - T) best A
        (subst (((lows cs - T) - best) ≤_) (+-zero A) (taken-together answer ((lows cs - T) - best) 0 (kept bs ps) (reflexive e))))))
    (+-mono (T + A) (overlaps answer cs) best best
      (subst (T + A ≤_) (answers-are over answer cs) (with-answers answer bs ps (all-fine over answer h cs))) (≤-refl best)))
  where
  ps = all-both over cs
  T  = total ps
  A  = aboves answer (kept bs ps)

------------------------------------------------------------------------
-- 2. No question is paid twice, and none for a pair that is apart.

private
  differ : {A : Set} → false ≡ true → A
  differ ()

  both-true : (b c : Bool) → choose b (choose c false true) false ≡ true → c ≡ false
  both-true true  false e = refl
  both-true true  true  ()
  both-true false c     ()

  or-no : (b c : Bool) → choose b true c ≡ false → (b ≡ false) × (c ≡ false)
  or-no true  c ()
  or-no false c e = refl , e

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Solve meet number xs ns using (solved)
  private
    learn = Answer.learn meet number xs ns
    Have  = AllHave meet number xs ns

  learns : (t : Known n) (q : Asked n) → ledger (learn t q) ≡ solved (ledger t) (question q)
  learns t (plain q)          = refl
  learns t (wanted _ _ _ _ _) = refl

  private
    has : {t : Ledger n} {q p : Question n} → Has t p → q ≡ p → Has t q
    has {t} h e = subst (Has t) (sym e) h

    -- A triple that isn't answered yet is unlike every one that is.
    new-triple : (t : Ledger n) (a b c : Var n) (p : Question n) → answered t (triple a b c) ≡ false → Has t p → Alike (triple a b c) p → ⊥
    new-triple t a b c (pair _ _)       u h ()
    new-triple t a b c p@(triple _ _ _) u h = no
      where
      n₁ = or-no _ _ u
      n₂ = or-no _ _ (snd n₁)
      n₃ = or-no _ _ (snd n₂)
      n₄ = or-no _ _ (snd n₃)
      n₅ = or-no _ _ (snd n₄)
      no : Alike (triple a b c) p → ⊥
      no (inl e)                         = differ (trans (sym (fst n₁)) (has {t} h e))
      no (inr (inl e))                   = differ (trans (sym (fst n₂)) (has {t} h e))
      no (inr (inr (inl e)))             = differ (trans (sym (fst n₃)) (has {t} h e))
      no (inr (inr (inr (inl e))))       = differ (trans (sym (fst n₄)) (has {t} h e))
      no (inr (inr (inr (inr (inl e))))) = differ (trans (sym (fst n₅)) (has {t} h e))
      no (inr (inr (inr (inr (inr e))))) = differ (trans (sym (snd n₅)) (has {t} h e))

    new : (t : Known n) (q : Asked n) (p : Question n) → worth ns t q ≡ true → Has (ledger t) p → Alike (question q) p → ⊥
    new t (plain q)          p u h = not-again meet number xs ns (ledger t) q p u h
    new t (wanted r _ a b c) p u h = new-triple (ledger t) a b c p (both-true (still-wanted (beyond t) (asked t) r) (answered (ledger t) (triple a b c)) u) h

    all-new : (t : Known n) (q : Asked n) (ps : List (Question n)) → worth ns t q ≡ true → Have (ledger t) ps → NoneLike (question q) ps
    all-new t q []       u h        = tt
    all-new t q (p ∷ ps) u (h , hs) = new t q p u h , all-new t q ps u hs

  module _ (which : Choice n) (group : Nat) (steps : List Step) (period : Maybe Nat) where
    private
      module C = Dropping which group meet number xs ns steps period
      after-onward = onward-ledger (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period learn

    paid : Nat → C.Client → List (Question n)
    paid a c = every question (bill (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period learn a c)

    private
      -- After a solve and a checkpoint
      next-known : (rs : List Step) (qs : List (Asked n)) (t : Known n) (q : Asked n) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) →
                   ledger (C.ledger-of (C.onward rs qs (learn t q) k d u)) ≡ solved (ledger t) (question q)
      next-known rs qs t q k d u = trans (cong ledger (after-onward rs qs (learn t q) k d u)) (learns t q)

      once-more : (a : Nat) (c : C.Client) (ps : List (Question n)) → Have (ledger (C.ledger-of c)) ps → AllUnlike ps → AllUnlike (onto (paid a c) ps)
      once-more a       (C.done _ _)                  ps h d = d
      once-more zero    (C.waiting _ _ _ _ _ _ _ _)   ps h d = d
      once-more (suc a) (C.waiting t k e q qs rs u o) ps h d = once-more a (C.onward rs qs (learn t q) k e u) (question q ∷ ps)
        (subst (λ t → Have t (question q ∷ ps)) (sym (next-known rs qs t q k e u)) (has-now meet number xs ns (ledger t) (question q) , all-still meet number xs ns (ledger t) (question q) ps h))
        (all-new t q ps o h , d)

      never : (a : Nat) (c : C.Client) (ps : List (Question n)) → Have (ledger (C.ledger-of c)) ps → NoneOf ps (paid a c)
      never a       (C.done _ _)                  ps h = tt
      never zero    (C.waiting _ _ _ _ _ _ _ _)   ps h = tt
      never (suc a) (C.waiting t k d q qs rs u o) ps h = all-new t q ps o h , never a (C.onward rs qs (learn t q) k d u) ps
        (subst (λ t → Have t ps) (sym (next-known rs qs t q k d u)) (all-still meet number xs ns (ledger t) (question q) ps h))

    paid-once : (zs : Hints n) (a : Nat) → AllUnlike (onto (paid a (C.start zs)) [])
    paid-once zs a = once-more a (C.start zs) [] tt tt

    zeros-never-paid : (zs : Hints n) → Empty meet number xs ns zs → (a : Nat) → NoneOf (pairs-of zs) (paid a (C.start zs))
    zeros-never-paid zs e a = never a (C.start zs) (pairs-of zs)
      (subst (λ t → Have (ledger t) (pairs-of zs))
        (sym (Keeps.next-keeps (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period (λ t _ → t ≡ t₀) (λ _ _ p → p) steps t₀ (bounds-of which group ns t₀) refl))
        (zeros-known meet number xs ns zs (fresh ns) e))
      where
      t₀ = known (with-zeros zs (fresh ns)) 0 0

------------------------------------------------------------------------
-- 3. Around the number, for any members that each show finitely many things

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound ; two-enclosed)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (limits-meet)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)

  Inside : Limits → Nat → Set
  Inside k u = (lowest k ≤ u) × (u ≤ highest k)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs (each number xs) zs)
           (steps : List Step) (period : Maybe Nat) where
    private
      N     = each number xs
      t₀    = with-zeros zs (fresh N)
      k₀    = known t₀ 0 0
      learn = Answer.learn meet number xs N
      in-one : Step → Known n → List (Asked n)
      in-one r t = every plain (asked-in N r (ledger t))

      -- Any limits that enclose the number for a sound ledger, and any last source of questions
      module _ (read : Ledger n → Limits) (encloses : (t : Ledger n) → Sound xs t → Inside (read t) (size us)) (last : Known n → List (Asked n)) where
        open Clients Step (worth N)
        open Between (λ t → read (ledger t)) in-one last period
        open Given learn

        Good : Known n → Limits → Set
        Good t k = Sound xs (ledger t) × Inside k (size us)

        checked : (t : Known n) (k : Limits) → Good t k → Good t (narrower k (read (ledger t)))
        checked t k (h , l , m) = h , larger-least (lowest k) (lowest (read (ledger t))) (size us) l (fst i) , smaller-greatest (highest k) (highest (read (ledger t))) (size us) m (snd i)
          where
          i = encloses (ledger t) h

        open Keeps (worth N) (λ t → read (ledger t)) in-one last period Good checked

        inside-after : (a : Nat) → Good (ledger-of (fst (resume a (opened steps k₀)))) (best (fst (resume a (opened steps k₀))))
        inside-after a = resume-keeps learn (λ t k q _ (h , i) → subst (Sound xs) (sym (learns meet number xs N t q)) (solved-sound xs (ledger t) (question q) h) , i) a (opened steps k₀)
          (next-keeps steps k₀ (read t₀) (s₀ , encloses t₀ s₀))
          where
          s₀ = zeros-sound xs zs e

      -- CA31R's client from the same ledger
      module T = Tight meet number xs N steps period

    CA31R-after : List Nat → Limits
    CA31R-after as = T.best (fst (T.add-all as (T.next steps t₀ (bounds N t₀) , 0)))

    module _ (which : Choice n) (group : Nat) where
      private
        module C = Dropping which group meet number xs N steps period

        total-of : (as : List Nat) → C.add-all as (C.start zs , 0) ≡ C.resume (sum as) (C.start zs)
        total-of as = parts-don't-matter (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn as (C.start zs)

        good : (a : Nat) → Good (many-bounds which N) (λ t h → many-enclosed xs which t h (planned t) us U) (one-then-tail which group N) (C.ledger-of (fst (C.resume a (C.start zs)))) (C.best (fst (C.resume a (C.start zs))))
        good = inside-after (many-bounds which N) (λ t h → many-enclosed xs which t h (planned t) us U) (one-then-tail which group N)

      limits-after : List Nat → Limits
      limits-after as = C.best (fst (C.add-all as (C.start zs , 0)))

      ledger-after : List Nat → Ledger n
      ledger-after as = ledger (C.ledger-of (fst (C.add-all as (C.start zs , 0))))

      sound-after : (as : List Nat) → Sound xs (ledger-after as)
      sound-after as = subst (λ w → Sound xs (ledger (C.ledger-of (fst w)))) (sym (total-of as)) (fst (good (sum as)))

      around : (as : List Nat) → Inside (limits-after as) (size us)
      around as = subst (λ w → Inside (C.best (fst w)) (size us)) (sym (total-of as)) (snd (good (sum as)))

      known-number : (as : List Nat) → highest (limits-after as) ≤ lowest (limits-after as) → size us ≡ highest (limits-after as)
      known-number as = limits-meet xs (limits-after as) us (around as)

      -- The whole client is the same after any parts with the same sum, with what is left.
      any-parts : (as bs : List Nat) → sum as ≡ sum bs → C.add-all as (C.start zs , 0) ≡ C.add-all bs (C.start zs , 0)
      any-parts as bs = same-total (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn as bs (C.start zs)

      ever-narrower : (a b : Nat) → C.best (fst (C.resume a (C.start zs))) ⊒ C.best (fst (C.resume (a + b) (C.start zs)))
      ever-narrower a b = subst (λ w → C.best (fst (C.resume a (C.start zs))) ⊒ C.best (fst w)) (sym (two-parts (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn a b (C.start zs)))
        (nested (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn (snd (C.resume a (C.start zs)) + b) (fst (C.resume a (C.start zs))))

      private
        one : Known n → List (Asked n)
        one t = every plain (one-each N (ledger t))

        same-questions : (t : Known n) → (one-then-tail which group N t ≡ one t) ⊎ (one t ≡ [])
        same-questions t = by (one t)
          where
          by : (qs : List (Asked n)) → (or-else qs (tail which group N (ledger t)) ≡ qs) ⊎ (qs ≡ [])
          by []       = inr refl
          by (q ∷ qs) = inl refl

        module W = Clients Step (worth N)
        module B = W.Between (λ t → bounds N (ledger t)) in-one one period
        module P = B.Given learn

        -- CA31R's client is the same if it is asked with this one's questions.
        as-CA31R : (a : Nat) → T.best (fst (T.resume a (T.next steps t₀ (bounds N t₀)))) ≡ W.best (fst (P.resume a (B.opened steps k₀)))
        as-CA31R = same-limits (unasked N) (worth N) ledger plain (λ _ _ → refl) (bounds N) (asked-in N) (one-each N) period (Solve.solved meet number xs N) learn (λ _ _ → refl) steps k₀

      -- After the same parts
      not-behind : (as : List Nat) → CA31R-after as ⊒ limits-after as
      not-behind as = subst (λ w → T.best (fst w) ⊒ limits-after as)
        (sym (parts-don't-matter (unasked N) (bounds N) (asked-in N) (one-each N) period (Solve.solved meet number xs N) as (T.next steps t₀ (bounds N t₀))))
        (subst (_⊒ limits-after as) (sym (as-CA31R (sum as)))
          (subst (λ w → W.best (fst (P.resume (sum as) (B.opened steps k₀))) ⊒ C.best (fst w)) (sym (total-of as))
            (never-behind (worth N) in-one period (λ t → bounds N (ledger t)) (bounds-of which group N) (λ t → closer which N (ledger t)) one (one-then-tail which group N) same-questions
              learn steps k₀ (sum as) (size us)
              (snd (inside-after (bounds N) (λ t h → two-enclosed xs t h (planned t) us U) one (sum as))) (snd (good (sum as))))))

------------------------------------------------------------------------
-- 4. CA27F's blocks

module _ (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  private
    module A = Around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    zs = zeros way as tried
    e  = zeros-empty way as tried
    paid-for = λ a → paid joint tuples as (each tuples as) which group steps period a (Dropping.start which group joint tuples as (each tuples as) steps period zs)

  never-twice : (a : Nat) → AllUnlike (onto (paid-for a) [])
  never-twice = paid-once joint tuples as (each tuples as) which group steps period zs

  never-paid : (a : Nat) → NoneOf (pairs-of zs) (paid-for a)
  never-paid = zeros-never-paid joint tuples as (each tuples as) which group steps period zs e

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) (parts : List Nat) where
    private
      k = after-parts which group way tried steps period parts as

    union-around : (lowest k ≤ size us) × (size us ≤ highest k)
    union-around = A.around as us U zs e steps period which group parts

    union-known : highest k ≤ lowest k → size us ≡ highest k
    union-known = A.known-number as us U zs e steps period which group parts

    within-CA31R : A.CA31R-after as us U zs e steps period parts ⊒ k
    within-CA31R = A.not-behind as us U zs e steps period which group parts
