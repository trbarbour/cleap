{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K, the theorems for CA35K's client and queue, with batches.
--
-- * Nothing is paid twice, however the payments are grouped (1).
-- * The number of the union is always between the limits (4).
-- * Two histories that go on from the same state (5). If the second one is done, both have the same pairs, and the second one has an answer
--   for each triple for which the first one has one, then its LOWER limit is no worse, for each choice of earlier members. The UPPER limit is no
--   worse either if the choice doesn't depend on the triples. It doesn't matter who paid, in what order, or when somebody looked.

module CA36K.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose ; smaller ; smaller-fits ; smaller-greatest ; reflexive)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; same)
open import CA30E.OfBlocks using () renaming (module Limits to Sides)
open import CA30R.Ledger
open import CA30R.Right using (change-cell-keeps ; module Enclosed)
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA31D.Two using (known-third)
open import CA31E.Once using (Has)
open import CA31E.Resume using (is-third)
open import CA31E.Splits using (_⊒_ ; ⊒-trans)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (narrower-is)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Escape using (exactly)
open import CA32P.Right using (module Finish)
open import CA32R.Combined using (many-bounds)
open import CA33F.Right using (learns)
open import CA31R.Splits using (module Keeps)
open import CA33F.Tail using (Known ; ledger ; Asked ; question ; module Answer) renaming (known to with-counts)
open import CA34K.Once using (Each ; Different)
open import CA34K.Right using (SameKey)
open import CA34S.Certificate
open import CA34S.Right using (module Around″)
open import CA35K.Record as Record using (Kept-under ; module Keep ; keep-has ; keep-keeps)
open import CA35K.Right using (module Queued)
open import CA36K.Batches
open import CA36K.Inside
open import CA36K.Paid

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. The client and the queue

module Grouped (how : Kept-under) (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  private
    module Q = Queued how which group meet number xs ns steps period
  module C = Stopping which group meet number xs ns steps period
  open Q public using (pay-with ; law)

  open Batched C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with public

  begin : Hints n → State
  begin zs = alone (C.start zs)

  NO-REPEAT : (zs : Hints n) (ws : List Move) → Different SameKey (paid (moves ws (begin zs)))
  NO-REPEAT zs ws = PAID-ONCE C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with law
    (λ s q → keep-has how meet number xs ns (fst s) q) (λ s q p → keep-keeps how meet number xs ns (fst s) q (question p)) ws (C.start zs)

------------------------------------------------------------------------
-- 2. Which of the two limits is compared

data Side : Set where
  lower-only both-limits : Side

Worse : Side → Limits → Limits → Set
Worse lower-only  k k′ = lowest k ≤ lowest k′
Worse both-limits k k′ = k ⊒ k′

Allows : Side → Choice n → Set
Allows lower-only  which = ⊤
Allows both-limits which = Steady which

private
  as-worse : (o : Side) (k k′ : Limits) → k ⊒ k′ → Worse o k k′
  as-worse lower-only  k k′ h = fst h
  as-worse both-limits k k′ h = h

  worse-trans : (o : Side) (k k′ k″ : Limits) → Worse o k k′ → Worse o k′ k″ → Worse o k k″
  worse-trans lower-only  k k′ k″ p q = ≤-trans (lowest k) (lowest k′) (lowest k″) p q
  worse-trans both-limits k k′ k″ p q = ⊒-trans k k′ k″ p q

  worse-both : (o : Side) (k m w : Limits) → Worse o k w → Worse o m w → Worse o (narrower k m) w
  worse-both lower-only  (from-to l h) (from-to l′ h′) w p q = larger-least l l′ (lowest w) p q
  worse-both both-limits (from-to l h) (from-to l′ h′) w (p , p′) (q , q′) = larger-least l l′ (lowest w) p q , smaller-greatest h h′ (highest w) p′ q′

  inside-of : (o : Side) (which : Choice n) → Allows o which → (ns : Family Nat n) (t t′ : Ledger n) → Tells t t′ → Worse o (many-bounds which ns t) (many-bounds which ns t′)
  inside-of lower-only  which _ ns t t′ h = LOWER ns t t′ h which
  inside-of both-limits which s ns t t′ h = INSIDE which s ns t t′ h

  equal-if : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  equal-if zero    zero    _ _ = refl
  equal-if zero    (suc b) _ ()
  equal-if (suc a) zero    ()
  equal-if (suc a) (suc b) p q = cong suc (equal-if a b p q)

------------------------------------------------------------------------
-- 3. A ledger that has learned something, also about pairs

Learned : Ledger n → Ledger n → Set
Learned t t′ = ((a b : Var _) → (low (look t a b) ≤ low (look t′ a b)) × (high (look t′ a b) ≤ high (look t a b))) × ((b c : Var _) → More (thirds (look t b c)) (thirds (look t′ b c)))

learned-refl : (t : Ledger n) → Learned t t
learned-refl t = (λ a b → ≤-refl (low (look t a b)) , ≤-refl (high (look t a b))) , λ b c → more-refl (thirds (look t b c))

learned-trans : (t t′ t″ : Ledger n) → Learned t t′ → Learned t′ t″ → Learned t t″
learned-trans t t′ t″ (p , h) (q , g) = (λ a b → ≤-trans (low (look t a b)) (low (look t′ a b)) (low (look t″ a b)) (fst (p a b)) (fst (q a b))
                                              , ≤-trans (high (look t″ a b)) (high (look t′ a b)) (high (look t a b)) (snd (q a b)) (snd (p a b)))
                                      , λ b c → more-trans (thirds (look t b c)) (thirds (look t′ b c)) (thirds (look t″ b c)) (h b c) (g b c)

-- If no pair was learned from the first to the last one, then none was in between.
between-them : (t₀ t t₁ : Ledger n) → Learned t₀ t → Learned t t₁ → SamePairs t₀ t₁ → Tells t t₁
between-them t₀ t t₁ (p , _) (q , g) e = (λ a b → equal-if _ _ (fst (q a b)) (subst (_≤ low (look t a b)) (fst (e a b)) (fst (p a b))) , equal-if _ _ (subst (high (look t a b) ≤_) (snd (e a b)) (snd (p a b))) (snd (q a b))) , g

------------------------------------------------------------------------
-- 4. The limits

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two-tight d Shows listed meet meet-exact number number-right using (Sound ; Above ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open Around″ d Shows listed meet meet-exact number number-right using (Truth ; certificate-true ; up-to-date-true ; truth-still)
  open Sides d Shows listed meet meet-exact number number-right using (meet-symmetric)
  module Old = Enclosed d Shows listed meet meet-exact number number-right

  private
    same-names : (a b : Var n) → same a b ≡ true → a ≡ b
    same-names {suc n} (inl _) (inl _) e = refl
    same-names {suc n} (inl _) (inr _) ()
    same-names {suc n} (inr _) (inl _) ()
    same-names {suc n} (inr a) (inr b) e = cong inr (same-names a b e)

    known-below : (a : Var n) (ts : List (Var n × Nat)) (z : Nat) → known-third a ts z ≤ z
    known-below a []             z = ≤-refl z
    known-below a ((b , v) ∷ ts) z = ≤-trans (known-third a ts y) y z (known-below a ts y) (by (same a b))
      where
      y = choose (same a b) (smaller v z) z
      by : (d : Bool) → choose d (smaller v z) z ≤ z
      by true  = snd (smaller-fits v z (smaller v z) (≤-refl (smaller v z)))
      by false = ≤-refl z

  module _ {n : Nat} (xs : Family X n) where
    private
      N         = each number xs
      of-triple = Old.of-triple xs
      of-pair   = Old.of-pair xs
    open Solve meet number xs N using (solved)

    -- Each answer is learned.
    ANSWERED : (t : Ledger n) (q : Question n) → Sound xs t → Learned t (solved t q)
    ANSWERED t (triple a b c) (r , _) = (λ i j → fst (cells i j)) , λ i j → snd (cells i j)
      where
      v = of-triple a b c
      Q : Var n → Var n → Cell n → Set
      Q i j x = ((low (look t i j) ≤ low x) × (high x ≤ high (look t i j))) × More (thirds (look t i j)) (thirds x)
      already : (e : Var n) → same e a ≡ true → found-third e (thirds (look t b c)) ≤ v
      already e s = subst (λ e → found-third e (thirds (look t b c)) ≤ v) (sym (same-names e a s))
        (≤-trans (found-third a (thirds (look t b c))) (certain N t a b c) v (fst (larger-both (found-third a (thirds (look t b c))) _)) (Old.certain-right xs t r a b c))
      put : More (thirds (look t b c)) ((a , v) ∷ thirds (look t b c))
      put e = by (same e a) refl , λ z → third-up e (thirds (look t b c)) (choose (same e a) (smaller v z) z) z (top z (same e a))
        where
        by : (d : Bool) → same e a ≡ d → found-third e (thirds (look t b c)) ≤ choose d v (found-third e (thirds (look t b c)))
        by true  s = already e s
        by false _ = ≤-refl (found-third e (thirds (look t b c)))
        top : (z : Nat) (d : Bool) → choose d (smaller v z) z ≤ z
        top z true  = snd (smaller-fits v z (smaller v z) (≤-refl (smaller v z)))
        top z false = ≤-refl z
      cells : (i j : Var n) → Q i j (look (triple-solved t a b c v) i j)
      cells = change-cell-keeps Q (λ p → cell (low p) (high p) ((a , v) ∷ thirds p)) t b c (λ i j → (≤-refl (low (look t i j)) , ≤-refl (high (look t i j))) , more-refl (thirds (look t i j)))
        ((≤-refl (low (look t b c)) , ≤-refl (high (look t b c))) , put)
    ANSWERED t (pair a b) (r , _) = (λ i j → fst (cells i j)) , λ i j → snd (cells i j)
      where
      v = of-pair a b
      Q : Var n → Var n → Cell n → Set
      Q i j x = ((low (look t i j) ≤ low x) × (high x ≤ high (look t i j))) × More (thirds (look t i j)) (thirds x)
      exact : Cell n → Cell n
      exact c = cell v v (thirds c)
      turned : v ≡ of-pair b a
      turned = meet-symmetric (at xs a) (at xs b)
      once : (i j : Var n) → Q i j (look (change-cell exact t a b) i j)
      once = change-cell-keeps Q exact t a b (λ i j → (≤-refl (low (look t i j)) , ≤-refl (high (look t i j))) , more-refl (thirds (look t i j)))
        ((fst (r a b) , fst (snd (r a b))) , more-refl (thirds (look t a b)))
      cells : (i j : Var n) → Q i j (look (pair-solved t a b v) i j)
      cells = change-cell-keeps Q exact (change-cell exact t a b) b a once
        ((subst (low (look t b a) ≤_) (sym turned) (fst (r b a)) , subst (_≤ high (look t b a)) (sym turned) (fst (snd (r b a)))) , snd (once b a))

    -- The answer for a triple changes no pair.
    TRIPLE-TELLS : (t : Ledger n) (a b c : Var n) → Sound xs t → Tells t (solved t (triple a b c))
    TRIPLE-TELLS t a b c s = change-cell-keeps (λ i j x → (low (look t i j) ≡ low x) × (high (look t i j) ≡ high x)) (λ p → cell (low p) (high p) ((a , of-triple a b c) ∷ thirds p)) t b c (λ i j → refl , refl) (refl , refl)
                           , snd (ANSWERED t (triple a b c) s)

    private
      found-least : (a b c : Var n) (ts : List (Var n × Nat)) → Above xs b c ts → is-third a ts ≡ true → of-triple a b c ≤ found-third a ts
      found-least a b c []             _        ()
      found-least a b c ((e , v) ∷ ts) (l , s) h = by (same a e) refl h
        where
        by : (d : Bool) → same a e ≡ d → choose d true (is-third a ts) ≡ true → of-triple a b c ≤ choose d v (found-third a ts)
        by true  q _ = subst (λ e → of-triple e b c ≤ v) (sym (same-names a e q)) l
        by false _ h = found-least a b c ts s h

      not-found : (a : Var n) (ts : List (Var n × Nat)) → is-third a ts ≡ false → (found-third a ts ≡ 0) × ((z : Nat) → known-third a ts z ≡ z)
      not-found a []             _ = refl , λ _ → refl
      not-found a ((e , v) ∷ ts) h = by (same a e) refl h
        where
        by : (d : Bool) → same a e ≡ d → choose d true (is-third a ts) ≡ false →
             (choose d v (found-third a ts) ≡ 0) × ((z : Nat) → known-third a ts (choose d (smaller v z) z) ≡ z)
        by true  _ ()
        by false _ h = not-found a ts h

      -- What is stored isn't below the number, nor above it.
      known-least : (a b c : Var n) (ts : List (Var n × Nat)) → Above xs b c ts → (z : Nat) → smaller (of-triple a b c) z ≤ known-third a ts z
      known-least a b c []             _       z = snd (smaller-fits (of-triple a b c) z (smaller (of-triple a b c) z) (≤-refl (smaller (of-triple a b c) z)))
      known-least a b c ((e , v) ∷ ts) (l , s) z = ≤-trans (smaller w z) (smaller w y) (known-third a ts y) (smaller-greatest w y (smaller w z) (fst F) (by (same a e) refl)) (known-least a b c ts s y)
        where
        w = of-triple a b c
        y = choose (same a e) (smaller v z) z
        F = smaller-fits w z (smaller w z) (≤-refl (smaller w z))
        by : (d : Bool) → same a e ≡ d → smaller w z ≤ choose d (smaller v z) z
        by true  q = smaller-greatest v z (smaller w z) (≤-trans (smaller w z) w v (fst F) (subst (λ e → of-triple e b c ≤ v) (sym (same-names a e q)) l)) (snd F)
        by false _ = snd F

      known-most : (a b c : Var n) (ts : List (Var n × Nat)) → Old.Sure xs b c ts → is-third a ts ≡ true → (z : Nat) → known-third a ts z ≤ of-triple a b c
      known-most a b c []             _       ()
      known-most a b c ((e , v) ∷ ts) (l , s) h z = by (same a e) refl h
        where
        w = of-triple a b c
        by : (d : Bool) → same a e ≡ d → choose d true (is-third a ts) ≡ true → known-third a ts (choose d (smaller v z) z) ≤ w
        by true  q _ = ≤-trans (known-third a ts (smaller v z)) (smaller v z) w (known-below a ts (smaller v z))
          (≤-trans (smaller v z) v w (fst (smaller-fits v z (smaller v z) (≤-refl (smaller v z)))) (subst (λ e → v ≤ of-triple e b c) (sym (same-names a e q)) l))
        by false _ h = known-most a b c ts s h z

    -- Two sound ledgers with the same pairs: the second one tells as much if it has an answer wherever the first one has one.
    AS-MUCH : (t t′ : Ledger n) → Sound xs t → Sound xs t′ → SamePairs t t′ → ((a b c : Var n) → Has t (triple a b c) → Has t′ (triple a b c)) → Tells t t′
    AS-MUCH t t′ (r , u) (r′ , u′) e h = e , λ b c a → by b c a (is-third a (thirds (look t b c))) refl
      where
      by : (b c a : Var n) (d : Bool) → is-third a (thirds (look t b c)) ≡ d → (found-third a (thirds (look t b c)) ≤ found-third a (thirds (look t′ b c)))
           × ((z : Nat) → known-third a (thirds (look t′ b c)) z ≤ known-third a (thirds (look t b c)) z)
      by b c a false q = subst (_≤ found-third a (thirds (look t′ b c))) (sym (fst (not-found a (thirds (look t b c)) q))) tt
                       , λ z → subst (known-third a (thirds (look t′ b c)) z ≤_) (sym (snd (not-found a (thirds (look t b c)) q) z)) (known-below a (thirds (look t′ b c)) z)
      by b c a true  q = ≤-trans (found-third a (thirds (look t b c))) w (found-third a (thirds (look t′ b c)))
                           (≤-trans (found-third a (thirds (look t b c))) (certain N t a b c) w (fst (larger-both (found-third a (thirds (look t b c))) _)) (Old.certain-right xs t r a b c))
                           (found-least a b c (thirds (look t′ b c)) (u′ b c) (h a b c q))
                       , λ z → ≤-trans (known-third a (thirds (look t′ b c)) z) (smaller w z) (known-third a (thirds (look t b c)) z)
                           (smaller-greatest w z (known-third a (thirds (look t′ b c)) z) (known-most a b c (thirds (look t′ b c)) (snd (snd (r′ b c))) (h a b c q) z) (known-below a (thirds (look t′ b c)) z))
                           (known-least a b c (thirds (look t b c)) (u b c) z)
        where
        w = of-triple a b c

    module _ (us : List A) (U : Listing d (Some xs) us) (steps : List Step) (period : Maybe Nat) (how : Kept-under) (which : Choice n) (group : Nat) where
      open Grouped how which group meet number xs N steps period

      private
        T = Known n × Certificate n

        ask = C.ask-with
        bounds = C.bounds-with

        True-now : T → Set
        True-now (t , c) = Sound xs (ledger t) × Truth xs us U (ledger t) c

        within : (s : T) → True-now s → Inside (bounds s) (size us)
        within (t , pairing _ _ _ _) (s , h) = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
        within (t , adding _ _ _ _)  (s , h) = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
        within (t , counted u)       (s , h) = subst (λ v → Inside (exactly v) (size us)) h (≤-refl (size us) , ≤-refl (size us))
        within (t , refused _)       (s , h) = many-enclosed xs which (ledger t) s (planned (ledger t)) us U

        -- What is learned from an answer to the client, and to the queue
        by-client : (s : T) (q : Asked n) → True-now s → True-now (C.solve-with s q) × Learned (ledger (fst s)) (ledger (fst (C.solve-with s q)))
        by-client (t , c) q (s , h) = (s′ , up-to-date-true xs us U (ledger t′) s′ c (subst (λ l → Truth xs us U l c) (sym is) (truth-still xs us U (ledger t) (question q) c h)))
                                    , subst (Learned (ledger t)) (sym is) (ANSWERED (ledger t) (question q) s)
          where
          t′ = Answer.learn meet number xs N t q
          is = learns meet number xs N t q
          s′ = subst (Sound xs) (sym is) (solved-sound xs (ledger t) (question q) s)

        by-queue : (s : T) (q : Asked n) → True-now s → True-now (pay-with s q) × Learned (ledger (fst s)) (ledger (fst (pay-with s q)))
        by-queue (t , c) q (s , h) = (fst (fst g) , up-to-date-true xs us U (ledger t′) (fst (fst g)) c (snd (fst g))) , snd g
          where
          t′ = Keep.keep how meet number xs N t q
          g : (Sound xs (ledger t′) × Truth xs us U (ledger t′) c) × Learned (ledger t) (ledger t′)
          g = each-answer how xs (λ l → (Sound xs l × Truth xs us U l c) × Learned (ledger t) l)
                (λ l q ((s , h) , e) → (solved-sound xs l q s , truth-still xs us U l q c h) , learned-trans (ledger t) l (solved l q) e (ANSWERED l q s)) t q ((s , h) , learned-refl (ledger t))

        larger-in : (k m : Limits) (z : Nat) → Inside k z → Inside m z → Inside (narrower k m) z
        larger-in (from-to l h) (from-to l′ h′) z (p , p′) (q , q′) = larger-least l l′ z p q , smaller-greatest h h′ z p′ q′

        keeps-all : (P : T → Limits → Set) → ((s : T) (k : Limits) → P s k → P s (narrower k (bounds s))) → ((s : T) (k : Limits) (q : Asked n) → ask s q ≡ true → P s k → P (C.solve-with s q) k) →
                    ((s : T) (k : Limits) (q : Asked n) → ask s q ≡ true → P s k → P (pay-with s q) k) → (ws : List Move) (s : State) → P (ledger-of (client s)) (best (client s)) → P (ledger-of (client (moves ws s))) (best (client (moves ws s)))
        keeps-all P = moves-keep C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with P

      -- What a state is worth that comes from the opening: its ledger is sound, and the number is between the limits.
      Good : State → Set
      Good s = True-now (ledger-of (client s)) × Inside (best (client s)) (size us)

      GOOD : (ws : List Move) (s : State) → Good s → Good (moves ws s)
      GOOD = keeps-all (λ s k → True-now s × Inside k (size us)) (λ s k (g , i) → g , larger-in k (bounds s) (size us) i (within s g))
        (λ s k q _ (g , i) → fst (by-client s q g) , i) (λ s k q _ (g , i) → fst (by-queue s q g) , i)

      -- The opening is such a state, if the pairs that were tested without a solve are empty.
      START : (zs : Hints n) → Empty meet number xs N zs → Good (begin zs)
      START zs e = Keeps.next-keeps C.ask-with C.bounds-with C.questions-with C.last-with period (λ s k → True-now s × Inside k (size us)) (λ s k (g , i) → g , larger-in k (bounds s) (size us) i (within s g))
          steps (with-counts t₀ 0 0 , certificate N t₀) (bounds (with-counts t₀ 0 0 , certificate N t₀)) (g₀ , within (with-counts t₀ 0 0 , certificate N t₀) g₀)
        where
        t₀ = with-zeros zs (fresh N)
        s₀ = zeros-sound xs zs e
        g₀ : True-now (with-counts t₀ 0 0 , certificate N t₀)
        g₀ = s₀ , certificate-true xs us U t₀ s₀

      -- So the number is between the limits after each history.
      AROUND : (zs : Hints n) → Empty meet number xs N zs → (ws : List Move) → Inside (best (client (moves ws (begin zs)))) (size us)
      AROUND zs e ws = snd (GOOD ws (begin zs) (START zs e))

      ------------------------------------------------------------------
      -- 5. Two histories from the same state

      ledger-in : State → Ledger n
      ledger-in s = ledger (fst (ledger-of (client s)))

      certificate-in : State → Certificate n
      certificate-in s = snd (ledger-of (client s))

      Ended : C.Client → Set
      Ended (C.done _ _)                  = ⊤
      Ended (C.waiting _ _ _ _ _ _ _ _) = ⊥

      Done : State → Set
      Done s = Ended (client s)

      private
        nothing-is : {u : Nat} → just u ≡ nothing → ⊥
        nothing-is ()

        -- A certificate that has the number keeps it.
        had-none : (l : Ledger n) (c : Certificate n) → number-of (up-to-date N l c) ≡ nothing → number-of c ≡ nothing
        had-none l (pairing _ _ _ _) _ = refl
        had-none l (adding _ _ _ _)  _ = refl
        had-none l (counted u)       ()
        had-none l (refused _)       _ = refl

        plain-limits : (s : T) → number-of (snd s) ≡ nothing → bounds s ≡ many-bounds which N (ledger (fst s))
        plain-limits (t , pairing _ _ _ _) _ = refl
        plain-limits (t , adding _ _ _ _)  _ = refl
        plain-limits (t , counted u)       ()
        plain-limits (t , refused _)       _ = refl

      -- A client that is done has read the limits of the ledger that it ends with, whoever paid for it.
      READ-LAST : (zs : Hints n) (ws : List Move) → Done (moves ws (begin zs)) → bounds (ledger-of (client (moves ws (begin zs)))) ⊒ best (client (moves ws (begin zs)))
      READ-LAST zs ws z = by (client (moves ws (begin zs))) z (LOOKED C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with ws (begin zs)
          (opened-looked C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with steps (with-counts (with-zeros zs (fresh N)) 0 0 , certificate N (with-zeros zs (fresh N)))))
        where
        by : (c : C.Client) → Ended c → Looked C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with c → bounds (ledger-of c) ⊒ best c
        by (C.done _ _)                  _ l = l
        by (C.waiting _ _ _ _ _ _ _ _) ()

      INCLUDED : (o : Side) → Allows o which → (s : State) → Good s → (ws vs : List Move) → bounds (ledger-of (client (moves vs s))) ⊒ best (client (moves vs s)) →
                 number-of (certificate-in (moves ws s)) ≡ nothing →
                 SamePairs (ledger-in s) (ledger-in (moves ws s)) → SamePairs (ledger-in (moves ws s)) (ledger-in (moves vs s)) →
                 ((a b c : Var n) → Has (ledger-in (moves ws s)) (triple a b c) → Has (ledger-in (moves vs s)) (triple a b c)) →
                 Worse o (best (client (moves ws s))) (best (client (moves vs s)))
      INCLUDED o allowed s g ws vs l no-sum e e′ h = snd end no-sum (learned-refl tA)
        where
        S₁  = moves ws s
        S₂  = moves vs s
        t₀ = ledger-in s
        tA = ledger-in S₁
        tB = ledger-in S₂
        w  = best (client S₂)
        as-much : Tells tA tB
        as-much = AS-MUCH tA tB (fst (fst (GOOD ws s g))) (fst (fst (GOOD vs s g))) e′ h

        -- The limits of each ledger that the first history has are no better than what the second one ends with.
        each-look : (t : Ledger n) → Sound xs t → Learned t₀ t → Learned t tA → Worse o (many-bounds which N t) w
        each-look t r p q = by (ledger-of (client S₂)) l (fst (GOOD vs s g)) as-much
          where
          then : (t₁ : Known n) (c : Certificate n) → many-bounds which N (ledger t₁) ⊒ w → Tells tA (ledger t₁) → Worse o (many-bounds which N t) w
          then t₁ c l m = worse-trans o (many-bounds which N t) (many-bounds which N (ledger t₁)) w
            (inside-of o which allowed N t (ledger t₁) (tells-trans t tA (ledger t₁) (between-them t₀ t tA p q e) m)) (as-worse o _ w l)
          by : (z : T) → bounds z ⊒ w → True-now z → Tells tA (ledger (fst z)) → Worse o (many-bounds which N t) w
          by (t₁ , c@(pairing _ _ _ _)) l _       m = then t₁ c l m
          by (t₁ , c@(adding _ _ _ _))  l _       m = then t₁ c l m
          by (t₁ , c@(refused _))       l _       m = then t₁ c l m
          by (t₁ , counted u)           l (_ , f) m = as-worse o _ w (⊒-trans (many-bounds which N t) (exactly u) w (subst (λ v → many-bounds which N t ⊒ exactly v) f (many-enclosed xs which t r (planned t) us U)) l)

        P : T → Limits → Set
        P z k = (True-now z × Learned t₀ (ledger (fst z))) × (number-of (snd z) ≡ nothing → Learned (ledger (fst z)) tA → Worse o k w)

        end : P (ledger-of (client S₁)) (best (client S₁))
        end = keeps-all P
          (λ z k ((f , p) , i) → (f , p) , λ m q → worse-both o k (bounds z) w (i m q) (subst (λ b → Worse o b w) (sym (plain-limits z m)) (each-look (ledger (fst z)) (fst f) p q)))
          (λ z k q _ ((f , p) , i) → let f′ , r = by-client z q f in (f′ , learned-trans t₀ (ledger (fst z)) (ledger (fst (C.solve-with z q))) p r)
            , λ m g → i (had-none _ (snd z) m) (learned-trans (ledger (fst z)) (ledger (fst (C.solve-with z q))) tA r g))
          (λ z k q _ ((f , p) , i) → let f′ , r = by-queue z q f in (f′ , learned-trans t₀ (ledger (fst z)) (ledger (fst (pay-with z q))) p r)
            , λ m g → i (had-none _ (snd z) m) (learned-trans (ledger (fst z)) (ledger (fst (pay-with z q))) tA r g))
          ws s ((fst g , learned-refl t₀) , λ _ _ → as-worse o (best (client s)) w (NARROWER C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with vs s))

------------------------------------------------------------------------
-- 6. CA27F's blocks

module OfBlocks (how : Kept-under) (which : Choice n) (g : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  open Grouped how which g joint tuples as (each tuples as) steps period

  after : List Move → State
  after ws = moves ws (begin (Zeros.proved way as tried))

  UNION-AROUND : (us : List (Val j)) → Lists (D.Some as) us → (ws : List Move) → let k = best (client (after ws)) in (lowest k ≤ size us) × (size us ≤ highest k)
  UNION-AROUND us U = Around.AROUND (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U steps period how which g (Zeros.proved way as tried) (zeros-empty way as tried)
