{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K, the theorems for CA34S's client with a queue of triples beside it. The client is used as it is.
--
-- * No two questions that are paid have the same members, for any turns, whatever is offered and in whatever order.
-- * The number of the union is always between the limits.
-- * A triple that is dropped is known: the ledger tells its exact number. If two of its members are known to share nothing, it
--   is free, whoever found that out.

module CA35K.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; smaller-greatest)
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
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA31E.Resume using (unasked)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; AllHave ; pairs-of ; zeros-known ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Escape using (answer ; known ; exactly)
open import CA32P.Right using (module Finish)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; ledger ; Asked ; plain ; question ; worth ; every ; module Answer ; bounds-of ; in-round ; one-then-tail) renaming (known to with-counts)
open import CA34H.Cliques using (Four)
open import CA34K.Key using (key)
open import CA34K.Once using (Each ; Different ; Law ; with-certificate)
open import CA34K.Right using (SameKey ; the-law)
open import CA34S.Certificate
open import CA34S.Right using (module Around″)
open import CA35K.Beside
open import CA35K.Paid
open import CA35K.Queue
open import CA35K.Record as Record using (Kept-under ; module Keep ; keep-has ; keep-keeps)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. The client and the queue

module Queued (how : Kept-under) (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  module C = Stopping which group meet number xs ns steps period

  -- An answer for the queue. The client's certificate is brought up to date with it, as after a solve of its own.
  pay-with : Known n × Certificate n → Asked n → Known n × Certificate n
  pay-with (t , c) q = by (Keep.keep how meet number xs ns t q)
    where
    by : Known n → Known n × Certificate n
    by t = t , up-to-date ns (ledger t) c

  open Two C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with public

  -- The triples of these groups of four, as they come
  all-of : List (Four n) → Turn
  all-of fs = offer (every plain (triples-of fs))

  -- Each set of members once
  once-each : List (Four n) → Turn
  once-each fs = offer (every plain (once (triples-of fs)))

  after : Hints n → List Turn → State
  after zs ws = run ws (alone (C.start zs))

  law : Law C.ask-with C.solve-with SameKey
  law = with-certificate (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period (Answer.learn meet number xs ns)
                         (λ t → up-to-date ns (ledger t)) number-of asks-for (the-law meet number xs ns)

  private
    leaves : (s : Known n × Certificate n) (q : Asked n) → Law.Settled law (pay-with s q) q
    leaves (t , _) q = keep-has how meet number xs ns t q

    keeps : (s : Known n × Certificate n) (q p : Asked n) → Law.Settled law s p → Law.Settled law (pay-with s q) p
    keeps (t , _) q p = keep-keeps how meet number xs ns t q (question p)

  -- A question is paid once, by the client or from the queue, in whatever order its members are.
  no-repeat : (zs : Hints n) (ws : List Turn) → Different SameKey (paid (after zs ws))
  no-repeat zs ws = paid-once-by-both C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with law leaves keeps ws (C.start zs)

  -- The same from any client on
  no-repeat-from : (c : C.Client) (ws : List Turn) → Different SameKey (paid (run ws (alone c)))
  no-repeat-from c ws = paid-once-by-both C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with law leaves keeps ws c

------------------------------------------------------------------------
-- 2. A triple is free if two of its members are known to share nothing.

private
  zero-first : (b : Nat) → smaller 0 b ≡ 0
  zero-first b = refl

  zero-second : (a : Nat) → smaller a 0 ≡ 0
  zero-second zero    = refl
  zero-second (suc a) = refl

  none-below : (a b : Nat) → b ≡ 0 → (a < b) ≡ false
  none-below a zero    e = refl
  none-below a (suc b) ()

  not-open : (a b : Bool) → a ≡ false → choose a (choose b false true) false ≡ false
  not-open true  b ()
  not-open false b e = refl

module _ (ns : Family Nat n) (t : Ledger n) where

  zero-frees : (a b c : Var n) → (high (look t a b) ≡ 0) ⊎ ((high (look t b c) ≡ 0) ⊎ (high (look t a c) ≡ 0)) → unasked ns t (triple a b c) ≡ false
  zero-frees a b c z = not-open _ _ (none-below (certain ns t a b c) _ (least z))
    where
    ab = high (look t a b)
    bc = high (look t b c)
    ac = high (look t a c)
    least : _ → smaller ab (smaller bc ac) ≡ 0
    least (inl z)       = trans (cong (λ v → smaller v (smaller bc ac)) z) refl
    least (inr (inl z)) = trans (cong (λ v → smaller ab (smaller v ac)) z) (zero-second ab)
    least (inr (inr z)) = trans (cong (λ v → smaller ab (smaller bc v)) z) (trans (cong (smaller ab) (zero-second bc)) (zero-second ab))

------------------------------------------------------------------------
-- 3. The limits

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two-tight d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside ; known-right)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open Around″ d Shows listed meet meet-exact number number-right using (Truth ; certificate-true ; up-to-date-true ; truth-still)

  private
    larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
    larger-least a b z p q = by (a ≤ᵇ b)
      where
      by : (d : Bool) → choose d b a ≤ z
      by true  = q
      by false = p

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs (each number xs) zs)
           (steps : List Step) (period : Maybe Nat) (how : Kept-under) (which : Choice n) (group : Nat) where
    private
      N = each number xs
    open Queued how which group meet number xs N steps period

    private
      t₀ = with-zeros zs (fresh N)
      s₀ = zeros-sound xs zs e

      Good-with : (Known n × Certificate n) → Limits → Set
      Good-with (t , c) k = (Sound xs (ledger t) × Truth xs us U (ledger t) c) × Inside k (size us)

      within : (t : Known n) (c : Certificate n) → Sound xs (ledger t) → Truth xs us U (ledger t) c → Inside (C.bounds-with (t , c)) (size us)
      within t (pairing _ _ _ _) s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
      within t (adding _ _ _ _)  s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
      within t (counted u)       s h = subst (λ v → Inside (exactly v) (size us)) h (≤-refl (size us) , ≤-refl (size us))
      within t (refused _)       s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U

      checked : (s : Known n × Certificate n) (k : Limits) → Good-with s k → Good-with s (narrower k (C.bounds-with s))
      checked (t , c) k (g@(s , h) , l , m) = g , larger-least (lowest k) (lowest (C.bounds-with (t , c))) (size us) l (fst i) , smaller-greatest (highest k) (highest (C.bounds-with (t , c))) (size us) m (snd i)
        where
        i = within t c s h

      after-answer : (s : Known n × Certificate n) (k : Limits) (q : Asked n) → C.ask-with s q ≡ true → Good-with s k → Good-with (C.solve-with s q) k
      after-answer (t , c) k q _ ((s , h) , i) = (s′ , up-to-date-true xs us U (ledger t′) s′ c (subst (λ l → Truth xs us U l c) (sym is) (truth-still xs us U (ledger t) (question q) c h))) , i
        where
        t′ = Answer.learn meet number xs N t q
        is = learns meet number xs N t q
        s′ = subst (Sound xs) (sym is) (solved-sound xs (ledger t) (question q) s)

      -- The same for the queue. Under how many orders an answer is kept doesn't matter for this.
      after-queue : (s : Known n × Certificate n) (k : Limits) (q : Asked n) → C.ask-with s q ≡ true → Good-with s k → Good-with (pay-with s q) k
      after-queue (t , c) k q _ (g , i) = (fst g′ , up-to-date-true xs us U (ledger t′) (fst g′) c (snd g′)) , i
        where
        t′ = Keep.keep how meet number xs N t q
        g′ : Sound xs (ledger t′) × Truth xs us U (ledger t′) c
        g′ = each-answer how xs (λ l → Sound xs l × Truth xs us U l c) (λ l q (s , h) → solved-sound xs l q s , truth-still xs us U l q c h) t q g

      good-after : (ws : List Turn) → Good-with (ledger-of (client (after zs ws))) (best (client (after zs ws)))
      good-after ws = run-keeps C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with pay-with Good-with checked after-answer after-queue ws (alone (C.start zs))
        (Keeps.next-keeps C.ask-with C.bounds-with C.questions-with C.last-with period Good-with checked steps (with-counts t₀ 0 0 , certificate N t₀) (C.bounds-with (with-counts t₀ 0 0 , certificate N t₀))
          ((s₀ , certificate-true xs us U t₀ s₀) , within (with-counts t₀ 0 0) (certificate N t₀) s₀ (certificate-true xs us U t₀ s₀)))

    -- Whoever paid for what
    around : (ws : List Turn) → Inside (best (client (after zs ws))) (size us)
    around ws = snd (good-after ws)

    -- A question that isn't worth a solve, though the number isn't known: the ledger has its answer.
    dropped-known : (ws : List Turn) (q : Question n) → let t , c = ledger-of (client (after zs ws)) in
                    number-of c ≡ nothing → C.ask-with (t , c) (plain q) ≡ false → known N (ledger t) q ≡ answer meet number xs q
    dropped-known ws q m f = known-right xs (ledger (fst (ledger-of (client (after zs ws))))) q (fst (fst (good-after ws))) (not-known _ _ m f)
      where
      not-known : (m : Maybe Nat) (b : Bool) → m ≡ nothing → C.unless-known m b ≡ false → b ≡ false
      not-known nothing  b _ f = f
      not-known (just _) b ()

------------------------------------------------------------------------
-- 4. CA27F's blocks

module _ (how : Kept-under) (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  open Queued how which group joint tuples as (each tuples as) steps period

  blocks-after : List Turn → State
  blocks-after = after (Zeros.proved way as tried)

  blocks-pay-once : (ws : List Turn) → Different SameKey (paid (blocks-after ws))
  blocks-pay-once = no-repeat (Zeros.proved way as tried)

  union-around : (us : List (Val j)) → Lists (D.Some as) us → (ws : List Turn) → let k = best (client (blocks-after ws)) in (lowest k ≤ size us) × (size us ≤ highest k)
  union-around us U = Around.around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U (zeros way as tried) (zeros-empty way as tried) steps period how which group
