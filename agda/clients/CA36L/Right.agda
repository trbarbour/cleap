{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, the theorems for the client and the queue.
--
-- * With one entry for each triple they do exactly what they do with CA35K's six: the same payments in the same order, the same limits, and the same
--   solves back, for all turns.
-- * There is one entry for each triple at any time, and nothing is paid twice.
-- * The number of the union is between the limits, also from an imported ledger on. A right ledger is never refused.

module CA36L.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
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
open import CA30E.Orders using (at-each)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question ; pair ; triple ; open-question)
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA31E.Once using (Has)
open import CA31E.Resume using (answered)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Escape using (exactly)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA32P.Right using (module Finish)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; plain ; wanted ; question ; worth ; still-wanted ; promised ; since-look ; bounds-of ; in-round ; one-then-tail)
open import CA34K.Key using (key ; by-key₃)
open import CA34K.Once using (Different ; Law ; with-certificate)
open import CA34K.Right using (SameKey ; the-law)
open import CA34S.Certificate
open import CA34S.Right using (module Around″)
open import CA35K.Paid using (paid-once-by-both ; run-keeps)
open import CA35K.Record as Record using (all-orders ; store-has ; store-keeps ; keep-has ; keep-keeps ; module Keep)
open import CA36L.Client
open import CA36L.Entries
open import CA36L.Follows using (opened-same ; module Same) renaming (image to image-of ; client-image to client-of ; turns-image to turns-of ; best-image to best-of)
open import CA36L.Import
open import CA36L.Imported
open import CA36L.Same

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. One answer

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Answers meet number xs ns

  -- What the readers see after an answer is what they would see by CA35K's rule.
  answer-same : (s : Slim n) (q : Asked n) → seen (put-answer s q) ≡ by-six (seen s) q
  answer-same s (plain (pair a b))     = cong (λ l → known l (rest s) (since s)) (pair-seen s a b (number (meet (at xs a) (at xs b))))
  answer-same s (plain (triple a b c)) = cong (λ l → known l (rest s) (since s)) (triple-seen s a b c (count (a , b , c)) (rest s) (since s))
  answer-same s (wanted r k a b c)     = cong (λ l → known l (promised (rest s) r - (count (a , b , c) - k)) (since-look r)) (triple-seen s a b c (count (a , b , c)) (promised (rest s) r - (count (a , b , c) - k)) (since-look r))

  -- For a question from the queue that rule is CA35K's own function.
  queue-rule : (t : Known n) (q : Question n) → by-six t (plain q) ≡ Keep.keep all-orders meet number xs ns t (plain q)
  queue-rule t q = refl

  -- As far as the ledger goes, the client's own triples are like those from the queue.
  six-ledger : (t : Known n) (q : Asked n) → ledger (by-six t q) ≡ ledger (Keep.keep all-orders meet number xs ns t (plain (question q)))
  six-ledger t (plain _)          = refl
  six-ledger t (wanted _ _ a b c) = refl

  six-law : Law (worth ns) by-six SameKey
  six-law = record
    { Settled = λ t p → Has (ledger t) (question p)
    ; settles = λ t q → subst (λ l → Has l (question q)) (sym (six-ledger t q)) (keep-has all-orders meet number xs ns t (plain (question q)))
    ; still   = λ t q p h → subst (λ l → Has l (question p)) (sym (six-ledger t q)) (keep-keeps all-orders meet number xs ns t (plain (question q)) (question p) h)
    ; closed  = Law.closed (the-law meet number xs ns) }

-- A ledger without triples is seen as it is.
fresh-seen : (ns : Family Nat n) (zs : Hints n) → read-out (with-zeros zs (fresh ns)) [] ≡ with-zeros zs (fresh ns)
fresh-seen ns zs = trans (read-same (with-zeros zs (fresh ns)) []) (trans (zeros-on zs (fresh ns)) (cong (with-zeros zs) (all-cells _ _ λ x y → trans (look-seen (fresh ns) [] x y) (empty x y))))
  where
  zeros-on : (zs : Hints _) (t : Ledger _) → expanded (with-zeros zs t) [] ≡ with-zeros zs (expanded t [])
  zeros-on []             t = refl
  zeros-on ((a , b) ∷ zs) t = trans (zeros-on zs (pair-solved t a b 0)) (cong (with-zeros zs) (sym (pair-stored t [] a b 0)))
  empty : (x y : Var _) → cell (low (look (fresh ns) x y)) (high (look (fresh ns) x y)) [] ≡ look (fresh ns) x y
  empty x y = trans (cong (λ c → cell (low c) (high c) []) is) (sym is)
    where
    is : look (fresh ns) x y ≡ cell 0 _ []
    is = trans (cong (λ row → at row y) (at-each (λ x → each (λ y → cell 0 _ []) ns) ns x)) (at-each (λ y → cell 0 _ []) ns y)

------------------------------------------------------------------------
-- 2. All turns

module _ (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Answers meet number xs ns
  private
    module C = Stopping which group meet number xs ns steps period
    module O = One which group meet number xs ns steps period
    module S = Six which group meet number xs ns steps period

  kept-same : (s : O.Kept) (q : Asked n) → O.as-known (O.keep-one s q) ≡ S.keep-six (O.as-known s) q
  kept-same (s , c) q = cong (λ t → t , up-to-date ns (ledger t) c) (answer-same meet number xs ns s q)

  image : O.State → S.State
  image = image-of O.as-known C.ask-with C.bounds-with C.questions-with C.last-with period S.keep-six S.keep-six O.keep-one O.keep-one

  turns : List O.Turn → List S.Turn
  turns = turns-of O.as-known C.ask-with C.bounds-with C.questions-with C.last-with period S.keep-six S.keep-six O.keep-one O.keep-one

  private
    module F = Same O.as-known C.ask-with C.bounds-with C.questions-with C.last-with period S.keep-six S.keep-six O.keep-one O.keep-one kept-same kept-same

  -- From any ledger with one entry for each triple
  same-from : (s : O.State) (ws : List O.Turn) → image (O.run ws s) ≡ S.run (turns ws) (image s)
  same-from s ws = F.run-same ws s

  same-run : (zs : Hints n) (ws : List O.Turn) → image (O.run ws (O.start zs)) ≡ S.run (turns ws) (S.start zs)
  same-run zs ws = trans (same-from (O.start zs) ws) (cong (S.run (turns ws)) start-same)
    where
    t = with-zeros zs (fresh ns)
    start-same : image (O.start zs) ≡ S.start zs
    start-same = trans (cong S.alone (opened-same O.as-known C.ask-with C.bounds-with C.questions-with C.last-with period S.keep-six S.keep-six O.keep-one O.keep-one steps (slim t [] 0 0 , certificate ns (read-out t []))))
                       (cong (λ t → S.alone (S.opened steps (known t 0 0 , certificate ns t))) (fresh-seen ns zs))

  -- So the same is paid, with the same limits and the same solves back.
  same-payments : (zs : Hints n) (ws : List O.Turn) → O.paid (O.run ws (O.start zs)) ≡ S.paid (S.run (turns ws) (S.start zs))
  same-payments zs ws = cong S.paid (same-run zs ws)

  same-limits : (zs : Hints n) (ws : List O.Turn) → O.best (O.client (O.run ws (O.start zs))) ≡ S.best (S.client (S.run (turns ws) (S.start zs)))
  same-limits zs ws = trans (sym (best-of O.as-known C.ask-with C.bounds-with C.questions-with C.last-with period S.keep-six S.keep-six O.keep-one O.keep-one (O.client (O.run ws (O.start zs))))) (cong (λ s → S.best (S.client s)) (same-run zs ws))

  same-returned : (zs : Hints n) (ws : List O.Turn) → O.returned (O.run ws (O.start zs)) ≡ S.returned (S.run (turns ws) (S.start zs))
  same-returned zs ws = cong S.returned (same-run zs ws)

  ----------------------------------------------------------------------
  -- 3. Nothing twice

  no-repeat : (zs : Hints n) (ws : List O.Turn) → Different SameKey (O.paid (O.run ws (O.start zs)))
  no-repeat zs ws = subst (Different SameKey) (sym (same-payments zs ws))
    (paid-once-by-both C.ask-with C.bounds-with C.questions-with C.last-with period S.keep-six S.keep-six law (Law.settles law) (Law.still law) (turns ws)
      (S.client (S.start zs)))
    where
    law : Law C.ask-with S.keep-six SameKey
    law = with-certificate (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period by-six
                           (λ t → up-to-date ns (ledger t)) number-of asks-for (six-law meet number xs ns)

  Once : Slim n → Set
  Once s = Different (λ e f → fst e ≡ fst f) (entries s)

  private
    if-asked : (m : Maybe Nat) (b : Bool) → C.unless-known m b ≡ true → b ≡ true
    if-asked nothing  b o = o
    if-asked (just _) b ()

    not-answered : (b c : Bool) → choose b (choose c false true) false ≡ true → c ≡ false
    not-answered true  true  ()
    not-answered true  false o = refl
    not-answered false c     ()

    put-once : (s : Slim n) (q : Asked n) → worth ns (seen s) q ≡ true → Once s → Once (put-answer s q)
    put-once s (plain (pair a b))     o h = h
    put-once s (plain (triple a b c)) o h = new-once (in-order (a , b , c)) (count (a , b , c)) (entries s) (not-found s a b c (not-answered (open-question ns (ledger (seen s)) (triple a b c)) (answered (ledger (seen s)) (triple a b c)) o)) h
    put-once s (wanted r k a b c)     o h = new-once (in-order (a , b , c)) (count (a , b , c)) (entries s) (not-found s a b c (not-answered (still-wanted (rest s) (since s) r) (answered (ledger (seen s)) (triple a b c)) o)) h

  -- At any time there is one entry for each triple.
  one-each : (s : Slim n) → Once s → (ws : List O.Turn) → Once (fst (O.ledger-of (O.client (O.run ws (O.start-from s)))))
  one-each s h ws = run-keeps (λ s → C.ask-with (O.as-known s)) (λ s → C.bounds-with (O.as-known s)) (λ r s → C.questions-with r (O.as-known s)) (λ s → C.last-with (O.as-known s)) period O.keep-one O.keep-one
    Good (λ _ _ g → g) after after ws (O.start-from s)
    (Keeps.next-keeps (λ s → C.ask-with (O.as-known s)) (λ s → C.bounds-with (O.as-known s)) (λ r s → C.questions-with r (O.as-known s)) (λ s → C.last-with (O.as-known s)) period
      Good (λ _ _ g → g) steps s₀ (C.bounds-with (O.as-known s₀)) h)
    where
    s₀ : O.Kept
    s₀ = s , certificate ns (ledger (seen s))
    Good : O.Kept → Limits → Set
    Good (s , _) _ = Once s
    after : (w : O.Kept) (k : Limits) (q : Asked n) → C.ask-with (O.as-known w) q ≡ true → Good w k → Good (O.keep-one w q) k
    after (s , c) k q o g = put-once s q (if-asked (number-of c) (worth ns (seen s) q) o) g

------------------------------------------------------------------------
-- 4. The number of the union

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two-tight d Shows listed meet meet-exact number number-right using (Sound ; Above ; solved-sound)
  open Enclosed d Shows listed meet meet-exact number number-right using (Sure)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open Around″ d Shows listed meet meet-exact number number-right using (Truth ; certificate-true ; up-to-date-true ; truth-still)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number)

  private
    ≤-antisym : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
    ≤-antisym zero    zero    _ _ = refl
    ≤-antisym zero    (suc b) _ ()
    ≤-antisym (suc a) zero    ()
    ≤-antisym (suc a) (suc b) p q = cong suc (≤-antisym a b p q)

    larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
    larger-least a b z p q = by (a ≤ᵇ b)
      where
      by : (d : Bool) → choose d b a ≤ z
      by true  = q
      by false = p

  module _ {n : Nat} (xs : Family X n) where
    private
      N = each number xs

      of : (a b c : Var n) → Nat
      of a b c = number (meet (meet (at xs a) (at xs b)) (at xs c))

      -- The number of a triple depends on its key only.
      of-key : (a b c d e f : Var n) → key (triple a b c) ≡ key (triple d e f) → of a b c ≡ of d e f
      of-key = by-key₃ of (λ a b c → same-number _ _ λ v → front (at xs b) (at xs a) (at xs c) v , front (at xs a) (at xs b) (at xs c) v)
                          (λ a b c → same-number _ _ λ v → back (at xs a) (at xs c) (at xs b) v , back (at xs a) (at xs b) (at xs c) v)
        where
        front : (x y z : X) (v : A) → Shows (meet (meet x y) z) v → Shows (meet (meet y x) z) v
        front x y z v s = let s′ , r = fst (meet-exact (meet x y) z v) s ; p , q = fst (meet-exact x y v) s′ in snd (meet-exact (meet y x) z v) (snd (meet-exact y x v) (q , p) , r)
        back : (x y z : X) (v : A) → Shows (meet (meet x y) z) v → Shows (meet (meet x z) y) v
        back x y z v s = let s′ , r = fst (meet-exact (meet x y) z v) s ; p , q = fst (meet-exact x y v) s′ in snd (meet-exact (meet x z) y v) (snd (meet-exact x z v) (p , r) , q)

      -- A right ledger has the exact number of each triple that it has stored.
      stored-exact : (t : Ledger n) → Sound xs t → (a b c : Var n) (v : Nat) → Stored t (a , b , c) v → v ≡ of a b c
      stored-exact t (r , h) a b c v m = at-one (thirds (look t b c)) (snd (snd (r b c))) (h b c) m
        where
        at-one : (ts : List (Var n × Nat)) → Sure xs b c ts → Above xs b c ts → (a , v) ∈ ts → v ≡ of a b c
        at-one ((d , w) ∷ ts) (p , _) (q , _) (inl e) = subst (λ (a , v) → v ≡ of a b c) e (≤-antisym w (of d b c) p q)
        at-one (_ ∷ ts)       (_ , p) (_ , q) (inr m) = at-one ts p q m

    -- So it doesn't contradict itself, and its import isn't refused.
    right-consistent : (t : Ledger n) → Sound xs t → Consistent t
    right-consistent t s (a , b , c) (d , e , f) v w m l k = trans (stored-exact t s a b c v m) (trans (of-key a b c d e f k) (sym (stored-exact t s d e f w l)))

    -- And what is imported from it is right.
    import-sound : (t : Ledger n) → Sound xs t → (s : Slim n) → Same-answers t s → Sound xs (ledger (seen s))
    import-sound t (r , h) s a = (λ b c → subst (_≤ number (meet (at xs b) (at xs c))) (sym (lows a b c)) (fst (r b c)) , (subst (number (meet (at xs b) (at xs c)) ≤_) (sym (highs a b c)) (fst (snd (r b c))) , sure b c _ (λ d v m → m)))
                               , λ b c → above b c _ (λ d v m → m)
      where
      exact : (d b c : Var n) (v : Nat) → Stored (ledger (seen s)) (d , b , c) v → v ≡ of d b c
      exact d b c v m = let (e , f , g) , l , k = no-other a (d , b , c) v m in trans (stored-exact t (r , h) e f g v l) (of-key e f g d b c k)
      sure : (b c : Var n) (ts : List (Var n × Nat)) → ((d : Var n) (v : Nat) → (d , v) ∈ ts → Stored (ledger (seen s)) (d , b , c) v) → Sure xs b c ts
      sure b c []             _ = tt
      sure b c ((d , v) ∷ ts) m = subst (_≤ of d b c) (sym (exact d b c v (m d v (inl refl)))) (≤-refl (of d b c)) , sure b c ts (λ d v l → m d v (inr l))
      above : (b c : Var n) (ts : List (Var n × Nat)) → ((d : Var n) (v : Nat) → (d , v) ∈ ts → Stored (ledger (seen s)) (d , b , c) v) → Above xs b c ts
      above b c []             _ = tt
      above b c ((d , v) ∷ ts) m = subst (of d b c ≤_) (sym (exact d b c v (m d v (inl refl)))) (≤-refl (of d b c)) , above b c ts (λ d v l → m d v (inr l))

    module _ (us : List A) (U : Listing d (Some xs) us) (which : Choice n) (group : Nat) (steps : List Step) (period : Maybe Nat) where
      private
        module C = Stopping which group meet number xs N steps period
        module O = One which group meet number xs N steps period
        open Answers meet number xs N

        Good : O.Kept → Limits → Set
        Good (s , c) k = (Sound xs (ledger (seen s)) × Truth xs us U (ledger (seen s)) c) × Inside k (size us)

        within : (t : Known n) (c : Certificate n) → Sound xs (ledger t) → Truth xs us U (ledger t) c → Inside (C.bounds-with (t , c)) (size us)
        within t (pairing _ _ _ _) s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
        within t (adding _ _ _ _)  s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
        within t (counted u)       s h = subst (λ v → Inside (exactly v) (size us)) h (≤-refl (size us) , ≤-refl (size us))
        within t (refused _)       s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U

        checked : (w : O.Kept) (k : Limits) → Good w k → Good w (narrower k (C.bounds-with (O.as-known w)))
        checked (t , c) k (g@(s , h) , l , m) = g , larger-least (lowest k) (lowest b) (size us) l (fst i) , smaller-greatest (highest k) (highest b) (size us) m (snd i)
          where
          b = C.bounds-with (seen t , c)
          i = within (seen t) c s h

        after : (w : O.Kept) (k : Limits) (q : Asked n) → C.ask-with (O.as-known w) q ≡ true → Good w k → Good (O.keep-one w q) k
        after (t , c) k q _ (g , i) = (fst g′ , up-to-date-true xs us U (ledger (seen (put-answer t q))) (fst g′) c (snd g′)) , i
          where
          is : ledger (seen (put-answer t q)) ≡ ledger (Keep.keep all-orders meet number xs N (seen t) (plain (question q)))
          is = trans (cong ledger (answer-same meet number xs N t q)) (six-ledger meet number xs N (seen t) q)
          Both : Ledger n → Set
          Both l = Sound xs l × Truth xs us U l c
          g′ : Both (ledger (seen (put-answer t q)))
          g′ = subst Both (sym is) (each-answer all-orders xs Both (λ l q (s , h) → solved-sound xs l q s , truth-still xs us U l q c h) (seen t) (plain (question q)) g)

      -- From any right ledger with one entry for each triple, for all turns
      around-from : (s : Slim n) → Sound xs (ledger (seen s)) → (ws : List O.Turn) → Inside (O.best (O.client (O.run ws (O.start-from s)))) (size us)
      around-from s g ws = snd (run-keeps (λ s → C.ask-with (O.as-known s)) (λ s → C.bounds-with (O.as-known s)) (λ r s → C.questions-with r (O.as-known s)) (λ s → C.last-with (O.as-known s)) period O.keep-one O.keep-one
        Good checked after after ws (O.start-from s)
        (Keeps.next-keeps (λ s → C.ask-with (O.as-known s)) (λ s → C.bounds-with (O.as-known s)) (λ r s → C.questions-with r (O.as-known s)) (λ s → C.last-with (O.as-known s)) period
          Good checked steps s₀ (C.bounds-with (O.as-known s₀)) ((g , true-at) , within (seen s) (snd s₀) g true-at)))
        where
        s₀ : O.Kept
        s₀ = s , certificate N (ledger (seen s))
        true-at : Truth xs us U (ledger (seen s)) (snd s₀)
        true-at = certificate-true xs us U (ledger (seen s)) g

      around : (zs : Hints n) → Empty meet number xs N zs → (ws : List O.Turn) → Inside (O.best (O.client (O.run ws (O.start zs)))) (size us)
      around zs e = around-from (slim (with-zeros zs (fresh N)) [] 0 0) (subst (Sound xs) (sym (fresh-seen N zs)) (zeros-sound xs zs e))

------------------------------------------------------------------------
-- 5. CA27F's blocks

module _ (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where
  private
    module O = One which group joint tuples as (each tuples as) steps period

  blocks-after : List O.Turn → O.State
  blocks-after ws = O.run ws (O.start (Zeros.proved way as tried))

  blocks-pay-once : (ws : List O.Turn) → Different SameKey (O.paid (blocks-after ws))
  blocks-pay-once = no-repeat which group joint tuples as (each tuples as) steps period (Zeros.proved way as tried)

  union-around : (us : List (Val j)) → Lists (D.Some as) us → (ws : List O.Turn) → let k = O.best (O.client (blocks-after ws)) in (lowest k ≤ size us) × (size us ≤ highest k)
  union-around us U = Around.around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U which group steps period (zeros way as tried) (zeros-empty way as tried)
