{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35H, the theorems. After any solves, in any order, the certificate that was carried along and the verdict made afresh
-- agree as `Observed.Agree` says (3). So they have the same number, or neither has one (4). This holds after all parts of CA34S's
-- client (5). With two members they say the same in full (6). `Controls` has three members for which they don't.
module CA35H.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose ; smaller ; smaller-fits ; smaller-greatest ; +-zero ; _≤ᵇ_ ; Means ; tested)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone ; same)
open import CA30R.Ledger
open import CA30R.Right using (change-cell-keeps)
open import CA30E.OfBlocks using () renaming (module Limits to Sides)
open import CA30R.Spend using (Question ; pair ; triple ; open-question ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Once using (has-still)
open import CA31E.Resume using (unasked ; answered ; is-third ; _or_ ; _and-not_)
open import CA31E.Splits using (sum)
open import CA31P.Hints using (Hints)
open import CA31R.Splits
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (Empty ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Escape using (answer)
open import CA33D.Classes using (is-zero ; Reading ; reading ; missing ; read ; one-more-read ; all-singles)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; ledger ; question ; worth ; module Answer ; bounds-of ; in-round ; one-then-tail) renaming (known to with-ledger)
open import CA34H.Cliques
open import CA34H.Right using (module Certain)
open import CA34S.Certificate
open import CA34S.Right using (InOrder ; Picked ; Couple ; Together ; Fit ; whole-fits ; Six ; module Around″)
open import CA35H.Observed

private variable
  A : Set
  d j m n : Nat

private
  differ : {A : Set} → true ≡ false → A
  differ ()

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    ()
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less zero    (suc b) ()
  not-less (suc a) (suc b) e = not-less a b e

  isn't-less : (a b : Nat) → b ≤ a → (a < b) ≡ false
  isn't-less a       zero    _ = refl
  isn't-less zero    (suc b) ()
  isn't-less (suc a) (suc b) p = isn't-less a b p

  -- A pair without an answer has a high number.
  something : (a b : Nat) → (a < b) ≡ true → is-zero b ≡ false
  something a       zero    ()
  something a       (suc b) _ = refl

  larger-left : (a b : Nat) → a ≤ larger a b
  larger-left a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (c : Bool) → Means a b c → a ≤ choose c b a
    by true  p = p
    by false _ = ≤-refl a

  larger-right : (a b : Nat) → b ≤ larger a b
  larger-right a b = by (a ≤ᵇ b) (tested a b)
    where
    above : (b : Nat) → b ≤ suc b
    above zero    = tt
    above (suc b) = above b
    by : (c : Bool) → Means a b c → b ≤ choose c b a
    by true  _ = ≤-refl b
    by false p = ≤-trans b (suc b) a (above b) p

  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → choose c b a ≤ z
    by true  = q
    by false = p

  larger-more : (a b c e : Nat) → a ≤ c → b ≤ e → larger a b ≤ larger c e
  larger-more a b c e p q = larger-least a b (larger c e) (≤-trans a c (larger c e) p (larger-left c e)) (≤-trans b e (larger c e) q (larger-right c e))

  smaller-more : (a b c e : Nat) → a ≤ c → b ≤ e → smaller a b ≤ smaller c e
  smaller-more a b c e p q = smaller-greatest c e (smaller a b) (≤-trans (smaller a b) a c (fst s) p) (≤-trans (smaller a b) b e (snd s) q)
    where
    s = smaller-fits a b (smaller a b) (≤-refl (smaller a b))

  sum-more : (a b c e : Nat) → a ≤ c → b ≤ e → a + b ≤ c + e
  sum-more zero    b zero    e _ q = q
  sum-more zero    b (suc c) e p q = ≤-trans b (c + e) (suc (c + e)) (sum-more zero b c e tt q) (above (c + e))
    where
    above : (b : Nat) → b ≤ suc b
    above zero    = tt
    above (suc b) = above b
  sum-more (suc a) b zero    e ()
  sum-more (suc a) b (suc c) e p q = sum-more a b c e p q

  minus-more : (a b k : Nat) → a ≤ b → (a - k) ≤ (b - k)
  minus-more a       b       zero    p = p
  minus-more zero    zero    (suc k) p = tt
  minus-more zero    (suc b) (suc k) p = tt
  minus-more (suc a) zero    (suc k) ()
  minus-more (suc a) (suc b) (suc k) p = minus-more a b k p

------------------------------------------------------------------------
-- 1. Names in order, and the groups of the ledger

private
  without-second : (x z : A) (xs ys : List A) → InOrder (x ∷ z ∷ xs) ys → InOrder (x ∷ xs) ys
  without-first  : (x : A) (xs ys : List A) → InOrder (x ∷ xs) ys → InOrder xs ys
  without-first x []        ys       h             = tt
  without-first x (z ∷ xs)  []       ()
  without-first x (z ∷ xs)  (y ∷ ys) (inl (_ , h)) = inr h
  without-first x (z ∷ xs)  (y ∷ ys) (inr h)       = inr (without-first x (z ∷ xs) ys h)
  without-second x z xs []       ()
  without-second x z xs (y ∷ ys) (inl (e , h)) = inl (e , without-first z xs ys h)
  without-second x z xs (y ∷ ys) (inr h)       = inr (without-second x z xs ys h)

  is-in : (z : A) (ys : List A) → InOrder (z ∷ []) ys → z ∈ ys
  is-in z []       ()
  is-in z (y ∷ ys) (inl (e , _)) = inl e
  is-in z (y ∷ ys) (inr h)       = inr (is-in z ys h)

  stands : (z : A) (ys : List A) → z ∈ ys → InOrder (z ∷ []) ys
  stands z (y ∷ ys) (inl e) = inl (e , tt)
  stands z (y ∷ ys) (inr p) = inr (stands z ys p)

  couple-seen : (seen : List (Couple n)) (ms : List (Var n)) → Together seen ms → (m i : Var n) → InOrder (i ∷ m ∷ []) ms → (m , i) ∈ seen
  couple-seen seen []       _        m i ()
  couple-seen seen (i ∷ ms) (h , _)  m _ (inl (refl , p)) = h m (is-in m ms p)
  couple-seen seen (_ ∷ ms) (_ , hs) m i (inr p)          = couple-seen seen ms hs m i p

  -- Of a list of three or more, what stands further in stays in its order.
  near-in : (t : Ledger n) (i : Var n) (ks ms : List (Var n)) → InOrder ks (near t i ms) → InOrder ks ms
  near-in t i []       ms       h = tt
  near-in t i (k ∷ ks) []       ()
  near-in t i (k ∷ ks) (m ∷ ms) h = by (apart t m i) h
    where
    by : (b : Bool) → InOrder (k ∷ ks) (choose b (near t i ms) (m ∷ near t i ms)) → InOrder (k ∷ ks) (m ∷ ms)
    by true  h             = inr (near-in t i (k ∷ ks) ms h)
    by false (inl (e , h)) = inl (e , near-in t i ks ms h)
    by false (inr h)       = inr (near-in t i (k ∷ ks) ms h)

  -- Those that aren't apart from i are among its neighbours, in the same order.
  stays-near : (t : Ledger n) (i : Var n) (ks ms : List (Var n)) → ((k : Var n) → k ∈ ks → apart t k i ≡ false) → InOrder ks ms → InOrder ks (near t i ms)
  stays-near t i []       ms       g h = tt
  stays-near t i (k ∷ ks) []       g ()
  stays-near t i (k ∷ ks) (m ∷ ms) g (inl (refl , h)) = subst (λ b → InOrder (k ∷ ks) (choose b (near t i ms) (m ∷ near t i ms))) (sym (g k (inl refl))) (inl (refl , stays-near t i ks ms (λ k p → g k (inr p)) h))
  stays-near t i (k ∷ ks) (m ∷ ms) g (inr h)          = by (apart t m i)
    where
    later = stays-near t i (k ∷ ks) ms g h
    by : (b : Bool) → InOrder (k ∷ ks) (choose b (near t i ms) (m ∷ near t i ms))
    by true  = later
    by false = inr later

  -- Two ledgers with the same neighbours have the same groups.
  Alike-on : Ledger n → Ledger n → List (Var n) → Set
  Alike-on {n} t t′ ms = (m i : Var n) → InOrder (i ∷ m ∷ []) ms → apart t m i ≡ apart t′ m i

  same-near : (t t′ : Ledger n) (i : Var n) (ms : List (Var n)) → ((m : Var n) → m ∈ ms → apart t m i ≡ apart t′ m i) → near t i ms ≡ near t′ i ms
  same-near t t′ i []       h = refl
  same-near t t′ i (m ∷ ms) h = trans (cong (λ b → choose b (near t i ms) (m ∷ near t i ms)) (h m (inl refl)))
                                      (cong (λ ns → choose (apart t′ m i) ns (m ∷ ns)) (same-near t t′ i ms (λ m p → h m (inr p))))

  same-groups : (t t′ : Ledger n) (d : Nat) (ms : List (Var n)) → Alike-on t t′ ms → groups t d ms ≡ groups t′ d ms
  same-groups t t′ zero    ms       h = refl
  same-groups t t′ (suc d) []       h = refl
  same-groups t t′ (suc d) (i ∷ ms) h = two (trans (same-groups t t′ d (near t i ms) (λ m k o → h m k (inr (near-in t i (k ∷ m ∷ []) ms o))))
                                                   (cong (groups t′ d) (same-near t t′ i ms (λ m p → h m i (inl (refl , stands m ms p))))))
                                            (same-groups t t′ (suc d) ms (λ m k o → h m k (inr o)))
    where
    two : {x y : Groups d (Var _)} {xs ys : Groups (suc d) (Var _)} → x ≡ y → xs ≡ ys → _≡_ {A = Groups (suc d) (Var _)} ((i , x) ∷ xs) ((i , y) ∷ ys)
    two refl refl = refl

  -- What holds for two names in order, holds for all pairs of the groups.
  AllOf : (Question n → Set) → List (Question n) → Set
  AllOf P []       = ⊤
  AllOf P (q ∷ qs) = P q × AllOf P qs

  all-++ : (P : Question n → Set) (qs rs : List (Question n)) → AllOf P qs → AllOf P rs → AllOf P (qs ++ rs)
  all-++ P []       rs _        k = k
  all-++ P (q ∷ qs) rs (h , hs) k = h , all-++ P qs rs hs k

  all-pairs : (P : Question n → Set) (t : Ledger n) (ms : List (Var n)) → ((m i : Var n) → InOrder (i ∷ m ∷ []) ms → P (pair m i)) → AllOf P (pairs-in (groups t (suc (suc d)) ms))
  all-pairs         P t []       h = tt
  all-pairs {d = d} P t (i ∷ ms) h = all-++ P (ends (λ m → pair m i) (groups t (suc d) (near t i ms))) _
    (with-one (near t i ms) (λ m o → h m i (inl (refl , near-in t i (m ∷ []) ms o)))) (all-pairs P t ms (λ m k o → h m k (inr o)))
    where
    with-one : (ks : List (Var _)) → ((m : Var _) → InOrder (m ∷ []) ks → P (pair m i)) → AllOf P (ends (λ m → pair m i) (groups t (suc d) ks))
    with-one []       h = tt
    with-one (k ∷ ks) h = h k (inl (refl , tt)) , with-one ks (λ m o → h m (inr o))

  -- Members in order that aren't apart are found.
  end-there : {B : Set} (f : Var n → B) (t : Ledger n) (ms : List (Var n)) (m : Var n) → InOrder (m ∷ []) ms → f m ∈ ends f (groups t (suc d) ms)
  end-there f t []       m ()
  end-there f t (k ∷ ms) m (inl (refl , _)) = inl refl
  end-there f t (k ∷ ms) m (inr o)          = inr (end-there f t ms m o)

  below-there : {B : Set} (f : Var n → Groups d (Var n) → List B) (t : Ledger n) (ms : List (Var n)) (i : Var n) (ks : List (Var n)) (b : B) →
                InOrder (i ∷ ks) ms → ((k : Var n) → k ∈ ks → apart t k i ≡ false) → ((ms′ : List (Var n)) → InOrder ks ms′ → b ∈ f i (groups t d ms′)) → b ∈ below f (groups t (suc d) ms)
  below-there f t []       i ks b () g h
  below-there f t (k ∷ ms) i ks b (inl (refl , o)) g h = ∈-++ˡ (f i (groups t _ (near t i ms))) (h (near t i ms) (stays-near t i ks ms g o))
  below-there f t (k ∷ ms) i ks b (inr o)          g h = ∈-++ʳ (f k (groups t _ (near t k ms))) (below-there f t ms i ks b o g h)

  pair-there : (t : Ledger n) (ms : List (Var n)) (a b : Var n) → InOrder (b ∷ a ∷ []) ms → apart t a b ≡ false → pair a b ∈ pairs-in (groups t (suc (suc d)) ms)
  pair-there t ms a b o z = below-there _ t ms b (a ∷ []) (pair a b) o (λ { _ (inl refl) → z ; _ (inr ()) }) λ ms′ o′ → end-there (λ m → pair m b) t ms′ a o′

  four-there : (t : Ledger n) (ms : List (Var n)) (f : Four n) → Picked f ms → Six (λ a b → apart t a b ≡ false) f → f ∈ fours-in (groups t 4 ms)
  four-there t ms f@(four a b c e) o ((ab , ac , ae) , (bc , be , ce)) =
    below-there _ t ms e (c ∷ b ∷ a ∷ []) f o (λ { _ (inl refl) → ce ; _ (inr (inl refl)) → be ; _ (inr (inr (inl refl))) → ae ; _ (inr (inr (inr ()))) }) λ ms₁ o₁ →
      below-there _ t ms₁ c (b ∷ a ∷ []) f o₁ (λ { _ (inl refl) → bc ; _ (inr (inl refl)) → ac ; _ (inr (inr ())) }) λ ms₂ o₂ →
        below-there _ t ms₂ b (a ∷ []) f o₂ (λ { _ (inl refl) → ab ; _ (inr ()) }) λ ms₃ o₃ → end-there (λ m → four m b c e) t ms₃ a o₃

-- The walk compares members in the order of their names.
Ordered : List (Stop n) → Set
Ordered         []                 = ⊤
Ordered {n = n} (compare a b ∷ ws) = InOrder (b ∷ a ∷ []) (names (everyone n)) × Ordered ws
Ordered         (survey _ _ ∷ ws)  = Ordered ws

private
  against-ordered : (i : Var n) (ms : List (Var n)) (ws : List (Stop n)) → ((m : Var n) → m ∈ ms → InOrder (i ∷ m ∷ []) (names (everyone n))) → Ordered ws → Ordered (against i ms ws)
  against-ordered i []       ws h w = w
  against-ordered i (m ∷ ms) ws h w = h m (inl refl) , against-ordered i ms ws (λ m p → h m (inr p)) w

  walk-ordered : (ms : List (Var n)) (ws : List (Stop n)) → ((m i : Var n) → InOrder (i ∷ m ∷ []) ms → InOrder (i ∷ m ∷ []) (names (everyone n))) → Ordered ws → Ordered (walk ms ws)
  walk-ordered []       ws h w = w
  walk-ordered (i ∷ ms) ws h w = walk-ordered ms _ (λ m k o → h m k (inr o)) (against-ordered i ms _ (λ m p → h m i (inl (refl , stands m ms p))) w)

whole-ordered : Ordered (whole-walk n)
whole-ordered {n} = walk-ordered (names (everyone n)) [] (λ _ _ o → o) tt

------------------------------------------------------------------------
-- 2. What the ledger has an answer to, it has an answer to after every solve.

module Around‴ {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Certain d Shows listed meet meet-exact number number-right using (verdict-right)
  open Sides d Shows listed meet meet-exact number number-right using (meet-symmetric)
  module Old = Around″ d Shows listed meet meet-exact number number-right

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) where
    private
      N     = each number xs
      asked = answer meet number xs
      all-names = names (everyone n)
      solved = Solve.solved meet number xs N

    private
      Sure             = Old.Sure xs us U
      AllSure          = Old.AllSure xs us U
      Truth            = Old.Truth xs us U
      sure-if-passed   = Old.sure-if-passed xs us U
      sure-still       = Old.sure-still xs us U
      certificate-true = Old.certificate-true xs us U
      up-to-date-true  = Old.up-to-date-true xs us U
      truth-still      = Old.truth-still xs us U

    Settled : Ledger n → Question n → Set
    Settled t q = unasked N t q ≡ false

    private
      Rises : Ledger n → Ledger n → Set
      Rises t t′ = (i j : Var n) → (low (look t i j) ≤ low (look t′ i j)) × (high (look t′ i j) ≤ high (look t i j))

      rises : (t : Ledger n) → Sound xs t → (q : Question n) → Rises t (solved t q)
      rises t (r , _) q i j = by q
        where
        Q : Var n → Var n → Cell n → Set
        Q i j c = (low (look t i j) ≤ low c) × (high c ≤ high (look t i j))
        start : (i j : Var n) → Q i j (look t i j)
        start i j = ≤-refl (low (look t i j)) , ≤-refl (high (look t i j))
        by : (q : Question n) → Q i j (look (solved t q) i j)
        by (pair a b)     = change-cell-keeps Q exact (change-cell exact t a b) b a (change-cell-keeps Q exact t a b start (within a b)) turned i j
          where
          exact : Cell n → Cell n
          exact c = cell (asked (pair a b)) (asked (pair a b)) (thirds c)
          within : (a′ b′ : Var n) → Q a′ b′ (cell (asked (pair a′ b′)) (asked (pair a′ b′)) [])
          within a′ b′ = fst (r a′ b′) , fst (snd (r a′ b′))
          turn-round = meet-symmetric (at xs b) (at xs a)
          turned : Q b a (cell (asked (pair a b)) (asked (pair a b)) [])
          turned = subst (λ v → Q b a (cell v v [])) turn-round (within b a)
        by (triple a b c) = change-cell-keeps Q (λ x → cell (low x) (high x) ((a , asked (triple a b c)) ∷ thirds x)) t b c start (start b c) i j

      ------------------------------------------------------------------
      -- A triple: either it was solved, or its pairs leave no room.

      or-cases : (b c : Bool) → (b or c) ≡ true → (b ≡ true) ⊎ (c ≡ true)
      or-cases true  c e = inl refl
      or-cases false c e = inr e

      or-more : (b c b′ c′ : Bool) → (b ≡ true → b′ ≡ true) → (c ≡ true → c′ ≡ true) → (b or c) ≡ true → (b′ or c′) ≡ true
      or-more b c b′ c′ f g e = by (or-cases b c e)
        where
        by : (b ≡ true) ⊎ (c ≡ true) → (b′ or c′) ≡ true
        by (inl p) = cong (λ b → b or c′) (f p)
        by (inr p) = second b′ (g p)
          where
          second : (b : Bool) → c′ ≡ true → (b or c′) ≡ true
          second true  _ = refl
          second false q = q

      or-none : (b c : Bool) → (b or c) ≡ false → (b ≡ false) × (c ≡ false)
      or-none true  c ()
      or-none false c e = refl , e

      answered-still : (t : Ledger n) (p q : Question n) → answered t q ≡ true → answered (solved t p) q ≡ true
      answered-still t p (pair a b)     ()
      answered-still t p (triple a b c) = or-more (S a b c) _ (S′ a b c) _ (k a b c) (or-more (S a c b) _ (S′ a c b) _ (k a c b) (or-more (S b a c) _ (S′ b a c) _ (k b a c)
        (or-more (S b c a) _ (S′ b c a) _ (k b c a) (or-more (S c a b) (S c b a) (S′ c a b) (S′ c b a) (k c a b) (k c b a)))))
        where
        S S′ : (a b c : Var n) → Bool
        S  a b c = is-third a (thirds (look t b c))
        S′ a b c = is-third a (thirds (look (solved t p) b c))
        k : (a b c : Var n) → S a b c ≡ true → S′ a b c ≡ true
        k a b c = has-still meet number xs N t p (triple a b c)

      -- What isn't stored is found as 0.
      not-found : (a : Var n) (ts : List (Var n × Nat)) → is-third a ts ≡ false → found-third a ts ≡ 0
      not-found a []             _ = refl
      not-found a ((b , v) ∷ ts) e = by (same a b) (or-none (same a b) (is-third a ts) e)
        where
        by : (c : Bool) → (c ≡ false) × (is-third a ts ≡ false) → choose c v (found-third a ts) ≡ 0
        by true  (() , _)
        by false (_ , f) = not-found a ts f

      certain-more : (t t′ : Ledger n) → Rises t t′ → (a b c : Var n) → is-third a (thirds (look t b c)) ≡ false → certain N t a b c ≤ certain N t′ a b c
      certain-more t t′ r a b c e = larger-more (found-third a (thirds (look t b c))) _ (found-third a (thirds (look t′ b c))) _
        (subst (_≤ found-third a (thirds (look t′ b c))) (sym (not-found a (thirds (look t b c)) e)) tt)
        (larger-more (squeezed N t a b c) _ (squeezed N t′ a b c) _ (more a b c) (larger-more (squeezed N t b a c) (squeezed N t a c b) (squeezed N t′ b a c) (squeezed N t′ a c b) (more b a c) (more a c b)))
        where
        more : (x y z : Var n) → squeezed N t x y z ≤ squeezed N t′ x y z
        more x y z = minus-more (low (look t x y) + low (look t y z)) (low (look t′ x y) + low (look t′ y z)) (at N y)
          (sum-more (low (look t x y)) (low (look t y z)) (low (look t′ x y)) (low (look t′ y z)) (fst (r x y)) (fst (r y z)))

      settled-when : (t : Ledger n) (q : Question n) → Settled t q → (open-question N t q ≡ false) ⊎ (answered t q ≡ true)
      settled-when t q = by (open-question N t q) (answered t q)
        where
        by : (b c : Bool) → (b and-not c) ≡ false → (b ≡ false) ⊎ (c ≡ true)
        by false c     _ = inl refl
        by true  true  _ = inr refl
        by true  false ()

      if-closed : (t : Ledger n) (q : Question n) → open-question N t q ≡ false → Settled t q
      if-closed t q e = cong (_and-not answered t q) e

      if-answered : (t : Ledger n) (q : Question n) → answered t q ≡ true → Settled t q
      if-answered t q e = trans (cong (open-question N t q and-not_) e) (none (open-question N t q))
        where
        none : (b : Bool) → (b and-not true) ≡ false
        none true  = refl
        none false = refl

    settled-still : (t : Ledger n) → Sound xs t → (p q : Question n) → Settled t q → Settled (solved t p) q
    settled-still t s p q@(pair a b) u = if-closed (solved t p) q (isn't-less (low c′) (high c′) (subst (high c′ ≤_) (sym (sure-still t p (a , b) (sure-if-passed t s a b u))) (≤-refl (high c′))))
      where
      c′ = look (solved t p) a b
    settled-still t s p q@(triple a b c) u = by (answered t q) refl (settled-when t q u)
      where
      t′ = solved t p
      r  = rises t s p
      by : (d : Bool) → answered t q ≡ d → (open-question N t q ≡ false) ⊎ (answered t q ≡ true) → Settled t′ q
      by true  e _       = if-answered t′ q (answered-still t p q e)
      by false e (inr f) = differ (trans (sym f) e)
      by false e (inl f) = if-closed t′ q (isn't-less (certain N t′ a b c) (room t′)
        (≤-trans (room t′) (room t) (certain N t′ a b c) (smaller-more (high (look t′ a b)) (smaller (high (look t′ b c)) (high (look t′ a c))) (high (look t a b)) (smaller (high (look t b c)) (high (look t a c)))
            (snd (r a b)) (smaller-more (high (look t′ b c)) (high (look t′ a c)) (high (look t b c)) (high (look t a c)) (snd (r b c)) (snd (r a c))))
          (≤-trans (room t) (certain N t a b c) (certain N t′ a b c) (not-less (certain N t a b c) (room t) f)
            (certain-more t t′ r a b c (fst (or-none (is-third a (thirds (look t b c))) _ e))))))
        where
        room : Ledger n → Nat
        room t = smaller (high (look t a b)) (smaller (high (look t b c)) (high (look t a c)))

    --------------------------------------------------------------------
    -- 3. What is known when the certificate stops where it is

    AllPairs : Ledger n → Set
    AllPairs t = (m i : Var n) → InOrder (i ∷ m ∷ []) all-names → Sure t (m , i)

    -- The triples that are still to be read stand behind those that have an answer.
    Behind : Ledger n → List (Question n) → Set
    Behind t qs = Σ (List (Question n)) λ done → (done ++ qs ≡ triples-in (all-groups t)) × AllOf (Settled t) done

    Stands : Ledger n → Certificate n → Set
    Stands t (pairing _ a b ws)  = Ordered (compare a b ∷ ws)
    Stands t (adding _ _ q qs)   = AllPairs t × ((fours-in (all-groups t) ≡ []) × Behind t (q ∷ qs))
    Stands t (counted _)         = AllPairs t × ((fours-in (all-groups t) ≡ []) × Behind t [])
    Stands t (refused _)         = ⊤

    private
      one-behind : (done : List (Question n)) (q : Question n) (qs : List (Question n)) → (done ++ (q ∷ [])) ++ qs ≡ done ++ (q ∷ qs)
      one-behind []         q qs = refl
      one-behind (p ∷ done) q qs = cong (p ∷_) (one-behind done q qs)

      module _ (t : Ledger n) (s : Sound xs t) where

        mutual

          add-stands : (off on : Nat) (qs : List (Question n)) → AllPairs t → fours-in (all-groups t) ≡ [] → Behind t qs → Stands t (add N t off on qs)
          add-stands off on []       p f b = p , (f , b)
          add-stands off on (q ∷ qs) p f b = add-if-stands off on q qs _ refl p f b

          add-if-stands : (off on : Nat) (q : Question n) (qs : List (Question n)) (c : Bool) → unasked N t q ≡ c → AllPairs t → fours-in (all-groups t) ≡ [] → Behind t (q ∷ qs) →
                          Stands t (add-if N t off on q qs c)
          add-if-stands off on q qs true  u p f b                = p , (f , b)
          add-if-stands off on q qs false u p f (done , (e , h)) = add-stands off (on + _) qs p f
            (done ++ (q ∷ []) , (trans (one-behind done q qs) e , all-++ (Settled t) done (q ∷ []) h (u , tt)))

        turn-stands : (off : Nat) (fs : List (Four n)) → fours-in (all-groups t) ≡ fs → AllPairs t → Stands t (turn N t off fs (triples-in (all-groups t)))
        turn-stands off (_ ∷ _) f p = tt
        turn-stands off []      f p = add-stands off (all-singles N) _ p f ([] , (refl , tt))

        mutual

          compared-stands : (off : Nat) (ws : List (Stop n)) (seen : List (Couple n)) → AllSure t seen → Fit seen ws → Ordered ws → Stands t (compared N t off ws)
          compared-stands off []                 seen h g o         = turn-stands off _ refl λ m i p → h (m , i) (couple-seen seen all-names g m i p)
          compared-stands off (compare a b ∷ ws) seen h g o         = compare-if-stands off a b ws _ refl seen h g o
          compared-stands off (survey i ms ∷ ws) seen h (_ , (_ , g)) o = surveyed-stands off ws (fours-with N t i ms) seen h g o

          compare-if-stands : (off : Nat) (a b : Var n) (ws : List (Stop n)) (c : Bool) → unasked N t (pair a b) ≡ c → (seen : List (Couple n)) → AllSure t seen →
                              Fit seen (compare a b ∷ ws) → Ordered (compare a b ∷ ws) → Stands t (compare-if N t off a b ws c)
          compare-if-stands off a b ws true  u seen h g o       = o
          compare-if-stands off a b ws false u seen h g (_ , o) = compared-stands (off + _) ws ((a , b) ∷ seen) (λ { p (inl refl) → sure-if-passed t s a b u ; p (inr q) → h p q }) g o

          surveyed-stands : (off : Nat) (ws : List (Stop n)) (fs : List (Four n)) (seen : List (Couple n)) → AllSure t seen → Fit seen ws → Ordered ws → Stands t (surveyed N t off ws fs)
          surveyed-stands off ws []      seen h g o = compared-stands off ws seen h g o
          surveyed-stands off ws (_ ∷ _) seen h g o = tt

    certificate-stands : (t : Ledger n) → Sound xs t → Stands t (certificate N t)
    certificate-stands t s = compared-stands t s 0 (whole-walk n) [] (λ _ ()) (whole-fits {n}) (whole-ordered {n})

    up-to-date-stands : (t : Ledger n) → Sound xs t → (c : Certificate n) → Truth t c → Stands t c → Stands t (up-to-date N t c)
    up-to-date-stands t s (pairing off a b ws) (_ , (seen , (h , g))) o             = compared-stands t s off (compare a b ∷ ws) seen h g o
    up-to-date-stands t s (adding off on q qs) _                      (p , (f , b)) = add-stands t s off on (q ∷ qs) p f b
    up-to-date-stands t s (counted u)          _                      h             = h
    up-to-date-stands t s (refused f)          _                      h             = h

    private
      -- Once all pairs are known, a solve leaves the groups as they are.
      groups-still : (t : Ledger n) → Sound xs t → (p : Question n) → AllPairs t → all-groups t ≡ all-groups (solved t p)
      groups-still t s p h = same-groups t (solved t p) 4 all-names λ m i o → cong is-zero (trans (the-number t s m i (h m i o)) (sym (the-number (solved t p) (solved-sound xs t p s) m i (sure-still t p (m , i) (h m i o)))))
        where
        the-number : (t : Ledger n) → Sound xs t → (m i : Var n) → Sure t (m , i) → high (look t m i) ≡ asked (pair m i)
        the-number t (r , _) m i e = both-ways _ _ (subst (_≤ asked (pair m i)) e (fst (r m i))) (fst (snd (r m i)))

      behind-still : (t : Ledger n) → Sound xs t → (p : Question n) → AllPairs t → (qs : List (Question n)) → Behind t qs → Behind (solved t p) qs
      behind-still t s p h qs (done , (e , a)) = done , (trans e (cong triples-in (groups-still t s p h)) , all done a)
        where
        all : (done : List (Question n)) → AllOf (Settled t) done → AllOf (Settled (solved t p)) done
        all []         _        = tt
        all (q ∷ done) (h , hs) = settled-still t s p q h , all done hs

      done-still : (t : Ledger n) → Sound xs t → (p : Question n) (qs : List (Question n)) → AllPairs t × ((fours-in (all-groups t) ≡ []) × Behind t qs) →
                   AllPairs (solved t p) × ((fours-in (all-groups (solved t p)) ≡ []) × Behind (solved t p) qs)
      done-still t s p qs (h , (f , b)) = (λ m i o → sure-still t p (m , i) (h m i o)) , (trans (sym (cong fours-in (groups-still t s p h))) f , behind-still t s p h qs b)

    stands-still : (t : Ledger n) → Sound xs t → (p : Question n) (c : Certificate n) → Stands t c → Stands (solved t p) c
    stands-still t s p (pairing _ _ _ _) h = h
    stands-still t s p (adding _ _ q qs) h = done-still t s p (q ∷ qs) h
    stands-still t s p (counted _)       h = done-still t s p [] h
    stands-still t s p (refused _)       h = h

    -- A ledger with a certificate that was made at some time and carried along since then, over any solves in any order
    data Reached : Ledger n → Certificate n → Set where
      made   : (t : Ledger n) → Sound xs t → Reached t (certificate N t)
      onward : (t : Ledger n) (c : Certificate n) (p : Question n) → Reached t c → Reached (solved t p) (up-to-date N (solved t p) c)

    reached-sound : (t : Ledger n) (c : Certificate n) → Reached t c → Sound xs t
    reached-sound t _ (made .t s)        = s
    reached-sound _ _ (onward t c p r) = solved-sound xs t p (reached-sound t c r)

    reached-true : (t : Ledger n) (c : Certificate n) → Reached t c → Truth t c
    reached-true t _ (made .t s)        = certificate-true t s
    reached-true _ _ (onward t c p r) = up-to-date-true (solved t p) (solved-sound xs t p (reached-sound t c r)) c (truth-still t p c (reached-true t c r))

    reached-stands : (t : Ledger n) (c : Certificate n) → Reached t c → Stands t c
    reached-stands t _ (made .t s)        = certificate-stands t s
    reached-stands _ _ (onward t c p r) = up-to-date-stands (solved t p) (solved-sound xs t p s) c (truth-still t p c (reached-true t c r)) (stands-still t s p c (reached-stands t c r))
      where
      s = reached-sound t c r

    Waits : Ledger n → Certificate n → Set
    Waits = Old.Waits xs us U

    reached-waits : (t : Ledger n) (c : Certificate n) → Reached t c → Waits t c
    reached-waits t _ (made .t s)        = Old.certificate-waits xs us U t
    reached-waits _ _ (onward t c p r) = Old.up-to-date-waits xs us U (solved t p) c

    private
      module _ (t : Ledger n) where

        read-all : (qs : List (Question n)) → AllOf (Settled t) qs → missing (read N t qs) ≡ []
        read-all []       _        = refl
        read-all (q ∷ qs) (h , hs) = trans (cong (λ b → missing (one-more-read N t q (read N t qs) b)) h) (read-all qs hs)

        -- The first one without an answer stands first among those that are missing.
        first-missing : (done : List (Question n)) (q : Question n) (qs : List (Question n)) → AllOf (Settled t) done → unasked N t q ≡ true → missing (read N t (done ++ (q ∷ qs))) ≡ q ∷ missing (read N t qs)
        first-missing []         q qs _        u = cong (λ b → missing (one-more-read N t q (read N t qs) b)) u
        first-missing (p ∷ done) q qs (h , hs) u = trans (cong (λ b → missing (one-more-read N t p (read N t (done ++ (q ∷ qs))) b)) h) (first-missing done q qs hs u)

        is-missing : (q : Question n) (qs : List (Question n)) → q ∈ qs → unasked N t q ≡ true → q ∈ missing (read N t qs)
        is-missing q (_ ∷ qs) (inl refl) u = subst (λ b → q ∈ missing (one-more-read N t q (read N t qs) b)) (sym u) (inl refl)
        is-missing q (p ∷ qs) (inr m)    u = by (unasked N t p)
          where
          later = is-missing q qs m u
          by : (b : Bool) → q ∈ missing (one-more-read N t p (read N t qs) b)
          by true  = inr later
          by false = later

      pairs-settled : (t : Ledger n) → AllPairs t → missing (read N t (pairs-in (all-groups t))) ≡ []
      pairs-settled t h = read-all t _ (all-pairs (Settled t) t all-names λ m i o → if-closed t (pair m i) (isn't-less (low (look t m i)) (high (look t m i)) (subst (high (look t m i) ≤_) (sym (h m i o)) (≤-refl (high (look t m i))))))

    ----------------------------------------------------------------------
    -- THE CERTIFICATE THAT WAS CARRIED ALONG, AND THE VERDICT MADE AFRESH

    agree : (t : Ledger n) (c : Certificate n) → Reached t c → Agree c (verdict N t)
    agree t c r = by c (reached-true t c r) (reached-stands t c r) (reached-waits t c r)
      where
      s = reached-sound t c r
      S = all-singles N
      G = all-groups t

      by : (c : Certificate n) → Truth t c → Stands t c → Waits t c → Agree c (verdict N t)
      by (counted u) h (p , (f , (done , (e , a)))) _ = go (fours-in G) (read N t (pairs-in G)) (read N t (triples-in G)) f (pairs-settled t p)
        (trans (cong (λ qs → missing (read N t qs)) (sym (trans (sym (nothing-behind done)) e))) (read-all t done a)) (λ v e → trans (sym h) (verdict-right xs t s us U v e))
        where
        nothing-behind : (qs : List (Question n)) → qs ++ [] ≡ qs
        nothing-behind []       = refl
        nothing-behind (q ∷ qs) = cong (q ∷_) (nothing-behind qs)
        go : (fs : List (Four n)) (P R : Reading n) → fs ≡ [] → missing P ≡ [] → missing R ≡ [] → ((v : Nat) → decided S fs P R ≡ number-is v → u ≡ v) → Agree (counted u) (decided S fs P R)
        go _ (reading _ _) (reading _ _) refl refl refl k = k _ refl
      by (adding off on q qs) h (p , (f , (done , (e , a)))) u =
        go (fours-in G) (read N t (pairs-in G)) (read N t (triples-in G)) f (pairs-settled t p) (trans (cong (λ qs → missing (read N t qs)) (sym e)) (first-missing t done q qs a u))
        where
        go : (fs : List (Four n)) (P R : Reading n) → fs ≡ [] → missing P ≡ [] → missing R ≡ q ∷ missing (read N t qs) → Agree (adding off on q qs) (decided S fs P R)
        go _ (reading _ _) (reading _ [])       refl refl ()
        go _ (reading _ _) (reading _ (r ∷ rs)) refl refl e = cong (λ { [] → q ; (p ∷ _) → p }) (sym e)
      by (pairing off a b ws) h (o , _) u = go (fours-in G) (read N t (pairs-in G)) (read N t (triples-in G)) (is-missing t (pair a b) (pairs-in G) (pair-there t all-names a b o (something (low (look t a b)) (high (look t a b)) (open-then u))) u)
        where
        open-then : (unasked N t (pair a b) ≡ true) → (low (look t a b) < high (look t a b)) ≡ true
        open-then = then (low (look t a b) < high (look t a b))
          where
          then : (x : Bool) → (x and-not false) ≡ true → x ≡ true
          then true  _ = refl
          then false ()
        go : (fs : List (Four n)) (P R : Reading n) → pair a b ∈ missing P → Agree (pairing off a b ws) (decided S fs P R)
        go (_ ∷ _) _                    _              m       = tt
        go []      (reading _ [])       _              ()
        go []      (reading _ (_ ∷ _))  _              (inl e) = inl e
        go []      (reading _ (_ ∷ qs)) (reading _ rs) (inr m) = inr (∈-++ˡ qs m)
      by (refused f) (shares , o) _ _ = go (fours-in G) (read N t (pairs-in G)) (read N t (triples-in G)) (four-there t all-names f o (neighbours f shares))
        where
        neighbours : (f : Four n) → Six (λ a b → asked (pair a b) ≡ 0 → ⊥) f → Six (λ a b → apart t a b ≡ false) f
        neighbours (four a b c e) ((x , y , z) , (v , w , k)) = (one a b x , one a c y , one a e z) , (one b c v , one b e w , one c e k)
          where
          one : (a b : Var n) → (asked (pair a b) ≡ 0 → ⊥) → apart t a b ≡ false
          one a b no = by-high (high (look t a b)) (fst (snd (fst s a b)))
            where
            by-high : (h : Nat) → asked (pair a b) ≤ h → is-zero h ≡ false
            by-high (suc _) _ = refl
            by-high zero    l = ⊥-elim (no (both-ways (asked (pair a b)) 0 l tt))
        go : (fs : List (Four n)) (P R : Reading n) → f ∈ fs → Agree (refused f) (decided S fs P R)
        go []       _ _ ()
        go (g ∷ gs) _ _ m = m

    ----------------------------------------------------------------------
    -- 4. The number

    -- Both have the same number, or neither has one.
    same-count : (t : Ledger n) (c : Certificate n) → Reached t c → number-of c ≡ count-of (verdict N t)
    same-count t c r = by c (verdict N t) (agree t c r)
      where
      by : (c : Certificate n) (v : Verdict n) → Agree c v → number-of c ≡ count-of v
      by (counted _)       (number-is _) refl = refl
      by (counted _)       (crowded _ _) ()
      by (counted _)       (lacking _ _) ()
      by (refused _)       (number-is _) ()
      by (refused _)       (crowded _ _) _  = refl
      by (refused _)       (lacking _ _) ()
      by (adding _ _ _ _)  (number-is _) ()
      by (adding _ _ _ _)  (crowded _ _) ()
      by (adding _ _ _ _)  (lacking _ _) _  = refl
      by (pairing _ _ _ _) (number-is _) ()
      by (pairing _ _ _ _) (crowded _ _) _  = refl
      by (pairing _ _ _ _) (lacking _ _) _  = refl

    -- So a certificate that is made again from the same ledger has the same number too.
    same-if-made-again : (t : Ledger n) (c : Certificate n) → Reached t c → number-of c ≡ number-of (certificate N t)
    same-if-made-again t c r = trans (same-count t c r) (sym (same-count t (certificate N t) (made t (reached-sound t c r))))

    -- All pairs are known, and no four members are in the way.
    Past-pairs : Certificate n → Set
    Past-pairs (pairing _ _ _ _) = ⊥
    Past-pairs (adding _ _ _ _)  = ⊤
    Past-pairs (counted _)       = ⊤
    Past-pairs (refused _)       = ⊥

    -- Then both say the same in full.
    same-words : (t : Ledger n) (c : Certificate n) → Reached t c → Past-pairs c → certificate-says c ≡ verdict-says (verdict N t)
    same-words t c r p = by c (verdict N t) p (agree t c r)
      where
      by : (c : Certificate n) (v : Verdict n) → Past-pairs c → Agree c v → certificate-says c ≡ verdict-says v
      by (pairing _ _ _ _) _               ()
      by (refused _)       _               ()
      by (adding _ _ _ _)  (number-is _)   _ ()
      by (adding _ _ _ _)  (crowded _ _)   _ ()
      by (adding _ _ _ _)  (lacking _ _)   _ refl = refl
      by (counted _)       (number-is _)   _ refl = refl
      by (counted _)       (crowded _ _)   _ ()
      by (counted _)       (lacking _ _)   _ ()

    ----------------------------------------------------------------------
    -- 5. CA34S's client, after any parts

    module _ (zs : Hints n) (e : Empty meet number xs N zs) (steps : List Step) (period : Maybe Nat) (which : Choice n) (group : Nat) where
      private
        module C = Stopping which group meet number xs N steps period
        t₀ = with-zeros zs (fresh N)
        c₀ = certificate N t₀

        Good : (Known n × Certificate n) → Limits → Set
        Good (t , c) _ = Reached (ledger t) c

        after-answer : (s : Known n × Certificate n) (k : Limits) (q : _) → C.ask-with s q ≡ true → Good s k → Good (C.solve-with s q) k
        after-answer (t , c) k q _ r = subst (λ l → Reached l (up-to-date N l c)) (sym (learns meet number xs N t q)) (onward (ledger t) c (question q) r)

        open Keeps C.ask-with C.bounds-with C.questions-with C.last-with period Good (λ _ _ r → r)

      reached-after : (as : List Nat) → Reached (C.ledger-now (fst (C.add-all as (C.start zs , 0)))) (C.certificate-now (fst (C.add-all as (C.start zs , 0))))
      reached-after as = subst (λ w → Reached (C.ledger-now (fst w)) (C.certificate-now (fst w))) (sym (parts-don't-matter C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with as (C.start zs)))
        (resume-keeps C.solve-with after-answer (sum as) (C.start zs) (next-keeps steps (with-ledger t₀ 0 0 , c₀) (C.bounds-with (with-ledger t₀ 0 0 , c₀)) (made t₀ (zeros-sound xs zs e))))

      fresh-verdict : List Nat → Verdict n
      fresh-verdict as = verdict N (C.ledger-now (fst (C.add-all as (C.start zs , 0))))

      agree-after : (as : List Nat) → Agree (Old.certificate-after xs us U zs e steps period which group as) (fresh-verdict as)
      agree-after as = agree _ _ (reached-after as)

      same-count-after : (as : List Nat) → number-of (Old.certificate-after xs us U zs e steps period which group as) ≡ count-of (fresh-verdict as)
      same-count-after as = same-count _ _ (reached-after as)

------------------------------------------------------------------------
-- 6. With two members there is one pair, so nothing else can be asked, and no four can be named.

module Two-members {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
                   (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
                   (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  module Any = Around‴ d Shows listed meet meet-exact number number-right

  private
    old new : Var 2
    new = inl tt
    old = inr (inl tt)

    -- The older one is a neighbour of the newer one, or it isn't.
    crowd : (t : Ledger 2) → fours-in (all-groups t) ≡ []
    crowd t = by (apart t old new)
      where
      by : (b : Bool) → below (λ j → below λ k → ends λ m → four m k j new) (groups t 3 (choose b [] (old ∷ []))) ++ [] ≡ []
      by true  = refl
      by false = refl

    one-pair : (t : Ledger 2) (q : Question 2) → q ∈ pairs-in (all-groups t) → q ≡ pair old new
    one-pair t q = by (apart t old new)
      where
      by : (b : Bool) → q ∈ (ends (λ m → pair m new) (groups t 3 (choose b [] (old ∷ []))) ++ []) → q ≡ pair old new
      by true  ()
      by false (inl refl) = refl
      by false (inr ())

    no-triple : (t : Ledger 2) → triples-in (all-groups t) ≡ []
    no-triple t = by (apart t old new)
      where
      by : (b : Bool) → below (λ j → ends λ k → triple k j new) (groups t 3 (choose b [] (old ∷ []))) ++ [] ≡ []
      by true  = refl
      by false = refl

  module _ (xs : Family X 2) (us : List A) (U : Listing d (Some xs) us) where
    private
      N = each number xs

      only-asked : (t : Ledger 2) (qs : List (Question 2)) (q : Question 2) → q ∈ missing (read N t qs) → q ∈ qs
      only-asked t (p ∷ qs) q = by (unasked N t p)
        where
        by : (b : Bool) → q ∈ missing (one-more-read N t p (read N t qs) b) → q ∈ (p ∷ qs)
        by true  (inl e) = inl e
        by true  (inr m) = inr (only-asked t qs q m)
        by false m       = inr (only-asked t qs q m)

    all-the-same : (t : Ledger 2) (c : Certificate 2) → Any.Reached xs us U t c → certificate-says c ≡ verdict-says (verdict N t)
    all-the-same t c r = by c (Any.reached-stands xs us U t c r) (Any.agree xs us U t c r)
      where
      G = all-groups t
      the-pair : (a b : Var 2) → InOrder (b ∷ a ∷ []) (new ∷ old ∷ []) → pair a b ≡ pair old new
      the-pair a b (inl (refl , inl (refl , _))) = refl
      the-pair a b (inl (_ , inr ()))
      the-pair a b (inr (inl (_ , ())))
      the-pair a b (inr (inr ()))
      by : (c : Certificate 2) → Any.Stands xs us U t c → Agree c (verdict N t) → certificate-says c ≡ verdict-says (verdict N t)
      by (pairing off a b ws) (o , _) = go (fours-in G) (read N t (pairs-in G)) (read N t (triples-in G)) (crowd t) (λ q m → one-pair t q (only-asked t (pairs-in G) q m)) (trans (cong (λ qs → missing (read N t qs)) (no-triple t)) refl)
        where
        go : (fs : List (Four 2)) (P R : Reading 2) → fs ≡ [] → ((q : Question 2) → q ∈ missing P → q ≡ pair old new) → missing R ≡ [] → Agree (pairing off a b ws) (decided (all-singles N) fs P R) →
             asks (pair a b) ≡ verdict-says (decided (all-singles N) fs P R)
        go _ (reading _ [])       (reading _ _) refl h refl ()
        go _ (reading _ (q ∷ qs)) (reading _ _) refl h refl _ = cong asks (trans (the-pair a b o) (sym (h q (inl refl))))
      by (adding off on q qs) _ = go (verdict N t)
        where
        go : (v : Verdict 2) → Agree (adding off on q qs) v → asks q ≡ verdict-says v
        go (number-is _) ()
        go (crowded _ _) ()
        go (lacking _ _) refl = refl
      by (counted u) _ = go (verdict N t)
        where
        go : (v : Verdict 2) → Agree (counted u) v → Said.number u ≡ verdict-says v
        go (number-is _) refl = refl
        go (crowded _ _) ()
        go (lacking _ _) ()
      by (refused f) _ = go (fours-in G) (read N t (pairs-in G)) (read N t (triples-in G)) (crowd t)
        where
        go : (fs : List (Four 2)) (P R : Reading 2) → fs ≡ [] → Agree (refused f) (decided (all-singles N) fs P R) → together f ≡ verdict-says (decided (all-singles N) fs P R)
        go _ (reading _ [])      (reading _ [])      refl ()
        go _ (reading _ [])      (reading _ (_ ∷ _)) refl ()
        go _ (reading _ (_ ∷ _)) (reading _ _)       refl ()

------------------------------------------------------------------------
-- 7. CA27F's blocks

module _ (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat)
         (us : List (Val j)) (U : Lists (D.Some as) us) (parts : List Nat) where
  private
    module S = Around″ (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module F = Around‴ (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    zs = zeros way as tried
    e  = zeros-empty way as tried

  kept fresh-again : Maybe Nat
  kept        = number-of (S.certificate-after as us U zs e steps period which group parts)
  fresh-again = count-of (F.fresh-verdict as us U zs e steps period which group parts)

  blocks-same-count : kept ≡ fresh-again
  blocks-same-count = F.same-count-after as us U zs e steps period which group parts
