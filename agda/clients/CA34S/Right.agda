{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34S, the theorems, for members that each show finitely many things, and then for CA27F's blocks.
-- They hold for every choice of earlier members, all rounds and any parts.
--
-- * The number is between the limits, and a number of the certificate is that of the union.
-- * A certificate is refused only for four members of which any two really share something.
-- * Once the certificate has a number, the limits meet, and no more solves are taken.
-- * If solves are left over, the number is known, or the certificate names four such members. So if there are
--   no such four, the number is known. That is so whenever CA33R's client has classes that are right.
-- * It doesn't matter how the solves are divided, and more of them only narrow the limits.
-- * With the same solves this client is never behind CA33F's.
-- * No two questions that are paid have the same members.

module CA34S.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose ; smaller-greatest ; +-zero ; +-comm ; +-assoc ; _≤ᵇ_)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at ; module Sums)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-everyone)
open import CA30R.Ledger
open import CA30R.Right using (change-cell-keeps ; module Enclosed)
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (unasked ; _and-not_ ; meets)
open import CA31E.Splits using (sum ; _⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Escape using (answer ; known ; exactly)
open import CA32P.Right using (module Finish)
open import CA33D.Classes using (Class ; first ; second ; third ; one-class ; Named ; named ; with-classes ; is-zero ; all-singles)
open import CA33D.Fourth using () renaming (module General to Fourth)
open import CA33D.Right using (total ; module Decides)
open import CA33F.Right using (learns ; module Around)
open import CA33F.Tail using (Known ; ledger ; Asked ; plain ; question ; worth ; every ; module Answer ; bounds-of ; in-round ; one-then-tail ; module Dropping) renaming (known to with-ledger)
open import CA34H.Cliques using (Groups ; ends ; below ; names ; apart ; near ; groups ; Four ; four ; pairs-in ; triples-in ; fours-in ; all-groups)
open import CA34H.Right using (sum-over ; pair-sum ; two-total ; Neighbours ; fours-right ; from-ends ; in-near ; module Certain)
open import CA34K.Once using (Different ; charged ; with-certificate ; module WithLaw)
open import CA34K.Right using (SameKey ; the-law)
open import CA34S.Certificate

private variable
  A : Set
  d j m n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  differ : {A : Set} → true ≡ false → A
  differ ()

  taken-back : (u m k : Nat) → u + m ≡ k → u ≡ (k - m)
  taken-back u zero    k       e = trans (sym (+-zero u)) e
  taken-back u (suc m) zero    e = no-suc (trans (sym (+-comm u (suc m))) e)
    where
    no-suc : {A : Set} {a : Nat} → suc a ≡ 0 → A
    no-suc ()
  taken-back u (suc m) (suc k) e = taken-back u m k (down (trans (sym (trans (+-comm u (suc m)) (cong suc (+-comm m u)))) e))
    where
    down : {a b : Nat} → suc a ≡ suc b → a ≡ b
    down = cong λ { zero → zero ; (suc a) → a }

  same-if-both : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  same-if-both zero    zero    _ _ = refl
  same-if-both zero    (suc b) _ ()
  same-if-both (suc a) zero    ()
  same-if-both (suc a) (suc b) p q = cong suc (same-if-both a b p q)

  -- r and v are what is left, and v is counted now.
  over : (a r v : Nat) → (a + v) + r ≡ a + (r + v)
  over a r v = trans (+-assoc a v r) (cong (a +_) (+-comm v r))

  ++-either : (xs ys : List A) (a : A) → a ∈ (xs ++ ys) → (a ∈ xs) ⊎ (a ∈ ys)
  ++-either []       ys a m       = inr m
  ++-either (x ∷ xs) ys a (inl e) = inl (inl e)
  ++-either (x ∷ xs) ys a (inr m) = by (++-either xs ys a m)
    where
    by : (a ∈ xs) ⊎ (a ∈ ys) → (a ∈ (x ∷ xs)) ⊎ (a ∈ ys)
    by (inl k) = inl (inr k)
    by (inr k) = inr k

------------------------------------------------------------------------
-- 1. Names that stand in a list in this order

InOrder : List A → List A → Set
InOrder []       _        = ⊤
InOrder (x ∷ xs) []       = ⊥
InOrder (x ∷ xs) (y ∷ ys) = ((y ≡ x) × InOrder xs ys) ⊎ InOrder (x ∷ xs) ys

private
  without-first : (x : A) (xs ys : List A) → InOrder (x ∷ xs) ys → InOrder xs ys
  without-first x []        ys       h             = tt
  without-first x (z ∷ xs)  []       ()
  without-first x (z ∷ xs)  (y ∷ ys) (inl (_ , h)) = inr h
  without-first x (z ∷ xs)  (y ∷ ys) (inr h)       = inr (without-first x (z ∷ xs) ys h)

  without-second : (x z : A) (xs ys : List A) → InOrder (x ∷ z ∷ xs) ys → InOrder (x ∷ xs) ys
  without-second x z xs []       ()
  without-second x z xs (y ∷ ys) (inl (e , h)) = inl (e , without-first z xs ys h)
  without-second x z xs (y ∷ ys) (inr h)       = inr (without-second x z xs ys h)

  only-two : (x z : A) (xs ys : List A) → InOrder (x ∷ z ∷ xs) ys → InOrder (x ∷ z ∷ []) ys
  only-two x z xs []       ()
  only-two x z xs (y ∷ ys) (inl (e , h)) = inl (e , one z xs ys h)
    where
    one : (z : _) (xs ys : List _) → InOrder (z ∷ xs) ys → InOrder (z ∷ []) ys
    one z xs []       ()
    one z xs (y ∷ ys) (inl (e , _)) = inl (e , tt)
    one z xs (y ∷ ys) (inr h)       = inr (one z xs ys h)
  only-two x z xs (y ∷ ys) (inr h)       = inr (only-two x z xs ys h)

  is-in : (z : A) (ys : List A) → InOrder (z ∷ []) ys → z ∈ ys
  is-in z []       ()
  is-in z (y ∷ ys) (inl (e , _)) = inl e
  is-in z (y ∷ ys) (inr h)       = inr (is-in z ys h)

-- The newest of the four stands first in the list of the names.
Picked : Four n → List (Var n) → Set
Picked (four a b c e) = InOrder (e ∷ c ∷ b ∷ a ∷ [])

module _ (t : Ledger n) where
  private
    near-in : (i : Var n) (ks ms : List (Var n)) → InOrder ks (near t i ms) → InOrder ks ms
    near-in i []       ms       h = tt
    near-in i (k ∷ ks) []       ()
    near-in i (k ∷ ks) (m ∷ ms) h = by (apart t m i) h
      where
      by : (b : Bool) → InOrder (k ∷ ks) (choose b (near t i ms) (m ∷ near t i ms)) → InOrder (k ∷ ks) (m ∷ ms)
      by true  h             = inr (near-in i (k ∷ ks) ms h)
      by false (inl (e , h)) = inl (e , near-in i ks ms h)
      by false (inr h)       = inr (near-in i (k ∷ ks) ms h)

    -- An entry comes from some i and the group with its earlier neighbours.
    ordered-below : {B : Set} (P : B → List (Var n) → Set) (f : Var n → Groups d (Var n) → List B) →
                    ((i : Var n) (ms : List (Var n)) (b : B) → b ∈ f i (groups t d (near t i ms)) → P b (i ∷ ms)) →
                    ((i : Var n) (ms : List (Var n)) (b : B) → P b ms → P b (i ∷ ms)) →
                    (ms : List (Var n)) (b : B) → b ∈ below f (groups t (suc d) ms) → P b ms
    ordered-below {d = d} P f here later (i ∷ ms) b p = by (++-either (f i (groups t d (near t i ms))) (below f (groups t (suc d) ms)) b p)
      where
      by : _ → P b (i ∷ ms)
      by (inl q) = here i ms b q
      by (inr q) = later i ms b (ordered-below P f here later ms b q)

    one-picked : {B : Set} (f : Var n → B) (ms : List (Var n)) (b : B) → b ∈ ends f (groups t 1 ms) → Σ (Var n) λ m → InOrder (m ∷ []) ms × (f m ≡ b)
    one-picked f (m ∷ ms) b (inl e) = m , inl (refl , tt) , e
    one-picked f (m ∷ ms) b (inr p) = let k , q , e = one-picked f ms b p in k , inr q , e

  fours-picked : (ms : List (Var n)) (f : Four n) → f ∈ fours-in (groups t 4 ms) → Picked f ms
  fours-picked = ordered-below Picked _
    (λ i ms f p → let j , k , m , h , e = ordered-below (λ f ms → Σ (Var n) λ j → Σ (Var n) λ k → Σ (Var n) λ m → InOrder (j ∷ k ∷ m ∷ []) ms × (four m k j i ≡ f)) _
                        (λ j ms f p → let k , m , h , e = ordered-below (λ f ms → Σ (Var n) λ k → Σ (Var n) λ m → InOrder (k ∷ m ∷ []) ms × (four m k j i ≡ f)) _
                                            (λ k ms f p → let m , h , e = one-picked (λ m → four m k j i) (near t k ms) f p in k , m , inl (refl , near-in k (m ∷ []) ms h) , e)
                                            (λ _ _ f (k , m , h , e) → k , m , inr h , e) (near t j ms) f p
                                      in j , k , m , inl (refl , near-in j (k ∷ m ∷ []) ms h) , e)
                        (λ _ _ f (j , k , m , h , e) → j , k , m , inr h , e) (near t i ms) f p
                  in subst (λ f → Picked f (i ∷ ms)) e (inl (refl , near-in i (j ∷ k ∷ m ∷ []) ms h)))
    (λ _ _ f h → inr h)

  -- What is found for one member is found in its list.
  fours-with-in : (ns : Family Nat n) (i : Var n) (ms : List (Var n)) (f : Four n) → f ∈ fours-with ns t i ms → f ∈ fours-in (groups t 4 (i ∷ ms))
  fours-with-in ns i ms f = ∈-++ˡ (fours-with ns t i ms)

------------------------------------------------------------------------
-- 2. The walk: what is seen when the certificate looks

-- An earlier member with a later one
Couple : Nat → Set
Couple n = Var n × Var n

Together : List (Couple n) → List (Var n) → Set
Together seen []       = ⊤
Together {n} seen (i ∷ ms) = ((m : Var n) → m ∈ ms → (m , i) ∈ seen) × Together seen ms

-- Where the walk surveys a member or ends, all pairs of the members so far are seen. They are earlier than the rest.
Fit : List (Couple n) → List (Stop n) → Set
Fit {n} seen []                 = Together seen (names (everyone n))
Fit {n} seen (compare a b ∷ ws) = Fit ((a , b) ∷ seen) ws
Fit {n} seen (survey i ms ∷ ws) = Together seen (i ∷ ms) × (((f : Four n) → Picked f (i ∷ ms) → Picked f (names (everyone n))) × Fit seen ws)

private
  More : List (Couple n) → List (Couple n) → Set
  More seen seen′ = (p : Couple _) → p ∈ seen → p ∈ seen′

  still-together : (seen seen′ : List (Couple n)) → More seen seen′ → (ms : List (Var n)) → Together seen ms → Together seen′ ms
  still-together seen seen′ h []       _        = tt
  still-together seen seen′ h (i ∷ ms) (g , gs) = (λ m p → h _ (g m p)) , still-together seen seen′ h ms gs

  against-fits : (i : Var n) (ms : List (Var n)) (ws : List (Stop n)) (seen : List (Couple n)) →
                 ((seen′ : List (Couple n)) → More seen seen′ → ((m : Var n) → m ∈ ms → (m , i) ∈ seen′) → Fit seen′ ws) → Fit seen (against i ms ws)
  against-fits i []       ws seen h = h seen (λ _ p → p) (λ _ ())
  against-fits i (m ∷ ms) ws seen h = against-fits i ms ws ((m , i) ∷ seen) λ seen′ g k → h seen′ (λ p q → g p (inr q)) λ { m (inl refl) → g _ (inl refl) ; m (inr q) → k m q }

  walk-fits : (ms : List (Var n)) (ws : List (Stop n)) (seen : List (Couple n)) → ((f : Four n) → Picked f ms → Picked f (names (everyone n))) →
              ((seen′ : List (Couple n)) → Together seen′ ms → Fit seen′ ws) → Fit seen (walk ms ws)
  walk-fits []       ws seen g h = h seen tt
  walk-fits (i ∷ ms) ws seen g h = walk-fits ms (against i ms (survey i ms ∷ ws)) seen (λ f p → g f (inr p)) λ seen₁ k →
    against-fits i ms (survey i ms ∷ ws) seen₁ λ seen₂ r l → let w = l , still-together seen₁ seen₂ r ms k in w , (g , h seen₂ w)

whole-fits : Fit [] (whole-walk n)
whole-fits {n} = walk-fits (names (everyone n)) [] [] (λ _ p → p) λ _ h → h

private
  couple-seen : (seen : List (Couple n)) (ms : List (Var n)) → Together seen ms → (m i : Var n) → InOrder (i ∷ m ∷ []) ms → (m , i) ∈ seen
  couple-seen seen (i ∷ ms) (h , _)  m _ (inl (refl , p)) = h m (is-in m ms p)
  couple-seen seen (_ ∷ ms) (_ , hs) m i (inr p)          = couple-seen seen ms hs m i p

-- Each of the six pairs has the property, the earlier member first.
Six : (Var n → Var n → Set) → Four n → Set
Six P (four a b c e) = ((P a b × (P a c × P a e)) × (P b c × (P b e × P c e)))

private
  six-map : (P Q : Var n → Var n → Set) → ((a b : Var n) → P a b → Q a b) → (f : Four n) → Six P f → Six Q f
  six-map P Q h (four a b c e) ((p , q , r) , (s , u , v)) = (h a b p , h a c q , h a e r) , (h b c s , h b e u , h c e v)

  six-both : (P Q : Var n → Var n → Set) → (f : Four n) → Six P f → Six Q f → Six (λ a b → P a b × Q a b) f
  six-both P Q (four a b c e) ((p , q , r) , (s , u , v)) ((p′ , q′ , r′) , (s′ , u′ , v′)) = ((p , p′) , (q , q′) , (r , r′)) , ((s , s′) , (u , u′) , (v , v′))

  six-picked : (ms : List (Var n)) (f : Four n) → Picked f ms → Six (λ a b → InOrder (b ∷ a ∷ []) ms) f
  six-picked ms (four a b c e) h = (ba , ca , ea) , (cb , eb , only-two e c (b ∷ a ∷ []) ms h)
    where
    cba = without-first e (c ∷ b ∷ a ∷ []) ms h
    ba  = without-first c (b ∷ a ∷ []) ms cba
    ca  = without-second c b (a ∷ []) ms cba
    eba = without-second e c (b ∷ a ∷ []) ms h
    ea  = without-second e b (a ∷ []) ms eba
    cb  = only-two c b (a ∷ []) ms cba
    eb  = only-two e b (a ∷ []) ms eba

-- Of four classes two are equal.
private
  third-one : Class → Class → Class
  third-one first  second = third
  third-one first  _      = second
  third-one second first  = third
  third-one second _      = first
  third-one third  first  = second
  third-one third  _      = first

  -- Two classes that differ leave one more.
  one-of-three : (a b : Class) → (a ≡ b) ⊎ ((c : Class) → (a ≡ c) ⊎ ((b ≡ c) ⊎ (third-one a b ≡ c)))
  one-of-three first  first  = inl refl
  one-of-three second second = inl refl
  one-of-three third  third  = inl refl
  one-of-three first  second = inr λ { first → inl refl ; second → inr (inl refl) ; third → inr (inr refl) }
  one-of-three first  third  = inr λ { first → inl refl ; third → inr (inl refl) ; second → inr (inr refl) }
  one-of-three second first  = inr λ { second → inl refl ; first → inr (inl refl) ; third → inr (inr refl) }
  one-of-three second third  = inr λ { second → inl refl ; third → inr (inl refl) ; first → inr (inr refl) }
  one-of-three third  first  = inr λ { third → inl refl ; first → inr (inl refl) ; second → inr (inr refl) }
  one-of-three third  second = inr λ { third → inl refl ; second → inr (inl refl) ; first → inr (inr refl) }

  two-equal : (a b c e : Class) → (a ≡ b) ⊎ ((a ≡ c) ⊎ ((a ≡ e) ⊎ ((b ≡ c) ⊎ ((b ≡ e) ⊎ (c ≡ e)))))
  two-equal a b c e = by (one-of-three a b)
    where
    by : _ → (a ≡ b) ⊎ ((a ≡ c) ⊎ ((a ≡ e) ⊎ ((b ≡ c) ⊎ ((b ≡ e) ⊎ (c ≡ e)))))
    by (inl p) = inl p
    by (inr h) = both (h c) (h e)
      where
      both : _ → _ → (a ≡ b) ⊎ ((a ≡ c) ⊎ ((a ≡ e) ⊎ ((b ≡ c) ⊎ ((b ≡ e) ⊎ (c ≡ e)))))
      both (inl p)       _             = inr (inl p)
      both (inr (inl p)) _             = inr (inr (inr (inl p)))
      both (inr (inr _)) (inl q)       = inr (inr (inl q))
      both (inr (inr _)) (inr (inl q)) = inr (inr (inr (inr (inl q))))
      both (inr (inr p)) (inr (inr q)) = inr (inr (inr (inr (inr (trans (sym p) q)))))

------------------------------------------------------------------------
-- 3. The certificate for a sound ledger

module Around″ {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Sums meet number using (singles ; pairs)
  open Two d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (limits-meet)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside ; known-right)
  open Fourth d Shows listed meet meet-exact number number-right using (triples ; thin-exact)
  open Decides d Shows listed meet meet-exact number number-right using (Apart ; ApartWith)
  open Certain d Shows listed meet meet-exact number number-right using (apart-empty ; nothing-in-four ; pairs-total ; triples-total)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) where
    private
      N     = each number xs
      asked = answer meet number xs
      all-names = names (everyone n)

    -- Any two of the four share something.
    Shares : Four n → Set
    Shares = Six λ a b → asked (pair a b) ≡ 0 → ⊥

    -- There are no such four members.
    NoFour : Set
    NoFour = (f : Four n) → Picked f all-names → Shares f → ⊥

    -- The ledger has the number of this pair.
    Sure : Ledger n → Couple n → Set
    Sure t (a , b) = low (look t a b) ≡ high (look t a b)

    AllSure : Ledger n → List (Couple n) → Set
    AllSure t seen = (p : Couple n) → p ∈ seen → Sure t p

    private
      not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
      not-less a       zero    e = tt
      not-less zero    (suc b) ()
      not-less (suc a) (suc b) e = not-less a b e

    sure-if-passed : (t : Ledger n) → Sound xs t → (a b : Var n) → unasked N t (pair a b) ≡ false → Sure t (a , b)
    sure-if-passed t s@(r , _) a b u = same-if-both (low c) (high c) (≤-trans (low c) (asked (pair a b)) (high c) (fst (r a b)) (fst (snd (r a b)))) (not-less (low c) (high c) (passed (low c < high c) u))
      where
      c = look t a b
      passed : (b : Bool) → (b and-not false) ≡ false → b ≡ false
      passed true  ()
      passed false _ = refl

    -- A solve keeps what is sure.
    sure-still : (t : Ledger n) (q : Question n) (p : Couple n) → Sure t p → Sure (Solve.solved meet number xs N t q) p
    sure-still t q (i , j) h = by q
      where
      Closed : Var n → Var n → Cell n → Set
      Closed k l c = low (look t k l) ≡ high (look t k l) → low c ≡ high c
      by : (q : Question n) → Sure (Solve.solved meet number xs N t q) (i , j)
      by (pair a b)     = change-cell-keeps Closed exact (change-cell exact t a b) b a (change-cell-keeps Closed exact t a b (λ _ _ e → e) (λ _ → refl)) (λ _ → refl) i j h
        where
        exact : Cell n → Cell n
        exact c = cell (asked (pair a b)) (asked (pair a b)) (thirds c)
      by (triple a b c) = change-cell-keeps Closed (λ x → cell (low x) (high x) ((a , asked (triple a b c)) ∷ thirds x)) t b c (λ _ _ e → e) (λ e → e) i j h

    -- What is still to be counted of the pairs
    ahead : List (Stop n) → Nat
    ahead []                 = 0
    ahead (compare a b ∷ ws) = ahead ws + asked (pair a b)
    ahead (survey _ _ ∷ ws)  = ahead ws

    Truth : Ledger n → Certificate n → Set
    Truth t (pairing off a b ws) = (off + ahead (compare a b ∷ ws) ≡ pairs xs) × Σ (List (Couple n)) λ seen → AllSure t seen × Fit seen (compare a b ∷ ws)
    Truth t (adding off on q qs) = on + total asked (q ∷ qs) ≡ size us + off
    Truth t (counted u)          = size us ≡ u
    Truth t (refused f)          = Shares f × Picked f all-names

    private
      against-ahead : (i : Var n) (ms : List (Var n)) (ws : List (Stop n)) → ahead (against i ms ws) ≡ ahead ws + sum-over ms (λ m → asked (pair m i))
      against-ahead i []       ws = sym (+-zero (ahead ws))
      against-ahead i (m ∷ ms) ws = trans (cong (_+ asked (pair m i)) (against-ahead i ms ws)) (+-assoc (ahead ws) _ _)

      walk-ahead : (ms : List (Var n)) (ws : List (Stop n)) → ahead (walk ms ws) ≡ ahead ws + pair-sum ms (λ m i → asked (pair m i))
      walk-ahead []       ws = sym (+-zero (ahead ws))
      walk-ahead (i ∷ ms) ws = trans (walk-ahead ms (against i ms (survey i ms ∷ ws))) (trans (cong (_+ P) (against-ahead i ms (survey i ms ∷ ws)))
        (trans (+-assoc (ahead ws) S P) (cong (ahead ws +_) (+-comm S P))))
        where
        P = pair-sum ms (λ m i → asked (pair m i))
        S = sum-over ms (λ m → asked (pair m i))

      singles-are : (ys : Family X m) → all-singles (each number ys) ≡ singles ys
      singles-are {zero}  _        = refl
      singles-are {suc m} (ys , y) = cong (_+ number y) (singles-are ys)

      module _ (t : Ledger n) (s : Sound xs t) where

        all-ahead : ahead (whole-walk n) ≡ pairs xs
        all-ahead = trans (walk-ahead all-names []) (trans (sym (two-total t {d = 2} asked pair (apart-empty xs t s) all-names)) (pairs-total xs t s))

        -- Two whose number is sure and that aren't apart share something.
        share : (a b : Var n) → Sure t (a , b) × (apart t a b ≡ false) → asked (pair a b) ≡ 0 → ⊥
        share a b (e , z) o = by (high (look t a b)) refl
          where
          by : (h : Nat) → high (look t a b) ≡ h → ⊥
          by zero    f = differ (trans (sym (cong is-zero f)) z)
          by (suc h) f = subst (_≤ 0) (trans e f) (subst (low (look t a b) ≤_) o (fst (fst s a b)))

        four-share : (seen : List (Couple n)) → AllSure t seen → (ms : List (Var n)) → Together seen ms → (f : Four n) → f ∈ fours-in (groups t 4 ms) → Shares f
        four-share seen h ms g f p = six-map (λ a b → S a b × B a b) (λ a b → asked (pair a b) ≡ 0 → ⊥) share f
          (six-both S B f (six-map (λ a b → InOrder (b ∷ a ∷ []) ms) S (λ a b o → h (a , b) (couple-seen seen ms g a b o)) f (six-picked ms f (fours-picked t ms f p))) (fours-right t ms f p))
          where
          S B : Var n → Var n → Set
          S a b = Sure t (a , b)
          B a b = apart t a b ≡ false

        mutual

          add-true : (off on : Nat) (qs : List (Question n)) → on + total asked qs ≡ size us + off → Truth t (add N t off on qs)
          add-true off on []       h = taken-back (size us) off on (trans (sym h) (+-zero on))
          add-true off on (q ∷ qs) h = add-if-true off on q qs (unasked N t q) refl h

          add-if-true : (off on : Nat) (q : Question n) (qs : List (Question n)) (b : Bool) → unasked N t q ≡ b → on + total asked (q ∷ qs) ≡ size us + off → Truth t (add-if N t off on q qs b)
          add-if-true off on q qs true  u h = h
          add-if-true off on q qs false u h = add-true off (on + known N t q) qs
            (trans (over on (total asked qs) (known N t q)) (trans (cong (λ v → on + (total asked qs + v)) (known-right xs t q s u)) h))

        -- With all pairs, and no four neighbours in the ledger
        turn-true : (off : Nat) → off ≡ pairs xs → (seen : List (Couple n)) → AllSure t seen → Together seen all-names →
                    (fs : List (Four n)) → fours-in (all-groups t) ≡ fs → Truth t (turn N t off fs (triples-in (all-groups t)))
        turn-true off e seen h g (f ∷ fs) o = four-share seen h all-names g f p , fours-picked t all-names f p
          where
          p : f ∈ fours-in (all-groups t)
          p = subst (f ∈_) (sym o) (inl refl)
        turn-true off e seen h g []       o = add-true off (all-singles N) (triples-in (all-groups t))
          (trans (cong (all-singles N +_) (triples-total xs t s)) (trans (cong (_+ triples xs) (singles-are xs))
            (trans (sym (thin-exact xs us U (nothing-in-four xs t s o))) (cong (size us +_) (sym e)))))

        mutual

          compared-true : (off : Nat) (ws : List (Stop n)) → off + ahead ws ≡ pairs xs → (seen : List (Couple n)) → AllSure t seen → Fit seen ws → Truth t (compared N t off ws)
          compared-true off []                 e seen h g             = turn-true off (trans (sym (+-zero off)) e) seen h g _ refl
          compared-true off (compare a b ∷ ws) e seen h g             = compare-if-true off a b ws (unasked N t (pair a b)) refl e seen h g
          compared-true off (survey i ms ∷ ws) e seen h (g , (l , r)) = surveyed-true off i ms ws e seen h g l r _ refl

          compare-if-true : (off : Nat) (a b : Var n) (ws : List (Stop n)) (c : Bool) → unasked N t (pair a b) ≡ c → off + ahead (compare a b ∷ ws) ≡ pairs xs →
                            (seen : List (Couple n)) → AllSure t seen → Fit seen (compare a b ∷ ws) → Truth t (compare-if N t off a b ws c)
          compare-if-true off a b ws true  u e seen h g = e , (seen , (h , g))
          compare-if-true off a b ws false u e seen h g = compared-true (off + known N t (pair a b)) ws
            (trans (over off (ahead ws) (known N t (pair a b))) (trans (cong (λ v → off + (ahead ws + v)) (known-right xs t (pair a b) s u)) e))
            ((a , b) ∷ seen) (λ { p (inl refl) → sure-if-passed t s a b u ; p (inr q) → h p q }) g

          surveyed-true : (off : Nat) (i : Var n) (ms : List (Var n)) (ws : List (Stop n)) → off + ahead ws ≡ pairs xs → (seen : List (Couple n)) → AllSure t seen →
                          Together seen (i ∷ ms) → ((f : Four n) → Picked f (i ∷ ms) → Picked f all-names) → Fit seen ws →
                          (fs : List (Four n)) → fours-with N t i ms ≡ fs → Truth t (surveyed N t off ws fs)
          surveyed-true off i ms ws e seen h g l r []       o = compared-true off ws e seen h r
          surveyed-true off i ms ws e seen h g l r (f ∷ fs) o = four-share seen h (i ∷ ms) g f p , l f (fours-picked t (i ∷ ms) f p)
            where
            p : f ∈ fours-in (groups t 4 (i ∷ ms))
            p = fours-with-in t N i ms f (subst (f ∈_) (sym o) (inl refl))

    certificate-true : (t : Ledger n) → Sound xs t → Truth t (certificate N t)
    certificate-true t s = compared-true t s 0 (whole-walk n) (all-ahead t s) [] (λ _ ()) (whole-fits {n})

    up-to-date-true : (t : Ledger n) → Sound xs t → (c : Certificate n) → Truth t c → Truth t (up-to-date N t c)
    up-to-date-true t s (pairing off a b ws) (e , (seen , (h , g))) = compared-true t s off (compare a b ∷ ws) e seen h g
    up-to-date-true t s (adding off on q qs) h = add-true t s off on (q ∷ qs) h
    up-to-date-true t s (counted u)          h = h
    up-to-date-true t s (refused f)          h = h

    -- What is true before a solve is true after it.
    truth-still : (t : Ledger n) (p : Question n) (c : Certificate n) → Truth t c → Truth (Solve.solved meet number xs N t p) c
    truth-still t p (pairing off a b ws) (e , (seen , (h , g))) = e , (seen , ((λ c q → sure-still t p c (h c q)) , g))
    truth-still t p (adding _ _ _ _)     h = h
    truth-still t p (counted _)          h = h
    truth-still t p (refused _)          h = h

    -- A certificate that waits, waits for something that is worth a solve.
    Waits : Ledger n → Certificate n → Set
    Waits t (pairing _ a b _) = unasked N t (pair a b) ≡ true
    Waits t (adding _ _ q _)  = unasked N t q ≡ true
    Waits t (counted _)       = ⊤
    Waits t (refused _)       = ⊤

    module _ (t : Ledger n) where
      private
        mutual

          add-waits : (off on : Nat) (qs : List (Question n)) → Waits t (add N t off on qs)
          add-waits off on []       = tt
          add-waits off on (q ∷ qs) = add-if-waits off on q qs (unasked N t q) refl

          add-if-waits : (off on : Nat) (q : Question n) (qs : List (Question n)) (b : Bool) → unasked N t q ≡ b → Waits t (add-if N t off on q qs b)
          add-if-waits off on q qs true  u = u
          add-if-waits off on q qs false u = add-waits off (on + known N t q) qs

        turn-waits : (off : Nat) (fs : List (Four n)) (qs : List (Question n)) → Waits t (turn N t off fs qs)
        turn-waits off (_ ∷ _) qs = tt
        turn-waits off []      qs = add-waits off (all-singles N) qs

        mutual

          compared-waits : (off : Nat) (ws : List (Stop n)) → Waits t (compared N t off ws)
          compared-waits off []                 = turn-waits off (fours-in (all-groups t)) (triples-in (all-groups t))
          compared-waits off (compare a b ∷ ws) = compare-if-waits off a b ws (unasked N t (pair a b)) refl
          compared-waits off (survey i ms ∷ ws) = surveyed-waits off ws (fours-with N t i ms)

          compare-if-waits : (off : Nat) (a b : Var n) (ws : List (Stop n)) (c : Bool) → unasked N t (pair a b) ≡ c → Waits t (compare-if N t off a b ws c)
          compare-if-waits off a b ws true  u = u
          compare-if-waits off a b ws false u = compared-waits (off + known N t (pair a b)) ws

          surveyed-waits : (off : Nat) (ws : List (Stop n)) (fs : List (Four n)) → Waits t (surveyed N t off ws fs)
          surveyed-waits off ws []      = compared-waits off ws
          surveyed-waits off ws (_ ∷ _) = tt

      certificate-waits : Waits t (certificate N t)
      certificate-waits = compared-waits 0 (whole-walk n)

      up-to-date-waits : (c : Certificate n) → Waits t (up-to-date N t c)
      up-to-date-waits (pairing off a b ws) = compared-waits off (compare a b ∷ ws)
      up-to-date-waits (adding off on q qs) = add-waits off on (q ∷ qs)
      up-to-date-waits (counted _)          = tt
      up-to-date-waits (refused _)          = tt

    --------------------------------------------------------------------
    -- 4. If CA33R's classes are right, there are no such four members.

    module _ (cs : Family Class n) where
      private
        class : Var n → Class
        class a = at cs a

        -- For any members with their classes
        apart-one : (is : Family (Var n) m) (ks : Family Class m) → ((k : Var m) → at ks k ≡ class (at is k)) → (j : Named n) → ApartWith xs (named is ks) j →
                    (a : Var n) → a ∈ names is → one-class (class a) (snd j) ≡ true → asked (pair a (fst j)) ≡ 0
        apart-one {zero}  _        _        g j _       a ()          e
        apart-one {suc m} (is , i) (ks , k) g j (h , _) a (inl refl) e = h (trans (cong (λ c → one-class c (snd j)) (g (inl tt))) e)
        apart-one {suc m} (is , i) (ks , k) g j (_ , h) a (inr p)    e = apart-one is ks (λ l → g (inr l)) j h a p e

        apart-two : (is : Family (Var n) m) (ks : Family Class m) → ((k : Var m) → at ks k ≡ class (at is k)) → Apart xs (named is ks) →
                    (a b : Var n) → InOrder (b ∷ a ∷ []) (names is) → one-class (class a) (class b) ≡ true → asked (pair a b) ≡ 0
        apart-two {zero}  _        _        g _       a b ()
        apart-two {suc m} (is , i) (ks , k) g (h , _) a b (inl (refl , p)) e = apart-one is ks (λ l → g (inr l)) (i , k) h a (is-in a (names is) p) (trans (cong (one-class (class a)) (g (inl tt))) e)
        apart-two {suc m} (is , i) (ks , k) g (_ , h) a b (inr p)          e = apart-two is ks (λ l → g (inr l)) h a b p e

        one-of-same : (c e : Class) → c ≡ e → one-class c e ≡ true
        one-of-same first  _ refl = refl
        one-of-same second _ refl = refl
        one-of-same third  _ refl = refl

      right-classes-enough : Apart xs (with-classes cs) → NoFour
      right-classes-enough h f@(four a b c e) p s = by (two-equal (class a) (class b) (class c) (class e)) (six-picked all-names f p) s
        where
        no : (a b : Var n) → class a ≡ class b → InOrder (b ∷ a ∷ []) all-names → (asked (pair a b) ≡ 0 → ⊥) → ⊥
        no a b q o z = z (apart-two (everyone n) cs (λ k → cong class (sym (at-everyone n k))) h a b o (one-of-same _ _ q))
        by : _ → Six (λ a b → InOrder (b ∷ a ∷ []) all-names) f → Shares f → ⊥
        by (inl q)                         ((o , _ , _) , _) ((z , _ , _) , _) = no a b q o z
        by (inr (inl q))                   ((_ , o , _) , _) ((_ , z , _) , _) = no a c q o z
        by (inr (inr (inl q)))             ((_ , _ , o) , _) ((_ , _ , z) , _) = no a e q o z
        by (inr (inr (inr (inl q))))       (_ , (o , _ , _)) (_ , (z , _ , _)) = no b c q o z
        by (inr (inr (inr (inr (inl q))))) (_ , (_ , o , _)) (_ , (_ , z , _)) = no b e q o z
        by (inr (inr (inr (inr (inr q))))) (_ , (_ , _ , o)) (_ , (_ , _ , z)) = no c e q o z

    --------------------------------------------------------------------
    -- 5. The client

    module _ (zs : Hints n) (e : Empty meet number xs N zs) (steps : List Step) (period : Maybe Nat) (which : Choice n) (group : Nat) where
      private
        module C = Stopping which group meet number xs N steps period
        module F = Dropping which group meet number xs N steps period
        t₀ = with-zeros zs (fresh N)
        s₀ = zeros-sound xs zs e
        c₀ = certificate N t₀

        ask     = C.ask-with
        reads   = C.bounds-with
        rounds  = C.questions-with
        sources = C.last-with
        learn   = C.solve-with

        Good : (Known n × Certificate n) → Limits → Set
        Good (t , c) k = (Sound xs (ledger t) × (Truth (ledger t) c × Waits (ledger t) c)) × Inside k (size us)

        within : (t : Known n) (c : Certificate n) → Sound xs (ledger t) → Truth (ledger t) c → Inside (reads (t , c)) (size us)
        within t (pairing _ _ _ _) s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
        within t (adding _ _ _ _)  s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U
        within t (counted u)       s h = subst (λ v → Inside (exactly v) (size us)) h (≤-refl (size us) , ≤-refl (size us))
        within t (refused _)       s h = many-enclosed xs which (ledger t) s (planned (ledger t)) us U

        checked : (s : Known n × Certificate n) (k : Limits) → Good s k → Good s (narrower k (reads s))
        checked (t , c) k (g@(s , h , _) , l , m) = g , larger-least (lowest k) (lowest (reads (t , c))) (size us) l (fst i) , smaller-greatest (highest k) (highest (reads (t , c))) (size us) m (snd i)
          where
          i = within t c s h

        after-answer : (s : Known n × Certificate n) (k : Limits) (q : Asked n) → ask s q ≡ true → Good s k → Good (learn s q) k
        after-answer (t , c) k q _ ((s , h , _) , i) = (s′ , up-to-date-true (ledger t′) s′ c (subst (λ l → Truth l c) (sym is) (truth-still (ledger t) (question q) c h)) , up-to-date-waits (ledger t′) c) , i
          where
          t′ = Answer.learn meet number xs N t q
          is = learns meet number xs N t q
          s′ = subst (Sound xs) (sym is) (solved-sound xs (ledger t) (question q) s)

        open Keeps ask reads rounds sources period Good checked

        good : (a : Nat) → Good (C.ledger-of (fst (C.resume a (C.start zs)))) (C.best (fst (C.resume a (C.start zs))))
        good a = resume-keeps learn after-answer a (C.start zs) (next-keeps steps (with-ledger t₀ 0 0 , c₀) (reads (with-ledger t₀ 0 0 , c₀))
          ((s₀ , certificate-true t₀ s₀ , certificate-waits t₀) , within (with-ledger t₀ 0 0) c₀ s₀ (certificate-true t₀ s₀)))

        total-of : (as : List Nat) → C.add-all as (C.start zs , 0) ≡ C.resume (sum as) (C.start zs)
        total-of as = parts-don't-matter ask reads rounds sources period learn as (C.start zs)

      after : List Nat → C.Client × Nat
      after as = C.add-all as (C.start zs , 0)

      limits-after : List Nat → Limits
      limits-after as = C.best (fst (after as))

      certificate-after : List Nat → Certificate n
      certificate-after as = C.certificate-now (fst (after as))

      private
        -- What holds after so many solves at once, holds after the parts.
        by-parts : (P : C.Client × Nat → Set) (as : List Nat) → P (C.resume (sum as) (C.start zs)) → P (after as)
        by-parts P as = subst P (sym (total-of as))

      around : (as : List Nat) → Inside (limits-after as) (size us)
      around as = by-parts (λ w → Inside (C.best (fst w)) (size us)) as (snd (good (sum as)))

      known-number : (as : List Nat) → highest (limits-after as) ≤ lowest (limits-after as) → size us ≡ highest (limits-after as)
      known-number as = limits-meet xs (limits-after as) us (around as)

      -- A number of the certificate is that of the union.
      number-right-after : (as : List Nat) (u : Nat) → certificate-after as ≡ counted u → size us ≡ u
      number-right-after as u = by-parts (λ w → C.certificate-now (fst w) ≡ counted u → size us ≡ u) as
        λ h → subst (Truth (C.ledger-now (fst (C.resume (sum as) (C.start zs))))) h (fst (snd (fst (good (sum as)))))

      -- And it is refused only for four members of which any two share something.
      refusal-right : (as : List Nat) (f : Four n) → certificate-after as ≡ refused f → Shares f × Picked f all-names
      refusal-right as f = by-parts (λ w → C.certificate-now (fst w) ≡ refused f → Shares f × Picked f all-names) as
        λ h → subst (Truth (C.ledger-now (fst (C.resume (sum as) (C.start zs))))) h (fst (snd (fst (good (sum as)))))

      -- As soon as it has a number the limits meet. So the client is done, and takes no more solves.
      stops-then : (as : List Nat) {u : Nat} → certificate-after as ≡ counted u → meets (limits-after as) ≡ true
      stops-then as h = by-parts (λ w → C.Stops (fst w)) as (C.stops (sum as) (C.start zs) (C.opened-stops steps (with-ledger t₀ 0 0) c₀)) (cong number-of h)

      no-more-solves : (as : List Nat) → meets (limits-after as) ≡ true → (a : Nat) → C.resume a (fst (after as)) ≡ (fst (after as) , a)
      no-more-solves as = done-if-known ask reads rounds sources period learn (fst (after as))

      private
        IsDone : C.Client → Set
        IsDone (C.done _ _)                = ⊤
        IsDone (C.waiting _ _ _ _ _ _ _ _) = ⊥

        done-if-any : (a l : Nat) (c : C.Client) → snd (C.resume a c) ≡ suc l → IsDone (fst (C.resume a c))
        done-if-any a       l (C.done _ _)                 h = tt
        done-if-any zero    l (C.waiting _ _ _ _ _ _ _ _)  ()
        done-if-any (suc a) l (C.waiting s k d q qs rs u _) h = done-if-any a l (C.onward rs qs (learn s q) k d u) h

        Ends : C.Client → Set
        Ends c = (meets (C.best c) ≡ true) ⊎ Σ (Four n) λ f → C.certificate-now c ≡ refused f

        finishes : (c : C.Client) → IsDone c → C.Finished c → Waits (C.ledger-now c) (C.certificate-now c) → Ends c
        finishes (C.done (t , pairing _ _ _ _) _) _ (inl m)             w = inl m
        finishes (C.done (t , pairing _ _ _ _) _) _ (inr (_ , (f , _))) w = differ (trans (sym w) f)
        finishes (C.done (t , adding _ _ _ _) _)  _ (inl m)             w = inl m
        finishes (C.done (t , adding _ _ _ _) _)  _ (inr (_ , (f , _))) w = differ (trans (sym w) f)
        finishes (C.done (t , counted _) _)       _ (inl m)             w = inl m
        finishes (C.done (t , counted _) _)       _ (inr (() , _))
        finishes (C.done (t , refused f) _)       _ _                   w = inr (f , refl)
        finishes (C.waiting _ _ _ _ _ _ _ _)      ()

      -- If solves are left over, the number is known, or else four members are named.
      known-or-refused : (as : List Nat) (l : Nat) → snd (after as) ≡ suc l → (meets (limits-after as) ≡ true) ⊎ Σ (Four n) λ f → certificate-after as ≡ refused f
      known-or-refused as l = by-parts (λ w → snd w ≡ suc l → Ends (fst w)) as λ h →
        finishes (fst (C.resume (sum as) (C.start zs))) (done-if-any (sum as) l (C.start zs) h) (C.finished steps (with-ledger t₀ 0 0) c₀ (sum as)) (snd (snd (fst (good (sum as)))))

      -- So if there are no such four, the number is known.
      no-four-known : NoFour → (as : List Nat) (l : Nat) → snd (after as) ≡ suc l → meets (limits-after as) ≡ true
      no-four-known r as l h = by (known-or-refused as l h)
        where
        by : _ ⊎ _ → meets (limits-after as) ≡ true
        by (inl m)       = m
        by (inr (f , g)) = let s , p = refusal-right as f g in ⊥-elim (r f p s)

      -- The whole client is the same after any parts with the same sum, with what is left.
      any-parts : (as bs : List Nat) → sum as ≡ sum bs → after as ≡ after bs
      any-parts as bs = same-total ask reads rounds sources period learn as bs (C.start zs)

      ever-narrower : (a b : Nat) → C.best (fst (C.resume a (C.start zs))) ⊒ C.best (fst (C.resume (a + b) (C.start zs)))
      ever-narrower a b = subst (λ w → C.best (fst (C.resume a (C.start zs))) ⊒ C.best (fst w)) (sym (two-parts ask reads rounds sources period learn a b (C.start zs)))
        (nested ask reads rounds sources period learn (snd (C.resume a (C.start zs)) + b) (fst (C.resume a (C.start zs))))

      module Without = Around d Shows listed meet meet-exact number number-right

      -- CA33F's client after the same parts
      not-behind : (as : List Nat) → Without.limits-after xs us U zs e steps period which group as ⊒ limits-after as
      not-behind as = by-parts (λ w → Without.limits-after xs us U zs e steps period which group as ⊒ C.best (fst w)) as
        (subst (λ w → F.best (fst w) ⊒ C.best (fst (C.resume (sum as) (C.start zs)))) (sym same)
          (C.never-behind steps (with-ledger t₀ 0 0) c₀ (sum as) (size us)
            (subst (λ w → Inside (F.best (fst w)) (size us)) same (Without.around xs us U zs e steps period which group as)) (snd (good (sum as)))))
        where
        same : F.add-all as (F.start zs , 0) ≡ F.resume (sum as) (F.start zs)
        same = parts-don't-matter (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period (Answer.learn meet number xs N) as (F.start zs)

------------------------------------------------------------------------
-- 6. What is paid: by CA34K the law holds with any certificate.

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (which : Choice n) (group : Nat) (steps : List Step) (period : Maybe Nat) where
  private
    module C = Stopping which group meet number xs ns steps period
    module W = WithLaw C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with
                 (with-certificate (worth ns) (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period (Answer.learn meet number xs ns)
                                   (λ t → up-to-date ns (ledger t)) number-of asks-for (the-law meet number xs ns))

  -- What the client pays with these parts, in the order in which it pays
  pays : Hints n → List Nat → List (Asked n)
  pays zs as = charged C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with as (C.start zs , 0)

  -- No two of these questions have the same members.
  no-repeat : (zs : Hints n) (as : List Nat) → Different SameKey (pays zs as)
  no-repeat zs as = W.charged-once as (C.start zs)

  -- From any client on, in the middle of a walk or after a refusal
  no-repeat-from : (c : C.Client) (as : List Nat) → Different SameKey (charged C.ask-with C.bounds-with C.questions-with C.last-with period C.solve-with as (c , 0))
  no-repeat-from c as = W.charged-once as c

------------------------------------------------------------------------
-- 7. CA27F's blocks

module _ (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where

  blocks-pay : List Nat → List (Asked n)
  blocks-pay = pays joint tuples as (each tuples as) which group steps period (Zeros.proved way as tried)

  blocks-pay-once : (parts : List Nat) → Different SameKey (blocks-pay parts)
  blocks-pay-once = no-repeat joint tuples as (each tuples as) which group steps period (Zeros.proved way as tried)

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) (parts : List Nat) where
    private
      module A = Around″ (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
      zs = zeros way as tried
      e  = zeros-empty way as tried
      k  = after-parts which group way tried steps period parts as

    union-around : (lowest k ≤ size us) × (size us ≤ highest k)
    union-around = A.around as us U zs e steps period which group parts

    union-known : highest k ≤ lowest k → size us ≡ highest k
    union-known = A.known-number as us U zs e steps period which group parts

    -- If of any four blocks two share nothing, and a solve is left over
    union-known-then : A.NoFour as us U → (l : Nat) → snd (A.after as us U zs e steps period which group parts) ≡ suc l → meets k ≡ true
    union-known-then r = A.no-four-known as us U zs e steps period which group r parts
