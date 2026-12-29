{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33F, the end of the tail, with all earlier members as the choice. A ledger is at rest if
-- no triple promises more than what counts already, neither for two earlier members nor for all.
-- Then its upper limit is as small as that of any other sound ledger with the same pairs. So for
-- the same pairs two ledgers at rest have the same upper limit, however different their triples are:
-- one after many answers, and one after few.
--
-- `at-rest` is computed. That a client that is done is at rest is checked by run.py, not proved here.

module CA33F.Rest where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; Means ; tested ; choose ; reflexive ; +-mono ; difference-least ; difference-covers)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing ; as-long)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (Edge ; edge ; each ; everyone ; named ; between ; from-one ; insert ; start ; plan)
open import CA30E.Plan using (Plan ; in-order ; parts)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31D.Two using (Near ; near ; possible ; largest-low ; with-two ; seconds ; firsts ; discount-of ; Wanted ; wanted ; insert-wanted ; if-promising ; wanted-with ; all-wanted ; two-limits)
open import CA32D.Many

private variable
  m n : Nat

------------------------------------------------------------------------
-- 1. At rest

none : {A : Set} → List A → Bool
none []      = true
none (_ ∷ _) = false

infixr 5 _both_
_both_ : Bool → Bool → Bool
b both c = choose b c false

module _ (which : Choice n) (ns : Family Nat n) (t : Ledger n) where

  member-rests : Var n → List (Near n) → Bool
  member-rests x as = none (all-wanted ns t x (discount-of t as) as) both none (ask-for which ns t x as [])

  all-rest : Family (Var n) m → Bool
  all-rest {zero}  _        = true
  all-rest {suc m} (ps , x) = all-rest ps both member-rests x (near t ps x)

  at-rest : Bool
  at-rest = all-rest (in-order (planned t) (everyone n))

------------------------------------------------------------------------
-- 2. Numbers and lists

private
  differ : {A : Set} → false ≡ true → A
  differ ()

  both-are : (b c : Bool) → b both c ≡ true → (b ≡ true) × (c ≡ true)
  both-are true  c e = refl , e
  both-are false c ()

  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  below : (a b : Nat) → Means a b false → b ≤ a
  below a b l = ≤-trans b (suc b) a (one-more b) l
    where
    one-more : (b : Nat) → b ≤ suc b
    one-more zero    = tt
    one-more (suc b) = one-more b

  larger-first : (a b : Nat) → a ≤ larger a b
  larger-first a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (d : Bool) → Means a b d → a ≤ choose d b a
    by true  l = l
    by false _ = ≤-refl a

  larger-second : (a b : Nat) → b ≤ larger a b
  larger-second a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (d : Bool) → Means a b d → b ≤ choose d b a
    by true  _ = ≤-refl b
    by false l = below a b l

  take-more : (a b c : Nat) → b ≤ c → (a - c) ≤ (a - b)
  take-more a b c l = difference-least a c (a - b) (≤-trans a (b + (a - b)) (c + (a - b)) (difference-covers a b (a - b) (≤-refl (a - b))) (+-mono b c (a - b) (a - b) l (≤-refl (a - b))))

  less : (a b : Nat) → (a - b) ≤ a
  less a b = take-more a 0 b tt

  -- With a test for `less than`, not `at most`
  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less zero    (suc b) ()
  not-less (suc a) (suc b) e = not-less a b e

  if-true : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  if-true a b e = subst (Means a b) e (tested a b)

  sums : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  sums refl refl = refl

  many-up : (t : Ledger n) (as : List (Near n)) (best : Nat) → best ≤ with-many t as best
  many-up t as best with lows as ≤ᵇ best
  ... | true  = ≤-refl best
  ... | false = larger-first best (gain (possible t) as)

  many-has : (t : Ledger n) (as : List (Near n)) (best : Nat) → gain (possible t) as ≤ with-many t as best
  many-has t as best with lows as ≤ᵇ best | tested (lows as) best
  ... | true  | l = ≤-trans (gain (possible t) as) (lows as) best (less (lows as) (overlaps (possible t) as)) l
  ... | false | _ = larger-second best (gain (possible t) as)

  many-least : (t : Ledger n) (as : List (Near n)) (best z : Nat) → best ≤ z → gain (possible t) as ≤ z → with-many t as best ≤ z
  many-least t as best z p q with lows as ≤ᵇ best
  ... | true  = p
  ... | false = larger-least best (gain (possible t) as) z p q

  -- All earlier members are kept.
  all-of : (over : Shared n) (as : List (Near n)) → kept (all-earlier over as) as ≡ as
  all-of over []       = refl
  all-of over (a ∷ as) = cong (a ∷_) (all-of over as)

------------------------------------------------------------------------
-- 3. One member, with what two ledgers say of the earlier ones. The low numbers are the same.

-- The same earlier members, with the same low numbers
Twins : List (Near n) → List (Near n) → Set
Twins []             []              = ⊤
Twins []             (_ ∷ _)         = ⊥
Twins (_ ∷ _)        []              = ⊥
Twins ((a , c) ∷ as) ((a′ , c′) ∷ as′) = ((a ≡ a′) × (low c ≡ low c′)) × Twins as as′

-- Each comes with its own cell.
Owned : Ledger n → Var n → List (Near n) → Set
Owned t x []             = ⊤
Owned t x ((a , c) ∷ as) = (c ≡ look t a x) × Owned t x as

owned-near : (t : Ledger n) (ps : Family (Var n) m) (x : Var n) → Owned t x (near t ps x)
owned-near {m = zero}  t _        x = tt
owned-near {m = suc m} t (ps , a) x with low (look t a x)
... | zero  = owned-near t ps x
... | suc _ = refl , owned-near t ps x

private
  same-lows : (as as′ : List (Near n)) → Twins as as′ → lows as ≡ lows as′
  same-lows []       []         h              = refl
  same-lows []       (_ ∷ _)    ()
  same-lows (_ ∷ _)  []         ()
  same-lows (a ∷ as) (a′ ∷ as′) ((_ , e) , hs) = sums (same-lows as as′ hs) e

  same-largest : (as as′ : List (Near n)) → Twins as as′ → largest-low as ≡ largest-low as′
  same-largest []       []         h              = refl
  same-largest []       (_ ∷ _)    ()
  same-largest (_ ∷ _)  []         ()
  same-largest (a ∷ as) (a′ ∷ as′) ((_ , e) , hs) = trans (cong (λ l → larger l (largest-low as)) e) (cong (larger (low (snd a′))) (same-largest as as′ hs))

module _ (ns : Family Nat n) (t t′ : Ledger n) (x : Var n)
         (common : Var n → Var n → Nat) (certain-below : (a b : Var n) → certain ns t b a x ≤ common a b)
         (common-below : (a b : Var n) → common a b ≤ possible t′ (a , look t′ a x) (b , look t′ b x)) where
  private
    T = possible t
    T′ = possible t′

    Own = Owned t′ x

    enough : (a b a′ b′ : Near n) → fst a ≡ fst a′ → fst b ≡ fst b′ → snd a′ ≡ look t′ (fst a′) x → snd b′ ≡ look t′ (fst b′) x → certain ns t (fst b) (fst a) x ≤ T′ a′ b′
    enough (a , _) (b , _) (_ , _) (_ , _) refl refl refl refl = ≤-trans (certain ns t b a x) (common a b) (possible t′ (a , look t′ a x) (b , look t′ b x)) (certain-below a b) (common-below a b)

    --------------------------------------------------------------------
    -- Two earlier members

    module Two-of (z : Nat) where

      nothing-put : (w : Wanted n) (ws : List (Wanted n)) → none (insert-wanted w ws) ≡ false
      nothing-put w []       = refl
      nothing-put w (v ∷ vs) with Wanted.promise w < Wanted.promise v
      ... | true  = refl
      ... | false = refl

      -- What two members give with what is certain
      Low-enough : Near n → Near n → Set
      Low-enough a b = ((low (snd a) + low (snd b)) - certain ns t (fst b) (fst a) x) ≤ z

      not-promising : (a b : Near n) (ws : List (Wanted n)) → none (if-promising ns t x z a b ws) ≡ true → Low-enough a b × (none ws ≡ true)
      not-promising a b ws e with (low (snd a) + low (snd b)) ≤ᵇ z | tested (low (snd a) + low (snd b)) z
      ... | true  | l = ≤-trans ((low (snd a) + low (snd b)) - certain ns t (fst b) (fst a) x) (low (snd a) + low (snd b)) z (less (low (snd a) + low (snd b)) (certain ns t (fst b) (fst a) x)) l , e
      ... | false | _ with ((low (snd a) + low (snd b)) - certain ns t (fst b) (fst a) x) ≤ᵇ z | tested ((low (snd a) + low (snd b)) - certain ns t (fst b) (fst a) x) z
      ...   | true  | l = l , e
      ...   | false | _ = differ (trans (sym (nothing-put _ ws)) e)

      With-low : Near n → List (Near n) → Set
      With-low a []       = ⊤
      With-low a (b ∷ bs) = Low-enough a b × With-low a bs

      All-low : List (Near n) → Set
      All-low []       = ⊤
      All-low (a ∷ as) = With-low a as × All-low as

      with-low : (a : Near n) (bs : List (Near n)) (ws : List (Wanted n)) → none (wanted-with ns t x z a bs ws) ≡ true → With-low a bs × (none ws ≡ true)
      with-low a []       ws e = tt , e
      with-low a (b ∷ bs) ws e = (fst p , fst q) , snd q
        where
        p = not-promising a b (wanted-with ns t x z a bs ws) e
        q = with-low a bs ws (snd p)

      all-low : (as : List (Near n)) → none (all-wanted ns t x z as) ≡ true → All-low as
      all-low []       e = tt
      all-low (a ∷ as) e = fst p , all-low as (snd p)
        where p = with-low a as (all-wanted ns t x z as) e

      seconds-least : (a a′ : Near n) (bs bs′ : List (Near n)) → (fst a ≡ fst a′) × (low (snd a) ≡ low (snd a′)) → Twins bs bs′ → snd a′ ≡ look t′ (fst a′) x → Own bs′ → With-low a bs →
                      (best : Nat) → best ≤ z → seconds t′ a′ bs′ best ≤ z
      seconds-least a a′ []       []         e h        o os       l        best p = p
      seconds-least a a′ []       (_ ∷ _)    e ()
      seconds-least a a′ (_ ∷ _)  []         e ()
      seconds-least a a′ (b ∷ bs) (b′ ∷ bs′) e (f , fs) o (q , os) (l , ls) best p = seconds-least a a′ bs bs′ e fs o os ls (with-two t′ a′ b′ best) one
        where
        one : with-two t′ a′ b′ best ≤ z
        one with (low (snd a′) + low (snd b′)) ≤ᵇ best
        ... | true  = p
        ... | false = larger-least best ((low (snd a′) + low (snd b′)) - T′ a′ b′) z p
          (subst (λ s → (s - T′ a′ b′) ≤ z) (sums (snd e) (snd f))
            (≤-trans ((low (snd a) + low (snd b)) - T′ a′ b′) ((low (snd a) + low (snd b)) - certain ns t (fst b) (fst a) x) z
              (take-more (low (snd a) + low (snd b)) (certain ns t (fst b) (fst a) x) (T′ a′ b′) (enough a b a′ b′ (fst e) (fst f) o q)) l))

      firsts-least : (as as′ : List (Near n)) → Twins as as′ → Own as′ → All-low as → (best : Nat) → best ≤ z → firsts t′ as′ best ≤ z
      firsts-least []       []         h        o        l        best p = p
      firsts-least []       (_ ∷ _)    ()
      firsts-least (_ ∷ _)  []         ()
      firsts-least (a ∷ as) (a′ ∷ as′) (e , es) (o , os) (l , ls) best p =
        firsts-least as as′ es os ls (seconds t′ a′ as′ best) (seconds-least a a′ as as′ e es o os l best p)

    seconds-up : (a : Near n) (bs : List (Near n)) (best : Nat) → best ≤ seconds t a bs best
    seconds-up a []       best = ≤-refl best
    seconds-up a (b ∷ bs) best = ≤-trans best (with-two t a b best) (seconds t a (b ∷ bs) best) one (seconds-up a bs (with-two t a b best))
      where
      one : best ≤ with-two t a b best
      one with (low (snd a) + low (snd b)) ≤ᵇ best
      ... | true  = ≤-refl best
      ... | false = larger-first best ((low (snd a) + low (snd b)) - T a b)

    firsts-up : (as : List (Near n)) (best : Nat) → best ≤ firsts t as best
    firsts-up []       best = ≤-refl best
    firsts-up (a ∷ as) best = ≤-trans best (seconds t a as best) (firsts t (a ∷ as) best) (seconds-up a as best) (firsts-up as (seconds t a as best))

    two-fit : (as as′ : List (Near n)) → Twins as as′ → Own as′ → none (all-wanted ns t x (discount-of t as) as) ≡ true → discount-of t′ as′ ≤ discount-of t as
    two-fit as as′ h o e = Two-of.firsts-least (discount-of t as) as as′ h o (Two-of.all-low (discount-of t as) as e) (largest-low as′)
      (subst (_≤ discount-of t as) (same-largest as as′ h) (firsts-up as (largest-low as)))

    --------------------------------------------------------------------
    -- All earlier members

    S : Shared n
    S a b = certain ns t (fst b) (fst a) x

    with-more : (a a′ : Near n) (bs bs′ : List (Near n)) → fst a ≡ fst a′ → snd a′ ≡ look t′ (fst a′) x → Twins bs bs′ → Own bs′ → with-all S a bs ≤ with-all T′ a′ bs′
    with-more a a′ []       []         e o h              os       = tt
    with-more a a′ []       (_ ∷ _)    e o ()
    with-more a a′ (_ ∷ _)  []         e o ()
    with-more a a′ (b ∷ bs) (b′ ∷ bs′) e o ((f , _) , fs) (q , os) = +-mono (with-all S a bs) (with-all T′ a′ bs′) (S a b) (T′ a′ b′) (with-more a a′ bs bs′ e o fs os) (enough a b a′ b′ e f o q)

    overlaps-more : (as as′ : List (Near n)) → Twins as as′ → Own as′ → overlaps S as ≤ overlaps T′ as′
    overlaps-more []       []         h              os       = tt
    overlaps-more []       (_ ∷ _)    ()
    overlaps-more (_ ∷ _)  []         ()
    overlaps-more (a ∷ as) (a′ ∷ as′) ((e , _) , es) (o , os) = +-mono (overlaps S as) (overlaps T′ as′) (with-all S a as) (with-all T′ a′ as′) (overlaps-more as as′ es os) (with-more a a′ as as′ e o es os)

    -- If nothing is asked, what is certain is all that is possible.
    none-with : (which : Choice n) (a : Near n) (bs : List (Near n)) (qs : List (Question n)) → none (ask-with which ns t x a bs qs) ≡ true → (with-all T a bs ≤ with-all S a bs) × (none qs ≡ true)
    none-with which a []       qs e = tt , e
    none-with which a (b ∷ bs) qs e with S a b < T a b in f
    ... | true  = differ e
    ... | false = +-mono (with-all T a bs) (with-all S a bs) (T a b) (S a b) (fst p) (not-less (S a b) (T a b) f) , snd p
      where p = none-with which a bs qs e

    none-of-all : (which : Choice n) (as : List (Near n)) (qs : List (Question n)) → none (ask-all which ns t x as qs) ≡ true → overlaps T as ≤ overlaps S as
    none-of-all which []       qs e = tt
    none-of-all which (a ∷ as) qs e = +-mono (overlaps T as) (overlaps S as) (with-all T a as) (with-all S a as) (none-of-all which as qs (snd p)) (fst p)
      where p = none-with which a as (ask-all which ns t x as qs) e

    gain-fits : (as as′ : List (Near n)) → Twins as as′ → Own as′ → none (ask-for all-earlier ns t x as []) ≡ true → gain T′ as′ ≤ best-of all-earlier t as
    gain-fits as as′ h o e = ≤-trans (gain T′ as′) (gain S as) B less-gain (by refl)
      where
      B = best-of all-earlier t as

      less-gain : gain T′ as′ ≤ gain S as
      less-gain = subst (λ l → (l - overlaps T′ as′) ≤ gain S as) (same-lows as as′ h) (take-more (lows as) (overlaps S as) (overlaps T′ as′) (overlaps-more as as′ h o))

      -- What is asked for if the promise is more
      asks : none (choose (gain S as ≤ᵇ B) [] (ask-all all-earlier ns t x as [])) ≡ true
      asks = subst (λ cs → none (choose (gain S cs ≤ᵇ B) [] (ask-all all-earlier ns t x cs [])) ≡ true) (all-of S as) e

      by : {b : Bool} → (gain S as ≤ᵇ B) ≡ b → gain S as ≤ B
      by {true}  f = if-true (gain S as) B f
      by {false} f = ≤-trans (gain S as) (gain T as) B
        (take-more (lows as) (overlaps T as) (overlaps S as) (none-of-all all-earlier as [] (subst (λ b → none (choose b [] (ask-all all-earlier ns t x as [])) ≡ true) f asks)))
        (subst (λ cs → gain T as ≤ with-many t cs (discount-of t as)) (sym (all-of T as)) (many-has t as (discount-of t as)))

  -- At rest, this member's discount is as large as with the other ledger.
  discount-fits : (as as′ : List (Near n)) → Twins as as′ → Own as′ → member-rests all-earlier ns t x as ≡ true → best-of all-earlier t′ as′ ≤ best-of all-earlier t as
  discount-fits as as′ h o e = subst (λ cs → with-many t′ cs (discount-of t′ as′) ≤ B) (sym (all-of T′ as′))
    (many-least t′ as′ (discount-of t′ as′) B
      (≤-trans (discount-of t′ as′) (discount-of t as) B (two-fit as as′ h o (fst p)) (many-up t (kept (all-earlier T as) as) (discount-of t as)))
      (gain-fits as as′ h o (snd p)))
    where
    B = best-of all-earlier t as
    p = both-are (none (all-wanted ns t x (discount-of t as) as)) (none (ask-for all-earlier ns t x as [])) e

near-twins : (t t′ : Ledger n) → ((a b : Var n) → low (look t a b) ≡ low (look t′ a b)) → (ps : Family (Var n) m) (x : Var n) → Twins (near t ps x) (near t′ ps x)
near-twins {m = zero}  t t′ h _        x = tt
near-twins {m = suc m} t t′ h (ps , a) x with low (look t a x) in e | low (look t′ a x) in e′
... | zero  | zero  = near-twins t t′ h ps x
... | suc _ | suc _ = (refl , h a x) , near-twins t t′ h ps x
... | zero  | suc _ = not-both (trans (sym e) (trans (h a x) e′))
  where
  not-both : {A : Set} {k : Nat} → 0 ≡ suc k → A
  not-both ()
... | suc _ | zero  = not-both (trans (sym e′) (trans (sym (h a x)) e))
  where
  not-both : {A : Set} {k : Nat} → 0 ≡ suc k → A
  not-both ()

------------------------------------------------------------------------
-- 4. The plan depends on the low numbers only.

private
  from-one-same : (f g : Var n → Var n → Nat) → ((a b : Var n) → f a b ≡ g a b) → (a : Var n) (bs : List (Var n)) {es es′ : List (Edge n)} → es ≡ es′ → from-one f a bs es ≡ from-one g a bs es′
  from-one-same f g h a []       e = e
  from-one-same f g h a (b ∷ bs) e = trans (cong (λ w → insert (edge a b false w) (from-one f a bs _)) (h a b)) (cong (insert (edge a b false (g a b))) (from-one-same f g h a bs e))

  between-same : (f g : Var n → Var n → Nat) → ((a b : Var n) → f a b ≡ g a b) → (as : List (Var n)) → between f as ≡ between g as
  between-same f g h []       = refl
  between-same f g h (a ∷ as) = from-one-same f g h a as (between-same f g h as)

-- The two sides of `same-settled` are what `planned` does with the edges. They have no name of their own.
mutual

  same-plan : (t t′ : Ledger n) → ((a b : Var n) → low (look t a b) ≡ low (look t′ a b)) → planned t ≡ planned t′
  same-plan {n} t t′ h with between (λ a b → low (look t a b)) (named n) | between (λ a b → low (look t′ a b)) (named n) | between-same (λ a b → low (look t a b)) (λ a b → low (look t′ a b)) h (named n)
  ... | es | .es | refl = cong (λ es → plan (start (λ _ _ → 0) 0 es)) (same-settled t t′ es)

  private
    same-settled : (t t′ : Ledger n) (es : List (Edge n)) → _ ≡ _
    same-settled t t′ []       = refl
    same-settled t t′ (e ∷ es) = cong (_ ∷_) (same-settled t t′ es)

------------------------------------------------------------------------
-- 5. Members that each show finitely many things

module Finally {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; possible-enough)
  module Old = Enclosed d Shows listed meet meet-exact number number-right

  module _ {n : Nat} (xs : Family X n) where
    private
      N         = each number xs
      of-triple = Old.of-triple xs

      counted : (x : X) → size (fst (listed x)) ≡ number x
      counted x = number-right x (fst (listed x)) (snd (listed x))

      into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
      into x y v p q = snd (meet-exact x y v) (p , q)

      turn : (a b x : X) (v : A) → Shows (meet (meet a b) x) v → Shows (meet (meet b a) x) v
      turn a b x v s = let s′ , r = fst (meet-exact (meet a b) x v) s ; p , q = fst (meet-exact a b v) s′ in into (meet b a) x v (into b a v q p) r

      turned : (a b x : Var n) → of-triple a b x ≡ of-triple b a x
      turned a b x = trans (sym (counted l)) (trans (as-long d (fst (listed l)) (fst (listed r)) (snd (listed l)) (snd (listed r)) λ v → turn (at xs a) (at xs b) (at xs x) v , turn (at xs b) (at xs a) (at xs x) v) (counted r))
        where
        l = meet (meet (at xs a) (at xs b)) (at xs x)
        r = meet (meet (at xs b) (at xs a)) (at xs x)

    -- Two sound ledgers with the same low numbers of pairs. Only the first one has to be at rest.
    module _ (t t′ : Ledger n) (s : Sound xs t) (s′ : Sound xs t′) (h : (a b : Var n) → low (look t a b) ≡ low (look t′ a b)) where
      private
        all-fit : {m : Nat} (ps : Family (Var n) m) → all-rest all-earlier N t ps ≡ true → savings-with all-earlier t′ ps ≤ savings-with all-earlier t ps
        all-fit {zero}  _        e = tt
        all-fit {suc m} (ps , x) e = +-mono (savings-with all-earlier t′ ps) (savings-with all-earlier t ps) (most-shared all-earlier t′ ps x) (most-shared all-earlier t ps x)
          (all-fit ps (fst p))
          (discount-fits N t t′ x (λ a b → of-triple a b x) (λ a b → subst (certain N t b a x ≤_) (turned b a x) (Old.certain-right xs t (fst s) b a x)) (λ a b → possible-enough xs t′ s′ a b x)
            (near t ps x) (near t′ ps x) (near-twins t t′ h ps x) (owned-near t′ ps x) (snd p))
          where p = both-are (all-rest all-earlier N t ps) (member-rests all-earlier N t x (near t ps x)) e

      no-other-lower : at-rest all-earlier N t ≡ true → upper-with all-earlier N t (planned t) ≤ upper-with all-earlier N t′ (planned t′)
      no-other-lower e = subst (λ P → upper-with all-earlier N t (planned t) ≤ upper-with all-earlier N t′ P) (same-plan t t′ h)
        (take-more (parts N) (savings-with all-earlier t′ ps) (savings-with all-earlier t ps) (all-fit ps e))
        where ps = in-order (planned t) (everyone n)

    same-in-the-end : (t t′ : Ledger n) → Sound xs t → Sound xs t′ → ((a b : Var n) → low (look t a b) ≡ low (look t′ a b)) →
                      at-rest all-earlier N t ≡ true → at-rest all-earlier N t′ ≡ true → upper-with all-earlier N t (planned t) ≡ upper-with all-earlier N t′ (planned t′)
    same-in-the-end t t′ s s′ h e e′ = both-ways _ _ (no-other-lower t t′ s s′ h e) (no-other-lower t′ t s′ s (λ a b → sym (h a b)) e′)
      where
      both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
      both-ways zero    zero    _ _ = refl
      both-ways zero    (suc b) _ ()
      both-ways (suc a) zero    ()
      both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)
