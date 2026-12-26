{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20D, the two theorems about fuel. The account tells the outcome of the runtime's
-- search. Resuming in place gives the account of a fresh run with the sum of the fuels, item
-- for item, so also the same answers in the same order and the same status.
module CA20D.InPlace where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Contract using (≤-or-more)
open import CA18D.Word using (need)
open import CA19B.Told using (paid ; fixed-word ; solved)
open import CA19B.Plan
open import CA20D.Account

private variable
  A : Set

private
  two : {B C D : Set} (f : B → C → D) {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → f b c ≡ f b′ c′
  two f refl refl = refl

++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-nil : (xs : List A) → xs ++ [] ≡ xs
++-nil []       = refl
++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

each-++ : {B : Set} (xs ys : List A) (h : A → List B) → each (xs ++ ys) h ≡ each xs h ++ each ys h
each-++ []       ys h = refl
each-++ (x ∷ xs) ys h = trans (cong (h x ++_) (each-++ xs ys h)) (sym (++-assoc (h x) _ _))

------------------------------------------------------------------------
-- Paying in two parts is paying once.

pay-on : Maybe Nat → Nat → Maybe Nat
pay-on nothing  g = nothing
pay-on (just m) g = left-to-pay (suc m) g

in-two-parts : (n f g : Nat) → pay-on (left-to-pay n f) g ≡ left-to-pay n (f + g)
in-two-parts zero    f       g = refl
in-two-parts (suc n) zero    g = refl
in-two-parts (suc n) (suc f) g = in-two-parts n f g

settled-on : (m : Maybe Nat) (g : Nat) (δ : Decisions) (π : Route) (n : Nat) (ks : Keys n) (gs : Guards n) (h : Bits n → A)
           → resume-all g (settle m δ π n ks gs h) ≡ settle (pay-on m g) δ π n ks gs h
settled-on nothing  g δ π n ks gs h = refl
settled-on (just m) g δ π n ks gs h = ++-nil _

------------------------------------------------------------------------
-- In place

in-place  : (p : Plan A) (f g : Nat) (δ : Decisions) (π : Route) → resume-all g (account f δ π p) ≡ account (f + g) δ π p
in-placeC : (m : Maybe Bool) (p q : Plan A) (f g : Nat) (δ : Decisions) (π : Route) (i : ID)
          → resume-all g (accountC m f δ π i p q) ≡ accountC m (f + g) δ π i p q
in-place (block n ks gs h) f g δ π = trans (settled-on (left-to-pay (need n δ ks) f) g δ π n ks gs h)
  (cong (λ m → settle m δ π n ks gs h) (in-two-parts (need n δ ks) f g))
in-place (split i p q)     f g δ π = in-placeC (decided i δ) p q f g δ π i
in-placeC (just false) p q f       g δ π i = in-place p f g δ _
in-placeC (just true)  p q f       g δ π i = in-place q f g δ _
in-placeC nothing      p q zero    g δ π i = ++-nil _
in-placeC nothing      p q (suc f) g δ π i = trans (each-++ (account f _ _ p) _ (go-on g)) (two _++_ (in-place p f g _ _) (in-place q f g _ _))

-- The same for any account, also for one that is not from a run: two resumptions are one.
resumed-twice : (g h : Nat) (is : Account A) → resume-all h (resume-all g is) ≡ resume-all (g + h) is
resumed-twice g h []              = refl
resumed-twice g h (i ∷ is) = trans (each-++ (go-on g i) (resume-all g is) (go-on h)) (two _++_ (item i) (resumed-twice g h is))
  where
  item : (i : Item _) → resume-all h (go-on g i) ≡ go-on (g + h) i
  item (have xs)                                = refl
  item (wait (held δ π (unsplit i p q)))         = in-placeC nothing p q g h δ π i
  item (wait (held δ π (part n ks gs k m))) = trans (settled-on (left-to-pay (suc m) g) h δ π n ks gs k)
    (cong (λ o → settle o δ π n ks gs k) (in-two-parts (suc m) g h))

------------------------------------------------------------------------
-- The account tells what the search returns.

private
  with-answers : {xs ys : List A} {s : Status} → xs ≡ ys → outcome xs s ≡ outcome ys s
  with-answers refl = refl

  join-assoc : (o p q : Outcome A) → join (join o p) q ≡ join o (join p q)
  join-assoc (outcome xs exhausted) (outcome ys t) (outcome zs u) = with-answers (++-assoc xs ys zs)
  join-assoc (outcome xs cut)       (outcome ys t) (outcome zs u) = with-answers (++-assoc xs ys zs)

told-++ : (is js : Account A) → told-by (is ++ js) ≡ join (told-by is) (told-by js)
told-++ []       js = refl
told-++ (i ∷ is) js = trans (cong (join (one i)) (told-++ is js)) (sym (join-assoc (one i) _ _))

told-settled : (price f : Nat) (δ : Decisions) (π : Route) (n : Nat) (ks : Keys n) (gs : Guards n) (h : Bits n → A)
             → paid price f (map h (solved n δ ks gs)) ≡ told-by (settle (left-to-pay price f) δ π n ks gs h)
told-settled zero        f       δ π n ks gs h = sym (with-answers (++-nil _))
told-settled (suc price) zero    δ π n ks gs h = refl
told-settled (suc price) (suc f) δ π n ks gs h = trans (one-less (≤-or-more price f)) (told-settled price f δ π n ks gs h)
  where
  open import CA14C.Contract using (at-fuel)
  one-less : (c : _) → at-fuel {n = suc price} {suc f} c _ ≡ at-fuel {n = price} {f} c _
  one-less (inl _) = refl
  one-less (inr _) = refl

runtime  : (p : Plan A) (f : Nat) (δ : Decisions) (π : Route) → search f δ (tree p) ≡ told-by (account f δ π p)
runtimeC : (m : Maybe Bool) (p q : Plan A) (f : Nat) (δ : Decisions) (π : Route) (i : ID)
         → searchC m f δ i (tree p) (tree q) ≡ told-by (accountC m f δ π i p q)
runtime (block n ks gs h) f δ π = trans (fixed-word n f δ ks gs h) (told-settled (need n δ ks) f δ π n ks gs h)
runtime (split i p q)     f δ π = runtimeC (decided i δ) p q f δ π i
runtimeC (just false) p q f       δ π i = runtime p f δ _
runtimeC (just true)  p q f       δ π i = runtime q f δ _
runtimeC nothing      p q zero    δ π i = refl
runtimeC nothing      p q (suc f) δ π i = trans (two join (runtime p f _ _) (runtime q f _ _)) (sym (told-++ (account f _ _ p) _))

-- The two together: what is seen after a resumption is the outcome of a fresh search with the sum.
as-if-fresh : (p : Plan A) (f g : Nat) (δ : Decisions) → told-by (resume-all g (account f δ [] p)) ≡ search (f + g) δ (tree p)
as-if-fresh p f g δ = trans (cong told-by (in-place p f g δ [])) (sym (runtime p (f + g) δ []))
