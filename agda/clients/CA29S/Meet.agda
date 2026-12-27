{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S, the witness: one path that meets every open key of the evidence, wherever the
-- key comes in the sum. CA27B asks that no other side of the path has an open key, and so
-- it refuses a number that repeats the keys of another one. Here a key may come again
-- anywhere. The path is that of ONE assignment, so a key has the same bit wherever it comes.
module CA29S.Meet where

open import Kics.Base
open import Kics.Bag using (subst)
open import Kics.Runtime using (ID; Supply; Decisions; decided; sameID; Tree; ret; choice; fail; search; status; Exhausted; _≤_)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx)
open import CA15E.Assignments using (Assignment; Agrees; same-key; key-itself)
open import CA15E.Prune using (erase)
open import CA18B.Hints renaming (plain to unhinted)
open import CA18B.Justified using (Known-key; erased; plain-erased)
open import CA19F.Package using (Route; hints-for; plain)
open import CA19F.Program using (Point; distinct; unless-there)
open import CA20F.Support using (support; read)
open import CA22L.Cost using (price; distinct-once)
open import CA27B.Numbers using (sum-asked)
open import CA27B.Path using (Open; Asks; AsksC; Asks-all; paid)
open import CA27B.Right using (Through; guard-at)
open import CA28O.Way using (Decided)

private variable
  Γ : Ctx
  A : Set

------------------------------------------------------------------------
-- 1. The path of `e` through a number, and through the numbers of a sum

-- It comes to a value.
Ends  : Assignment → Natᴸ → Set
EndsC : Bool → Assignment → Natᴸ → Natᴸ → Set
Ends e zeroᴸ           = ⊤
Ends e (sucᴸ a)        = Ends e a
Ends e (choiceᴺ j l r) = EndsC (e j) e l r
Ends e failᴺ           = ⊥
EndsC false e l r = Ends e l
EndsC true  e l r = Ends e r

-- It comes to a choice with key `i`.
On  : Assignment → Natᴸ → ID → Set
OnC : Bool → Assignment → Natᴸ → Natᴸ → ID → Set
On e zeroᴸ           i = ⊥
On e (sucᴸ a)        i = On e a i
On e (choiceᴺ j l r) i = (j ≡ i) ⊎ OnC (e j) e l r i
On e failᴺ           i = ⊥
OnC false e l r i = On e l i
OnC true  e l r i = On e r i

-- In a sum the next number is read only behind a value.
Meets : Assignment → Envᴸ Γ → List (Item Γ) → ID → Set
Meets e γ []          i = ⊥
Meets e γ (unit ∷ us) i = Meets e γ us i
Meets e γ (at x ∷ us) i = On e (valueᴸ x γ) i ⊎ (Ends e (valueᴸ x γ) × Meets e γ us i)

-- THE WITNESS: every key of the evidence that is still open is met.
Witness : Decisions → Assignment → Point → Set
Witness δ e P = (i : ID) → Known-key (support P) i → Open δ i → Meets e (Point.numbers P) (items (Point.sum P)) i

------------------------------------------------------------------------
-- 2. What the guard's tree asks for: the keys that are met, and behind the guard the keys of
-- the answer. So the witness leaves out nothing that the guard asks for.

module _ (e : Assignment) (γ : Envᴸ Γ) (ks : List ID) (T : Tree A) (i : ID) where

  private
    rest : Left → List (Item Γ) → Tree A
    rest o us = erase (items-tree γ ks T o us)
    here-on : Left → Natᴸ → List (Item Γ) → Tree A
    here-on o a us = erase (number-tree γ ks T o a us)

    on-asks : (a : Natᴸ) → On e a i → (o : Left) (us : List (Item Γ)) → Asks e (here-on o a us) i
    on-asks (sucᴸ a)        h       o us = on-asks a h (less-one o) us
    on-asks (choiceᴺ j l r) (inl p) o us = inl p
    on-asks (choiceᴺ j l r) (inr h) o us = inr (by (e j) h)
      where
      by : (b : Bool) → OnC b e l r i → AsksC b e (here-on o l us) (here-on o r us) i
      by false h = on-asks l h o us
      by true  h = on-asks r h o us

    behind : (a : Natᴸ) → Ends e a → (us : List (Item Γ)) → ((o : Left) → Asks e (rest o us) i) → (o : Left) → Asks e (here-on o a us) i
    behind zeroᴸ           c us h o = h o
    behind (sucᴸ a)        c us h o = behind a c us h (less-one o)
    behind (choiceᴺ j l r) c us h o = inr (by (e j) c)
      where
      by : (b : Bool) → EndsC b e l r → AsksC b e (here-on o l us) (here-on o r us) i
      by false c = behind l c us h o
      by true  c = behind r c us h o

  meets-asks : (us : List (Item Γ)) → Meets e γ us i → (o : Left) → Asks e (rest o us) i
  meets-asks (unit ∷ us) h             o = meets-asks us h (less-one o)
  meets-asks (at x ∷ us) (inl h)       o = on-asks (valueᴸ x γ) h o us
  meets-asks (at x ∷ us) (inr (c , h)) o = behind (valueᴸ x γ) c us (meets-asks us h) o

  asks-meets  : (us : List (Item Γ)) (o : Left) → Asks e (rest o us) i → Meets e γ us i ⊎ Asks e T i
  asks-number : (a : Natᴸ) (us : List (Item Γ)) (o : Left) → Asks e (here-on o a us) i → (On e a i ⊎ (Ends e a × Meets e γ us i)) ⊎ Asks e T i
  asks-meets []          (just zero)    h = inr (subst (λ T → Asks e T i) (plain-erased γ ks T T) h)
  asks-meets []          (just (suc _)) ()
  asks-meets []          nothing        ()
  asks-meets (unit ∷ us) o h = asks-meets us (less-one o) h
  asks-meets (at x ∷ us) o h = asks-number (valueᴸ x γ) us o h
  asks-number zeroᴸ           us o h = by (asks-meets us o h)
    where
    by : Meets e γ us i ⊎ Asks e T i → _
    by (inl m) = inl (inr (tt , m))
    by (inr t) = inr t
  asks-number (sucᴸ a)        us o h = asks-number a us (less-one o) h
  asks-number failᴺ           us o ()
  asks-number (choiceᴺ j l r) us o (inl p) = inl (inl (inl p))
  asks-number (choiceᴺ j l r) us o (inr h) = by (e j) h
    where
    Goal : Bool → Set
    Goal b = (((j ≡ i) ⊎ OnC b e l r i) ⊎ (EndsC b e l r × Meets e γ us i)) ⊎ Asks e T i
    one-on : {B C D : Set} → (B ⊎ C) ⊎ D → (((j ≡ i) ⊎ B) ⊎ C) ⊎ D
    one-on (inl (inl b)) = inl (inl (inr b))
    one-on (inl (inr c)) = inl (inr c)
    one-on (inr d)       = inr d
    by : (b : Bool) → AsksC b e (here-on o l us) (here-on o r us) i → Goal b
    by false h = one-on (asks-number l us o h)
    by true  h = one-on (asks-number r us o h)

------------------------------------------------------------------------
-- 3. So a search of the guard that ends has paid for the open keys, for any decisions.

module _ (t : Nat) (P : Point) where

  private
    γ = Point.numbers P
    us = items (Point.sum P)
    -- The tree without its hints
    guard-is : (T : Tree (Nat × Nat) → Set) → T (erase (items-tree γ [] (observePair (Point.after P)) (just t) us)) → T (guard-at t P)
    guard-is F = subst F (erased (Point.sum P) (Point.supply P) t γ (Point.after P) [])

  witness-asks : (δ : Decisions) (e : Assignment) → Witness δ e P → Asks-all e δ (guard-at t P) (support P)
  witness-asks δ e w = guard-is (λ T → Asks-all e δ T (support P)) λ i k n → meets-asks e γ [] (observePair (Point.after P)) i us (w i k n) (just t)

  witness-paid : (m : Nat) (δ : Decisions) (e : Assignment) → Agrees δ e → Witness δ e P → Exhausted (status (search m δ (guard-at t P))) → price (support P) δ ≤ m
  witness-paid m δ e a w = paid (support P) (distinct-once (read γ us)) e m δ (guard-at t P) a (witness-asks δ e w)

-- The evidence lists no key twice, and no others than the sum reads.
listed : (ks : List ID) (i : ID) → Known-key (distinct ks) i → Known-key ks i
listed []       i (() , _)
listed (j ∷ ks) i k = by (unknown-of (distinct ks) j) k
  where
  more : Known-key (distinct ks) i → Known-key (j ∷ ks) i
  more k = let x , p = listed ks i k in inr x , p
  by : (m : Maybe _) → Known-key (unless-there m j (distinct ks)) i → Known-key (j ∷ ks) i
  by (just _) k           = more k
  by nothing  (inl _ , p) = inl tt , p
  by nothing  (inr x , p) = more (x , p)

-- CA27B's condition gives the witness. Its theorem about the guard says so, for a guard that
-- fails when it is paid.
through-witness : (δ : Decisions) (e : Assignment) (P : Point) → Through δ e P → Witness δ e P
through-witness δ e P h i k n = met (asks-meets e γ [] fail i us (just 0) (sum-asked δ e γ [] (fail {A = ⊤}) us h (just 0) i (listed (read γ us) i k) n))
  where
  γ = Point.numbers P
  us = items (Point.sum P)
  met : {B : Set} → B ⊎ ⊥ → B
  met (inl b)  = b
  met (inr ())

------------------------------------------------------------------------
-- 4. What runs: is this path a witness? The answer has its proof with it. It reads the
-- numbers and searches nothing.

module _ (e : Assignment) where

  ends?  : (a : Natᴸ) → Decided (Ends e a)
  endsC? : (b : Bool) (l r : Natᴸ) → Decided (EndsC b e l r)
  ends? zeroᴸ           = inl tt
  ends? (sucᴸ a)        = ends? a
  ends? (choiceᴺ j l r) = endsC? (e j) l r
  ends? failᴺ           = inr λ ()
  endsC? false l r = ends? l
  endsC? true  l r = ends? r

  module _ (i : ID) where

    private
      -- The second is looked at only if the first is refused.
      either? : {P Q : Set} → Decided P → Decided Q → Decided (P ⊎ Q)
      either? (inl p) _       = inl (inl p)
      either? (inr n) (inl q) = inl (inr q)
      either? (inr n) (inr k) = inr λ { (inl p) → n p ; (inr q) → k q }

      both? : {P Q : Set} → Decided P → Decided Q → Decided (P × Q)
      both? (inl p) (inl q) = inl (p , q)
      both? (inl p) (inr n) = inr λ { (_ , q) → n q }
      both? (inr n) _       = inr λ { (p , _) → n p }

      is-it? : (j : ID) → Decided (j ≡ i)
      is-it? j = by (sameID j i) refl
        where
        no : {c : Bool} → c ≡ true → c ≡ false → ⊥
        no refl ()
        by : (c : Bool) → sameID j i ≡ c → Decided (j ≡ i)
        by true  q = inl (same-key j i q)
        by false q = inr λ p → no (subst (λ i → sameID j i ≡ true) p (key-itself j)) q

    on?  : (a : Natᴸ) → Decided (On e a i)
    onC? : (b : Bool) (l r : Natᴸ) → Decided (OnC b e l r i)
    on? zeroᴸ           = inr λ ()
    on? (sucᴸ a)        = on? a
    on? (choiceᴺ j l r) = either? (is-it? j) (onC? (e j) l r)
    on? failᴺ           = inr λ ()
    onC? false l r = on? l
    onC? true  l r = on? r

    meets? : (γ : Envᴸ Γ) (us : List (Item Γ)) → Decided (Meets e γ us i)
    meets? γ []          = inr λ ()
    meets? γ (unit ∷ us) = meets? γ us
    meets? γ (at x ∷ us) = either? (on? (valueᴸ x γ)) (both? (ends? (valueᴸ x γ)) (meets? γ us))

  -- Every open key of a list
  module _ (δ : Decisions) {M : ID → Set} (met? : (i : ID) → Decided (M i)) where

    all-met? : (js : List ID) → Decided ((i : ID) → Known-key js i → Open δ i → M i)
    all-met? []       = inl λ { i (() , _) }
    all-met? (j ∷ js) = by (decided j δ) refl
      where
      no-just : {b : Bool} → _≡_ {A = Maybe Bool} nothing (just b) → ⊥
      no-just ()
      All = (i : ID) → Known-key (j ∷ js) i → Open δ i → M i
      further : (Open δ j → M j) → Decided ((i : ID) → Known-key js i → Open δ i → M i) → Decided All
      further f (inl h) = inl λ { i (inl _ , p) n → subst (λ i → Open δ i → M i) p f n ; i (inr x , p) n → h i (x , p) n }
      further f (inr k) = inr λ h → k λ i (x , p) → h i (inr x , p)
      by : (d : Maybe Bool) → decided j δ ≡ d → Decided All
      by (just b) o = further (λ n → ⊥-elim (no-just (subst (_≡ just b) n o))) (all-met? js)
      by nothing  o = on (met? j)
        where
        on : Decided (M j) → Decided All
        on (inl m) = further (λ _ → m) (all-met? js)
        on (inr k) = inr λ h → k (h j (inl tt , refl) o)

  witness? : (δ : Decisions) (P : Point) → Decided (Witness δ e P)
  witness? δ P = all-met? δ (λ i → meets? i (Point.numbers P) (items (Point.sum P))) (support P)

-- For a route with nothing decided. Without hints nothing is asked.
Witness-route : Assignment → Route → Set
Witness-route e (hints-for t P) = Witness [] e P
Witness-route e plain           = ⊤

witness-route? : (e : Assignment) (r : Route) → Decided (Witness-route e r)
witness-route? e (hints-for t P) = witness? e [] P
witness-route? e plain           = inl tt

-- Some path is one.
Witnessed : Route → Set
Witnessed r = Σ Assignment λ e → Witness-route e r
