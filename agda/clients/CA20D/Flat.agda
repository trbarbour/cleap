{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20D against CA19B's flat list of the branches that stopped. That list is exactly the
-- branches under the held items, one item after the other. Every held item has such a branch.
-- So both accounts call the search cut in the same cases, and the ordered one is never longer.
module CA20D.Flat where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Contract using (≤-or-more)
open import CA18D.Word using (need ; length)
open import CA19B.Plan
open import CA19B.Exact using (can-enter ; entered-some ; is-just)
open import CA19B.Words
open import CA20D.Account
open import CA20D.InPlace using (++-assoc ; ++-nil ; each-++ ; runtime)

private variable
  A B : Set

private
  two : {B C D : Set} (f : B → C → D) {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → f b c ≡ f b′ c′
  two f refl refl = refl

------------------------------------------------------------------------
-- The branches under a held item, named from the root

behind : Route → Branch A → Branch A
behind π (branch r n ks gs g) = branch (π ++ r) n ks gs g

can : Decisions → Branch A → Bool
can δ β = is-just (enter δ (route β))

under-plan : Decisions → Route → Plan A → List (Branch A)
under-plan δ π p = map (behind π) (select (can δ) (branches p))

under : Held A → List (Branch A)
under h = under-plan (decisions h) (position h) (plan-of (work h))

------------------------------------------------------------------------
-- CA19B's test for a stopped branch, at the end of its route

is-left : Maybe Nat → Bool
is-left nothing  = false
is-left (just _) = true

stops-at : Entry → Nat → (n : Nat) → Keys n → Bool
stops-at nothing        f n ks = false
stops-at (just (t , ε)) f n ks = is-left (left-to-pay (t + need n ε ks) f)

short : Nat → Decisions → Branch A → Bool
short f δ β = stops-at (enter δ (route β)) f (width β) (keys β)

private
  dear : (price f : Nat) → flip (affordable price f) ≡ is-left (left-to-pay price f)
  dear zero        f       = refl
  dear (suc price) zero    = refl
  dear (suc price) (suc f) = trans (same (≤-or-more price f)) (dear price f)
    where
    same : (c : _) → flip (affordable (suc price) (suc f)) ≡ flip (affordable price f)
    same _ with ≤-or-more price f
    ... | inl _ = refl
    ... | inr _ = refl

same-test : (f : Nat) (δ : Decisions) (β : Branch A) → stops f δ β ≡ short f δ β
same-test f δ β = trans (cong (_&& flip (affordable (word-price δ β) f)) (consistent-word (route β) δ 0 tt tt))
  (go (enter δ (route β)) (price-word (route β) δ (width β) (keys β)))
  where
  go : (e : Entry) → Price e (width β) (keys β) (word-price δ β) → (at-end e 0 tt tt && flip (affordable (word-price δ β) f)) ≡ stops-at e f (width β) (keys β)
  go nothing        _ = refl
  go (just (t , ε)) c = trans (dear (word-price δ β) f) (cong (λ price → is-left (left-to-pay price f)) (sym c))

------------------------------------------------------------------------
-- Selections

select-ext : (s t : A → Bool) → ((x : A) → s x ≡ t x) → (xs : List A) → select s xs ≡ select t xs
select-ext s t e []       = refl
select-ext s t e (x ∷ xs) = trans (cong (λ b → keep-if b x (select s xs)) (e x)) (cong (keep-if (t x) x) (select-ext s t e xs))

select-++ : (s : A → Bool) (xs ys : List A) → select s (xs ++ ys) ≡ select s xs ++ select s ys
select-++ s []       ys = refl
select-++ s (x ∷ xs) ys = trans (cong (keep-if (s x) x) (select-++ s xs ys)) (kept (s x))
  where
  kept : (b : Bool) → keep-if b x (select s xs ++ select s ys) ≡ keep-if b x (select s xs) ++ select s ys
  kept true  = refl
  kept false = refl

map-++ : (h : A → B) (xs ys : List A) → map h (xs ++ ys) ≡ map h xs ++ map h ys
map-++ h []       ys = refl
map-++ h (x ∷ xs) ys = cong (h x ∷_) (map-++ h xs ys)

-- One side of a split, seen from the root of the plan and from the side
sideways : (s t : Branch A → Bool) (π : Route) (i : ID) (b : Bool) → ((β : Branch A) → s (via i b β) ≡ t β) → (βs : List (Branch A))
         → map (behind π) (select s (map (via i b) βs)) ≡ map (behind (π ▹ (i , b))) (select t βs)
sideways s t π i b e []       = refl
sideways s t π i b e (β ∷ βs) = trans (cong (λ c → map (behind π) (keep-if c (via i b β) (select s (map (via i b) βs)))) (e β)) (go (t β))
  where
  go : (c : Bool) → map (behind π) (keep-if c (via i b β) (select s (map (via i b) βs))) ≡ map (behind (π ▹ (i , b))) (keep-if c β (select t βs))
  go true  = two _∷_ (cong (λ r → branch r (width β) (keys β) (guards β) (result β)) (sym (++-assoc π _ (route β)))) (sideways s t π i b e βs)
  go false = sideways s t π i b e βs

no-side : (s : Branch A → Bool) (π : Route) (i : ID) (b : Bool) → ((β : Branch A) → s (via i b β) ≡ false) → (βs : List (Branch A))
        → map (behind π) (select s (map (via i b) βs)) ≡ []
no-side s π i b e []       = refl
no-side s π i b e (β ∷ βs) = trans (cong (λ c → map (behind π) (keep-if c (via i b β) (select s (map (via i b) βs)))) (e β)) (no-side s π i b e βs)

------------------------------------------------------------------------
-- The flat list is the ordered one, opened

private
  entry : {m : Maybe Bool} (i : ID) (δ : Decisions) → decided i δ ≡ m → (f : Nat) (b : Bool) (β : Branch A)
        → short f δ (via i b β) ≡ stops-at (enterC m δ i b (route β)) f (width β) (keys β)
  entry i δ u f b β = cong (λ m → stops-at (enterC m δ i b (route β)) f (width β) (keys β)) u

  both-sides : (s : Branch A → Bool) (π : Route) (i : ID) (p q : Plan A)
             → map (behind π) (select s (branches (split i p q)))
             ≡ map (behind π) (select s (map (via i false) (branches p))) ++ map (behind π) (select s (map (via i true) (branches q)))
  both-sides s π i p q = trans (cong (map (behind π)) (select-++ s (map (via i false) (branches p)) _)) (map-++ (behind π) (select s (map (via i false) (branches p))) _)

  opened : Account A → List (Branch A)
  opened is = each (waiting is) under

  opened-++ : (is js : Account A) → opened (is ++ js) ≡ opened is ++ opened js
  opened-++ is js = trans (cong (λ hs → each hs under) (each-++ is js waiting-in)) (each-++ (waiting is) _ under)

short-ones  : (p : Plan A) (f : Nat) (δ : Decisions) (π : Route) → map (behind π) (select (short f δ) (branches p)) ≡ each (waiting (account f δ π p)) under
short-ones (block n ks gs g) f δ π = go (left-to-pay (need n δ ks) f)
  where
  go : (m : Maybe Nat) → map (behind π) (keep-if (is-left m) (branch [] n ks gs g) []) ≡ each (waiting (settle m δ π n ks gs g)) under
  go nothing  = refl
  go (just _) = refl
short-ones {A} (split i p q) f δ π = trans (both-sides (short f δ) π i p q) (go (decided i δ) refl f)
  where
  Side : Nat → Bool → Plan A → List (Branch A)
  Side f b p = map (behind π) (select (short f δ) (map (via i b) (branches p)))
  go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → Side f false p ++ Side f true q ≡ each (waiting (accountC m f δ π i p q)) under
  go (just false) u f = trans (two _++_ (sideways _ (short f δ) π i false (entry i δ u f false) (branches p)) (no-side _ π i true (entry i δ u f true) (branches q)))
    (trans (++-nil _) (short-ones p f δ _))
  go (just true)  u f = trans (two _++_ (no-side _ π i false (entry i δ u f false) (branches p)) (sideways _ (short f δ) π i true (entry i δ u f true) (branches q)))
    (short-ones q f δ _)
  go nothing      u (suc f) = trans (two _++_ (open-side false p) (open-side true q)) (sym (opened-++ (account f ((i , false) ∷ δ) _ p) _))
    where
    unit : (e : Entry) (β : Branch A) → stops-at (one-more e) (suc f) (width β) (keys β) ≡ stops-at e f (width β) (keys β)
    unit nothing  β = refl
    unit (just _) β = refl
    open-side : (b : Bool) (p : Plan A) → Side (suc f) b p ≡ each (waiting (account f ((i , b) ∷ δ) (π ▹ (i , b)) p)) under
    open-side b p = trans (sideways _ (short f ((i , b) ∷ δ)) π i b (λ β → trans (entry i δ u (suc f) b β) (unit (enter ((i , b) ∷ δ) (route β)) β)) (branches p))
      (short-ones p f _ _)
  go nothing      u zero = trans (two _++_ (stopped-side false p) (stopped-side true q)) (trans (sym (both-sides (can δ) π i p q)) (sym (++-nil _)))
    where
    unpaid : (e : Entry) (β : Branch A) → stops-at (one-more e) zero (width β) (keys β) ≡ is-just (one-more e)
    unpaid nothing  β = refl
    unpaid (just _) β = refl
    stopped-side : (b : Bool) (p : Plan A) → Side zero b p ≡ map (behind π) (select (can δ) (map (via i b) (branches p)))
    stopped-side b p = trans (sideways _ (λ β → short zero δ (via i b β)) π i b (λ _ → refl) (branches p))
      (sym (sideways _ _ π i b (λ β → sym (trans (entry i δ u zero b β) (trans (unpaid (enter ((i , b) ∷ δ) (route β)) β)
        (sym (cong (λ m → is-just (enterC m δ i b (route β))) u))))) (branches p)))

map-id : (βs : List (Branch A)) → map (behind []) βs ≡ βs
map-id []       = refl
map-id (β ∷ βs) = cong (β ∷_) (map-id βs)

flat : (p : Plan A) (f : Nat) (δ : Decisions) → stopped f δ p ≡ each (waiting (account f δ [] p)) under
flat p f δ = trans (select-ext _ _ (same-test f δ) (branches p)) (trans (sym (map-id _)) (short-ones p f δ []))

------------------------------------------------------------------------
-- Cut detection

Some : List A → Set
Some []      = ⊥
Some (_ ∷ _) = ⊤

-- No held item is there for nothing: it is over at least one branch of the flat list.
some-under : (h : Held A) → Some (under h)
some-under h = go (branches (plan-of (work h))) (entered-some (decisions h) (plan-of (work h)))
  where
  go : (βs : List (Branch _)) → can-enter (decisions h) βs ≡ true → Some (map (behind (position h)) (select (can (decisions h)) βs))
  go []       ()
  go (β ∷ βs) e with can (decisions h) β
  ... | true  = tt
  ... | false = go βs e

-- The search is cut exactly if an item waits, and exactly if the flat list has a branch.
cut-by-items : (is : Account A) → status (told-by is) ≡ cut-if-any (waiting is)
cut-by-items []            = refl
cut-by-items (have xs ∷ is) = cut-by-items is
cut-by-items (wait h ∷ is)  = refl

same-cut : (p : Plan A) (f : Nat) (δ : Decisions) → cut-if-any (stopped f δ p) ≡ cut-if-any (waiting (account f δ [] p))
same-cut p f δ = trans (cong cut-if-any (flat p f δ)) (go (waiting (account f δ [] p)))
  where
  go : (hs : List (Held _)) → cut-if-any (each hs under) ≡ cut-if-any hs
  go []       = refl
  go (h ∷ hs) = begins (under h) (some-under h)
    where
    begins : (βs : List (Branch _)) → Some βs → cut-if-any (βs ++ each hs under) ≡ cut
    begins (_ ∷ _) _ = refl

runtime-cut : (p : Plan A) (f : Nat) (δ : Decisions) → status (search f δ (tree p)) ≡ cut-if-any (waiting (account f δ [] p))
runtime-cut p f δ = trans (cong status (runtime p f δ [])) (cut-by-items (account f δ [] p))

-- The ordered list is never the longer one.
infix 4 _at-most_
_at-most_ : Nat → Nat → Set
m at-most n = Σ Nat λ k → k + m ≡ n

never-longer : (p : Plan A) (f : Nat) (δ : Decisions) → length (waiting (account f δ [] p)) at-most length (stopped f δ p)
never-longer p f δ = subst (λ βs → length (waiting (account f δ [] p)) at-most length βs) (sym (flat p f δ)) (go (waiting (account f δ [] p)))
  where
  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)
  length-++ : (xs ys : List (Branch _)) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)
  go : (hs : List (Held _)) → length hs at-most length (each hs under)
  go []       = zero , refl
  go (h ∷ hs) = begins (under h) (some-under h) (go hs)
    where
    begins : (βs : List (Branch _)) → Some βs → length hs at-most length (each hs under) → suc (length hs) at-most length (βs ++ each hs under)
    begins (β ∷ βs) _ (k , e) = length βs + k , trans (+-suc (length βs + k) (length hs))
      (cong suc (trans (+-assoc (length βs) k _) (trans (cong (length βs +_) e) (sym (length-++ βs _)))))
