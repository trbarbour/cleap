{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30B: what a path asks for before the guard has decided, and what it asks for behind
-- it. CA29S's witness counts only the first. Together they are what a cut search with fuel
-- for all keys but one gives, and all that is needed for "cut".
module CA30B.Behind where

open import Kics.Base
open import Kics.Bag using (sym; subst)
open import Kics.Runtime using (ID; Decisions; decided; Tree; search; status; cut; Exhausted; _≤_)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA15E.Prune using (erase)
open import CA15E.Sound using (Each)
open import CA18B.Hints renaming (plain to unhinted)
open import CA18B.Justified using (Known-key; Coveredᴺ; Coveredᵀ; erased; plain-erased)
open import CA19F.Program using (Point)
open import CA20F.Enough using (InItem; support-reads)
open import CA20F.Support using (support; read)
open import CA22L.Cost using (price; distinct-once)
open import CA27B.Path using (Open; Asks; AsksC; Asks-all; paid)
open import CA27B.Right using (guard-at)
open import CA28O.Way using (Decided)
open import CA29S.Exact using (cut-path; path-cuts)
open import CA29S.Meet

private variable
  Γ : Ctx
  A : Set

------------------------------------------------------------------------
-- 1. The path of `e` gets through the guard: every number comes to a value, and in the end
-- nothing is left to pay.

Paid : Left → Set
Paid (just zero)    = ⊤
Paid (just (suc _)) = ⊥
Paid nothing        = ⊥

Passes  : Assignment → Envᴸ Γ → Left → List (Item Γ) → Set
PassesN : Assignment → Envᴸ Γ → Left → Natᴸ → List (Item Γ) → Set
PassesC : Bool → Assignment → Envᴸ Γ → Left → Natᴸ → Natᴸ → List (Item Γ) → Set
Passes e γ o []          = Paid o
Passes e γ o (unit ∷ us) = Passes e γ (less-one o) us
Passes e γ o (at x ∷ us) = PassesN e γ o (valueᴸ x γ) us
PassesN e γ o zeroᴸ           us = Passes e γ o us
PassesN e γ o (sucᴸ a)        us = PassesN e γ (less-one o) a us
PassesN e γ o (choiceᴺ j l r) us = PassesC (e j) e γ o l r us
PassesN e γ o failᴺ           us = ⊥
PassesC false e γ o l r us = PassesN e γ o l us
PassesC true  e γ o l r us = PassesN e γ o r us

module _ (e : Assignment) (γ : Envᴸ Γ) (ks : List ID) (T : Tree A) where

  private
    rest : Left → List (Item Γ) → Tree A
    rest o us = erase (items-tree γ ks T o us)
    here-on : Left → Natᴸ → List (Item Γ) → Tree A
    here-on o a us = erase (number-tree γ ks T o a us)

  -- What `T` asks for behind the guard, the path asks for if it gets there,
  passes-asks : (i : ID) (o : Left) (us : List (Item Γ)) → Passes e γ o us → Asks e T i → Asks e (rest o us) i
  number-asks : (i : ID) (o : Left) (a : Natᴸ) (us : List (Item Γ)) → PassesN e γ o a us → Asks e T i → Asks e (here-on o a us) i
  passes-asks i (just zero)    [] _ h = subst (λ T → Asks e T i) (sym (plain-erased γ ks T T)) h
  passes-asks i (just (suc _)) [] () h
  passes-asks i nothing        [] () h
  passes-asks i o (unit ∷ us) p h = passes-asks i (less-one o) us p h
  passes-asks i o (at x ∷ us) p h = number-asks i o (valueᴸ x γ) us p h
  number-asks i o zeroᴸ           us p h = passes-asks i o us p h
  number-asks i o (sucᴸ a)        us p h = number-asks i (less-one o) a us p h
  number-asks i o (choiceᴺ j l r) us p h = inr (by (e j) p)
    where
    by : (b : Bool) → PassesC b e γ o l r us → AsksC b e (here-on o l us) (here-on o r us) i
    by false p = number-asks i o l us p h
    by true  p = number-asks i o r us p h

  -- and else it doesn't ask for it.
  asks-split  : (i : ID) (o : Left) (us : List (Item Γ)) → Asks e (rest o us) i → Meets e γ us i ⊎ (Passes e γ o us × Asks e T i)
  asks-splitN : (i : ID) (o : Left) (a : Natᴸ) (us : List (Item Γ)) → Asks e (here-on o a us) i → (On e a i ⊎ (Ends e a × Meets e γ us i)) ⊎ (PassesN e γ o a us × Asks e T i)
  asks-split i (just zero)    [] h = inr (tt , subst (λ T → Asks e T i) (plain-erased γ ks T T) h)
  asks-split i (just (suc _)) [] ()
  asks-split i nothing        [] ()
  asks-split i o (unit ∷ us) h = asks-split i (less-one o) us h
  asks-split i o (at x ∷ us) h = asks-splitN i o (valueᴸ x γ) us h
  asks-splitN i o zeroᴸ us h = by (asks-split i o us h)
    where
    by : Meets e γ us i ⊎ (Passes e γ o us × Asks e T i) → _
    by (inl m) = inl (inr (tt , m))
    by (inr t) = inr t
  asks-splitN i o (sucᴸ a) us h = asks-splitN i (less-one o) a us h
  asks-splitN i o failᴺ    us ()
  asks-splitN i o (choiceᴺ j l r) us (inl p) = inl (inl (inl p))
  asks-splitN i o (choiceᴺ j l r) us (inr h) = by (e j) h
    where
    Goal : Bool → Set
    Goal b = (((j ≡ i) ⊎ OnC b e l r i) ⊎ (EndsC b e l r × Meets e γ us i)) ⊎ (PassesC b e γ o l r us × Asks e T i)
    one-on : {B C D : Set} → (B ⊎ C) ⊎ D → (((j ≡ i) ⊎ B) ⊎ C) ⊎ D
    one-on (inl (inl b)) = inl (inl (inr b))
    one-on (inl (inr c)) = inl (inr c)
    one-on (inr d)       = inr d
    by : (b : Bool) → AsksC b e (here-on o l us) (here-on o r us) i → Goal b
    by false h = one-on (asks-splitN i o l us h)
    by true  h = one-on (asks-splitN i o r us h)

------------------------------------------------------------------------
-- 2. A guard has no other keys than its numbers and what stands behind it.

module _ (ks : List ID) (γ : Envᴸ Γ) (T : Tree A) (after : Coveredᵀ ks T) where

  items-covered  : (o : Left) (us : List (Item Γ)) → Each (InItem ks γ) us → Coveredᵀ ks (erase (items-tree γ [] T o us))
  number-covered : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → Coveredᴺ ks a → Each (InItem ks γ) us → Coveredᵀ ks (erase (number-tree γ [] T o a us))
  items-covered (just zero)    [] _ = subst (Coveredᵀ ks) (sym (plain-erased γ [] T T)) after
  items-covered (just (suc _)) [] _ = tt
  items-covered nothing        [] _ = tt
  items-covered o (unit ∷ us) (_ , h) = items-covered (less-one o) us h
  items-covered o (at x ∷ us) (c , h) = number-covered o (valueᴸ x γ) us c h
  number-covered o zeroᴸ           us c h = items-covered o us h
  number-covered o (sucᴸ a)        us c h = number-covered (less-one o) a us c h
  number-covered o failᴺ           us c h = tt
  number-covered o (choiceᴺ i l r) us (k , cl , cr) h = k , number-covered o l us cl h , number-covered o r us cr h

------------------------------------------------------------------------
-- 3. The guard with its answer

module _ (t : Nat) (P : Point) where

  private
    γ = Point.numbers P
    us = items (Point.sum P)
    T = observePair (Point.after P)
    ks = support P
    guard-is : erase (items-tree γ [] T (just t) us) ≡ guard-at t P
    guard-is = erased (Point.sum P) (Point.supply P) t γ (Point.after P) []

  -- The path pays `t` exactly, and the answer asks for the key.
  Behind : Assignment → ID → Set
  Behind e i = Passes e γ (just t) us × Asks e T i

  -- Every open key of the evidence is met by the guard, or asked for behind it.
  Full : Decisions → Assignment → Set
  Full δ e = (i : ID) → Known-key ks i → Open δ i → Meets e γ us i ⊎ Behind e i

  witness-full : (δ : Decisions) (e : Assignment) → Witness δ e P → Full δ e
  witness-full δ e w i k n = inl (w i k n)

  full-asks : (δ : Decisions) (e : Assignment) → Full δ e → Asks-all e δ (guard-at t P) ks
  full-asks δ e f = subst (λ T → Asks-all e δ T ks) guard-is λ i k n → by i (f i k n)
    where
    by : (i : ID) → Meets e γ us i ⊎ Behind e i → Asks e (erase (items-tree γ [] T (just t) us)) i
    by i (inl m)       = meets-asks e γ [] T i us m (just t)
    by i (inr (p , h)) = passes-asks e γ [] T i (just t) us p h

  asks-full : (δ : Decisions) (e : Assignment) → Asks-all e δ (guard-at t P) ks → Full δ e
  asks-full δ e q i k n = asks-split e γ [] T i (just t) us (subst (λ T → Asks e T i) (sym guard-is) (q i k n))

  -- Enough: so an unknown status is "cut" with such a path, too.
  full-paid : (m : Nat) (δ : Decisions) (e : Assignment) → Agrees δ e → Full δ e → Exhausted (status (search m δ (guard-at t P))) → price ks δ ≤ m
  full-paid m δ e a f = paid ks (distinct-once (read γ us)) e m δ (guard-at t P) a (full-asks δ e f)

  -- The guard's own keys are always listed, so only the answer has to be looked at.
  guard-covered : Coveredᵀ ks T → Coveredᵀ ks (guard-at t P)
  guard-covered c = subst (Coveredᵀ ks) guard-is (items-covered ks γ T c (just t) us (support-reads P))

  -- Needed: `CA29S.Exact.guard-path`, and the path gets to the answer if it needs it.
  cut-full : (m : Nat) (δ : Decisions) → Coveredᵀ ks (guard-at t P) → price ks δ ≤ suc m → status (search m δ (guard-at t P)) ≡ cut
           → Σ Assignment λ e → Agrees δ e × Full δ e
  cut-full m δ c h x = let e , a , q = cut-path ks (distinct-once (read γ us)) m δ (guard-at t P) c h x in e , a , asks-full δ e q

  full-cuts : (m : Nat) (δ : Decisions) (e : Assignment) → price ks δ ≡ suc m → Agrees δ e → Full δ e → status (search m δ (guard-at t P)) ≡ cut
  full-cuts m δ e p a f = path-cuts ks (distinct-once (read γ us)) m δ (guard-at t P) p (e , a , full-asks δ e f)

------------------------------------------------------------------------
-- 4. A path is a witness, or it misses a key of the evidence.

private
  missing : (δ : Decisions) {M : ID → Set} → ((i : ID) → Decided (M i)) → (js : List ID)
          → ((i : ID) → Known-key js i → Open δ i → M i) ⊎ (Σ ID λ i → Known-key js i × Open δ i × (M i → ⊥))
  missing δ met? []       = inl λ { i (() , _) }
  missing δ {M} met? (j ∷ js) = by (decided j δ) refl (missing δ met? js)
    where
    no-just : {b : Bool} → _≡_ {A = Maybe Bool} nothing (just b) → ⊥
    no-just ()
    All = (i : ID) → Known-key (j ∷ js) i → Open δ i → M i
    One : List ID → Set
    One js = Σ ID λ i → Known-key js i × Open δ i × (M i → ⊥)
    more : (Open δ j → M j) → ((i : ID) → Known-key js i → Open δ i → M i) → All
    more f h i (inl _ , p) n = subst (λ i → Open δ i → M i) p f n
    more f h i (inr x , p) n = h i (x , p) n
    by : (d : Maybe Bool) → decided j δ ≡ d → ((i : ID) → Known-key js i → Open δ i → M i) ⊎ One js → All ⊎ One (j ∷ js)
    by d        o (inr (i , (x , p) , r)) = inr (i , (inr x , p) , r)
    by (just b) o (inl h) = inl (more (λ n → ⊥-elim (no-just (subst (_≡ just b) n o))) h)
    by nothing  o (inl h) = on (met? j)
      where
      on : Decided (M j) → All ⊎ One (j ∷ js)
      on (inl m) = inl (more (λ _ → m) h)
      on (inr k) = inr (j , (inl tt , refl) , o , k)

-- A key that only the answer asks for
Only-behind : Nat → Decisions → Assignment → Point → Set
Only-behind t δ e P = Σ ID λ i → Known-key (support P) i × Open δ i × (Meets e (Point.numbers P) (items (Point.sum P)) i → ⊥) × Behind t P e i

-- The two parts of a path that asks for all
resolved-at : (t : Nat) (P : Point) (δ : Decisions) (e : Assignment) → Full t P δ e → Witness δ e P ⊎ Only-behind t δ e P
resolved-at t P δ e f = by (missing δ (λ i → meets? e i (Point.numbers P) (items (Point.sum P))) (support P))
  where
  by : Witness δ e P ⊎ (Σ ID λ i → Known-key (support P) i × Open δ i × (Meets e (Point.numbers P) (items (Point.sum P)) i → ⊥)) → Witness δ e P ⊎ Only-behind t δ e P
  by (inl w)               = inl w
  by (inr (i , k , n , u)) = inr (i , k , n , u , behind (f i k n))
    where
    behind : _ ⊎ Behind t P e i → Behind t P e i
    behind (inl m) = ⊥-elim (u m)
    behind (inr b) = b

-- THE CONVERSE, as far as it goes: under the premises of `guard-path` the path is a witness,
-- or it pays and then the answer asks for a key that the guard didn't. `Controls` has a
-- query where no path is a witness.
resolved : (t : Nat) (P : Point) (m : Nat) (δ : Decisions) → Coveredᵀ (support P) (guard-at t P) → price (support P) δ ≤ suc m → status (search m δ (guard-at t P)) ≡ cut
         → Σ Assignment λ e → Agrees δ e × (Witness δ e P ⊎ Only-behind t δ e P)
resolved t P m δ c h x = let e , a , f = cut-full t P m δ c h x in e , a , resolved-at t P δ e f

-- So the converse holds where a paying path has met whatever the answer asks for,
Adds-nothing : Nat → Decisions → Point → Set
Adds-nothing t δ P = (e : Assignment) → Agrees δ e → Passes e (Point.numbers P) (just t) (items (Point.sum P)) → (i : ID) → Known-key (support P) i → Open δ i
                   → Asks e (observePair (Point.after P)) i → Meets e (Point.numbers P) (items (Point.sum P)) i

cut-witness : (t : Nat) (P : Point) (m : Nat) (δ : Decisions) → Adds-nothing t δ P → Coveredᵀ (support P) (guard-at t P) → price (support P) δ ≤ suc m
            → status (search m δ (guard-at t P)) ≡ cut → Σ Assignment λ e → Agrees δ e × Witness δ e P
cut-witness t P m δ q c h x = by (resolved t P m δ c h x)
  where
  by : (Σ Assignment λ e → Agrees δ e × (Witness δ e P ⊎ Only-behind t δ e P)) → Σ Assignment λ e → Agrees δ e × Witness δ e P
  by (e , a , inl w) = e , a , w
  by (e , a , inr (i , k , n , u , p , s)) = ⊥-elim (u (q e a p i k n s))

-- and so where no path pays.
never-pays : (t : Nat) (δ : Decisions) (P : Point) → ((e : Assignment) → Passes e (Point.numbers P) (just t) (items (Point.sum P)) → ⊥) → Adds-nothing t δ P
never-pays t δ P n e a p = ⊥-elim (n e p)
