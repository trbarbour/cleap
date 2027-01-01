{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D, the theorems about the client, for any policy.
--
-- * It doesn't matter how the credit is divided, and without a budget it is CA33F's client.
-- * No two questions that are paid have the same members, whoever asks and whatever the regions were at that time.
-- * What the regions have paid adds up to the number of probes, for the regions of the ledger as it is then.
-- * The number of the union is between the limits by region.
-- * If credit and budget are left, each region in which of any four members three share nothing has its number, also if another region has none.

module CA37D.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; smaller-greatest ; +-mono)
open import CA10E.Budgets using (≤-trans)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each)
open import CA30R.Spend using (triple)
open import CA32P.Escape using (answer)
open import CA30R.Ledger using (Ledger ; Limits ; lowest ; highest ; larger ; fresh ; planned)
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (sum ; _⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Right using (module Finish)
open import CA32R.Combined using (many-bounds)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; in-round ; one-then-tail ; module Dropping)
open import CA34K.Once using (Each ; each-map ; Different ; Law)
open import CA34K.Right using (SameKey ; the-law)
open import CA34H.Cliques using (names)
open import CA35D.Right using (Picked ; module Covering)
open import CA35S.Probes using (told)
open import CA35D.Triples using (Four ; four ; Verdict ; verdict ; closed-by ; number-is ; uncovered)
open import CA35K.Record as Record using (all-orders ; keep-has ; keep-keeps)
open import CA35S.Spent using (parts-don't-matter′ ; without-budget ; never-wider ; paid-once ; ended ; module Kept)
open import CA35S.Triples using (counted ; open-four)
open import CA36D.Regions using (regions ; as-family ; limits-in ; all-in ; plus ; part)
open import CA36D.Client using (by-region ; narrowed-by)
open import CA36D.Resumed using () renaming (module Around to Read-by-region)
open import CA36D.Right using () renaming (module Around to By-regions)
open import CA37D.Accounts
open import CA37D.Client
open import CA37D.Turns

private variable
  j n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

------------------------------------------------------------------------
-- 1. For any members and numbers

module _ (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Regional which policy last meet number xs ns steps period
  private
    asks-of = worth ns
    limited = λ (t : Known _) → many-bounds which ns (ledger t)
    rounds  = in-round which 0 ns
    look-by = ask-by-region which policy ns

    law : Law asks-of learn SameKey
    law = the-law meet number xs ns

    first : Hints n → Client
    first zs = opened steps (known (with-zeros zs (fresh ns)) 0 0)

  after : Nat → Hints n → Nat → State
  after b zs a = fst (spend a (opening zs b))

  no-repeat : (b : Nat) (zs : Hints n) (a : Nat) → Different SameKey (paid (after b zs a))
  no-repeat b zs a = turned _ (paid-once asks-of limited rounds last period learn keep look-by law
      (λ t q → keep-has all-orders meet number xs ns t q) (λ t q p → keep-keeps all-orders meet number xs ns t q (question p)) a (first zs) opening-turns b)
    where
    turned : (qs : List (Asked n)) → Different (λ earlier later → SameKey later earlier) qs → Different SameKey qs
    turned []       _        = tt
    turned (q ∷ qs) (d , ds) = each-map (λ p h e → h (sym e)) qs d , turned qs ds

  any-parts : (b : Nat) (zs : Hints n) (as : List Nat) → spend-all as (opening zs b , 0) ≡ spend (sum as) (opening zs b)
  any-parts b zs as = parts-don't-matter′ asks-of limited rounds last period learn keep look-by as (opening zs b)

  -- Without a budget it is the client alone, and with one the limits are never wider than those of the client alone.
  original : (zs : Hints n) (a : Nat) → (client (after 0 zs a) , snd (spend a (opening zs 0))) ≡ resume a (first zs)
  original zs a = fst (without-budget asks-of limited rounds last period learn keep look-by a (first zs) opening-turns 0 [])

  not-wider : (b : Nat) (zs : Hints n) (a : Nat) → best (fst (resume a (first zs))) ⊒ best (client (after b zs a))
  not-wider b zs a = never-wider asks-of limited rounds last period learn keep look-by a (first zs) opening-turns b 0 []

  -- With CA33F's tail that is CA33F's client.
  as-in-CA33F : (group : Nat) (zs : Hints n) (a : Nat) → let module O = Dropping which group meet number xs ns steps period
                                                             module C = Regional which policy (one-then-tail which group ns) meet number xs ns steps period in
                C.resume a (C.opened steps (known (with-zeros zs (fresh ns)) 0 0)) ≡ O.resume a (O.start zs)
  as-in-CA33F group zs a = refl

  -- Each probe is booked once.
  all-booked : (b : Nat) (zs : Hints n) (a : Nat) → all-paid (booked (place (after b zs a))) ≡ probed (after b zs a)
  all-booked b zs a = Place-kept.spend-keeps-place asks-of limited rounds last period learn keep look-by (λ s k → all-paid (booked s) ≡ k)
    (λ t s k q o s′ e h → trans (cong all-paid (is-booked (whose-turn which policy ns t s q o s′ e))) (trans (one-more _ (booked s)) (cong suc h))) a (opening zs b) (none-yet n)

  -- The regions are those of the ledger at that time. Before a split they were others, with the same sum.
  regions-paid : (b : Nat) (zs : Hints n) (a : Nat) → let s = after b zs a in paid-by-all (booked (place s)) (regions (its-ledger s)) ≡ probed s
  regions-paid b zs a = trans (nothing-lost (its-ledger (after b zs a)) (booked (place (after b zs a)))) (all-booked b zs a)

-- This number is between the limits by region. A record, for the reason given in CA35S.Right
module _ (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (steps : List Step) (period : Maybe Nat) where
  private
    module C = Regional which policy last meet number xs (each number xs) steps period

  record Between-at (w : C.State × Nat) (u : Nat) : Set where
    constructor between
    field
      at-least : lowest (C.regional (fst w)) ≤ u
      at-most  : u ≤ highest (C.regional (fst w))

  Between : Hints n → (budget : Nat) (parts : List Nat) → Nat → Set
  Between zs b parts = Between-at (C.spend-all parts (C.opening zs b , 0))

------------------------------------------------------------------------
-- 2. If the limits of all regions meet, those of the union do.

private
  below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  below zero    b       _ = tt
  below (suc a) (suc b) e = below a b e
  below (suc a) zero    ()

  from-below : (a b : Nat) → a ≤ b → (a ≤ᵇ b) ≡ true
  from-below zero    b       _ = refl
  from-below (suc a) (suc b) p = from-below a b p
  from-below (suc a) zero    ()

  plus-meets : (k r : Limits) → meets k ≡ true → meets r ≡ true → meets (plus k r) ≡ true
  plus-meets k r c d = from-below (highest k + highest r) (lowest k + lowest r) (+-mono (highest k) (lowest k) (highest r) (lowest r) (below (highest k) (lowest k) c) (below (highest r) (lowest r) d))

  no-greater : (a b : Nat) → smaller a b ≤ b
  no-greater a b = by (a ≤ᵇ b) refl
    where
    by : (d : Bool) → (a ≤ᵇ b) ≡ d → choose d a b ≤ b
    by true  e = below a b e
    by false _ = ≤-refl b

  no-smaller : (a b : Nat) → b ≤ larger a b
  no-smaller a b = by (a ≤ᵇ b) refl
    where
    by : (d : Bool) → (a ≤ᵇ b) ≡ d → b ≤ choose d b a
    by true  _ = ≤-refl b
    by false e = ≤-trans b (suc b) a (≤-suc b b (≤-refl b)) (beyond a b e)
      where
      beyond : (a b : Nat) → (a ≤ᵇ b) ≡ false → suc b ≤ a
      beyond zero    b       ()
      beyond (suc a) zero    _ = tt
      beyond (suc a) (suc b) e = beyond a b e

  narrower-meets : (k r : Limits) → meets r ≡ true → meets (narrower k r) ≡ true
  narrower-meets k r c = from-below (smaller (highest k) (highest r)) (larger (lowest k) (lowest r))
    (≤-trans (smaller (highest k) (highest r)) (highest r) (larger (lowest k) (lowest r)) (no-greater (highest k) (highest r))
      (≤-trans (highest r) (lowest r) (larger (lowest k) (lowest r)) (below (highest r) (lowest r) c) (no-smaller (lowest k) (lowest r))))

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) where

  Closed : Region n → Set
  Closed g = meets (limits-in which ns t g) ≡ true

  sums-meet : (gs : List (Region n)) → Each Closed gs → meets (all-in which ns t gs) ≡ true
  sums-meet []       _        = refl
  sums-meet (g ∷ gs) (c , cs) = plus-meets (limits-in which ns t g) (all-in which ns t gs) c (sums-meet gs cs)

  all-closed : (g h : Region n) (gs : List (Region n)) → regions t ≡ g ∷ h ∷ gs → Each Closed (regions t) → (k : Limits) → meets (by-region which ns t k) ≡ true
  all-closed g h gs e cs k = by (meets k) refl
    where
    by : (b : Bool) → meets k ≡ b → meets (choose b k (narrowed-by which ns t (regions t) k)) ≡ true
    by true  m = m
    by false _ = subst (λ rs → meets (narrowed-by which ns t rs k) ≡ true) (sym e)
      (narrower-meets k (all-in which ns t (g ∷ h ∷ gs)) (subst (λ rs → meets (all-in which ns t rs) ≡ true) e (sums-meet (regions t) cs)))

------------------------------------------------------------------------
-- 3. For members that each show finitely many things

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two-tight d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open Covering d Shows listed meet meet-exact number number-right using (Covered ; Open ; closed-inside ; uncovered-right)
  open By-regions d Shows listed meet meet-exact number number-right using (part-sound)
  open Read-by-region d Shows listed meet meet-exact number number-right using (by-region-right)

  -- The members of a region
  its : {n : Nat} → Family X n → (g : Region n) → Family X (size g)
  its xs g = each (at xs) (as-family g)

  -- Four different members, each three of which really share something
  Share : {n : Nat} → Family X n → Four n → Set
  Share {n} xs (four m k j i) = Picked (i ∷ j ∷ k ∷ m ∷ []) (names (everyone n)) ×
    ((asked (triple k j i) ≡ 0 → ⊥) × ((asked (triple m j i) ≡ 0 → ⊥) × ((asked (triple m k i) ≡ 0 → ⊥) × (asked (triple m k j) ≡ 0 → ⊥))))
    where
    asked = answer meet number xs

  private
    -- If the verdict names four at a sound ledger, they are so.
    named-share : {n : Nat} (xs : Family X n) (ns : Family Nat n) → ns ≡ each number xs → (t : Ledger n) → Sound xs t → (f : Four n) (fs : List (Four n)) → verdict ns t ≡ uncovered f fs → Share xs f
    named-share xs _ refl t s f fs e = by f (uncovered-right xs t s f fs e)
      where
      by : (f : Four _) → Open xs t s f → Share xs f
      by (four _ _ _ _) o = o

    not-covered : {n : Nat} (xs : Family X n) → Covered xs → (f : Four n) → Share xs f → ⊥
    not-covered xs c (four m k j i) (q , a , b , e , f) = by (c i j k m q)
      where
      by : _ → ⊥
      by (inl z)             = a z
      by (inr (inl z))       = b z
      by (inr (inr (inl z))) = e z
      by (inr (inr (inr z))) = f z

    numbers : {m n : Nat} (xs : Family X n) (ps : Family (Var n) m) → each (at (each number xs)) ps ≡ each number (each (at xs) ps)
    numbers {zero}  xs _        = refl
    numbers {suc m} xs (ps , p) = trans (cong (_, at (each number xs) p) (numbers xs ps)) (cong (each number (each (at xs) ps) ,_) (at-each number xs p))

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs (each number xs) zs)
           (steps : List Step) (period : Maybe Nat) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) (b : Nat) where
    private
      N = each number xs
      limited : Known n → Limits
      limited t = many-bounds which N (ledger t)
    open Regional which policy last meet number xs N steps period

    private
      Good : Known n → Limits → Set
      Good t k = Sound xs (ledger t) × Inside k (size us)

      enclosed : (t : Known n) → Sound xs (ledger t) → Inside (limited t) (size us)
      enclosed t s = many-enclosed xs which (ledger t) s (planned (ledger t)) us U

      checked : (t : Known n) (k : Limits) → Good t k → Good t (narrower k (limited t))
      checked t k (s , l , m) = s , larger-least (lowest k) (lowest (limited t)) (size us) l (fst i) , smaller-greatest (highest k) (highest (limited t)) (size us) m (snd i)
        where
        i = enclosed t s

      after-solve : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (learn t q) k
      after-solve t k q _ (s , i) = subst (Sound xs) (sym (learns meet number xs N t q)) (solved-sound xs (ledger t) (question q) s) , i

      after-probe : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (keep t q) k
      after-probe t k q _ (s , i) = each-answer all-orders xs (Sound xs) (λ l q s → solved-sound xs l q s) t q s , i

      end : Nat → State
      end a = fst (spend a (opening zs b))

      good : (a : Nat) → Good (ledger-of (client (end a))) (best (client (end a)))
      good a = Kept.spend-keeps (worth N) limited (in-round which 0 N) last period learn keep (ask-by-region which policy N) Good checked after-solve after-probe a (opening zs b)
        (Keeps.next-keeps (worth N) limited (in-round which 0 N) last period Good checked steps _ _ (zeros-sound xs zs e , enclosed (known (with-zeros zs (fresh N)) 0 0) (zeros-sound xs zs e)))

      in-whole : (a : Nat) → Inside (limits (end a)) (size us)
      in-whole a = by (meets (best (client (end a))))
        where
        t = its-ledger (end a)
        k = best (client (end a))
        by : (m : Bool) → Inside (choose m k (closed-by (verdict N t) k)) (size us)
        by true  = snd (good a)
        by false = closed-inside xs t (fst (good a)) us U k (snd (good a))

    -- The number is between the limits.
    around : (a : Nat) → Inside (regional (end a)) (size us)
    around a = by-region-right xs us U which (its-ledger (end a)) (fst (good a)) (limits (end a)) (in-whole a)

    private
      moved : {w v : State × Nat} → w ≡ v → Inside (regional (fst v)) (size us) → Between-at which policy last meet number xs steps period w (size us)
      moved refl (h , h′) = between h h′

    -- And however the credit is divided
    around-parts : (parts : List Nat) → Between which policy last meet number xs steps period zs b parts (size us)
    around-parts parts = moved {spend-all parts (opening zs b , 0)} {spend (sum parts) (opening zs b)} (any-parts which policy last meet number xs N steps period b zs parts) (around (sum parts))

    ----------------------------------------------------------------------
    -- 4. Why solves are left

    -- This region's limits meet, or it has four members that share too much.
    Settled : State → Region n → Set
    Settled s g = Closed which N (its-ledger s) g ⊎ Σ (Four (size g)) (Share (its xs g))

    data Left-over (s : State) : Set where
      number-known : meets (limits s) ≡ true → Left-over s
      no-budget    : budget s ≡ 0 → Left-over s
      four-share   : Σ (Four n) (Share xs) → Left-over s      -- with one region
      by-regions   : (g h : Region n) (gs : List (Region n)) → regions (its-ledger s) ≡ g ∷ h ∷ gs → Each (Settled s) (regions (its-ledger s)) → Left-over s

    private
      -- What the limits make of the client's own ones and of a number
      in-limits : (k : Limits) (v : Verdict n) → meets k ≡ true ⊎ Σ Nat (λ u → v ≡ number-is u) → meets (choose (meets k) k (closed-by v k)) ≡ true
      in-limits k v (inl m)       = trans (cong (λ b → meets (choose b k (closed-by v k))) m) m
      in-limits k v (inr (u , e)) = by (meets k) refl
        where
        by : (b : Bool) → meets k ≡ b → meets (choose b k (closed-by v k)) ≡ true
        by true  m = m
        by false _ = trans (cong (λ v → meets (closed-by v k)) e) (from-below u u (≤-refl u))

      region-settled : (s : State) → Sound xs (its-ledger s) → (g : Region n) → Region-done which policy N (ledger-of (client s)) g → Settled s g
      region-settled s h g (closed m)       = inl m
      region-settled s h g (blocked f fs e) = inr (f , named-share (its xs g) _ (numbers xs (as-family g)) (part (its-ledger s) (as-family g)) (part-sound xs (its-ledger s) h (as-family g)) f fs e)

      why : (s : State) → Sound xs (its-ledger s) →
            (meets (best (client s)) ≡ true) ⊎ ((budget s ≡ 0) ⊎ Σ (All-done which policy N (ledger-of (client s))) λ v → ask-by-region which policy N (ledger-of (client s)) (place s) ≡ told v) → Left-over s
      why s h (inl m)                                = number-known (in-limits (best (client s)) (verdict N (its-ledger s)) (inl m))
      why s h (inr (inl z))                          = no-budget z
      why s h (inr (inr (in-one (counted u e) , _)))      = number-known (in-limits (best (client s)) (verdict N (its-ledger s)) (inr (u , e)))
      why s h (inr (inr (in-one (open-four f fs e) , _))) = four-share (f , named-share xs N refl (its-ledger s) h f fs e)
      why s h (inr (inr (in-regions g k gs e ds , _)))    = by-regions g k gs e (each-map (region-settled s h) (regions (its-ledger s)) ds)

    when-left : (a l : Nat) → snd (spend a (opening zs b)) ≡ suc l → Left-over (end a)
    when-left a l h = why (end a) (fst (good a)) (ended (worth N) limited (in-round which 0 N) last period learn keep (ask-by-region which policy N) a l (opening zs b) h)

    -- So with several regions, credit and budget left, a region of which any four members have three that share nothing is closed, whatever the others are.
    each-on-its-own : (s : State) → Each (Settled s) (regions (its-ledger s)) → Each (λ g → Covered (its xs g) → Closed which N (its-ledger s) g) (regions (its-ledger s))
    each-on-its-own s = each-map (λ g → λ { (inl m) _ → m ; (inr (f , o)) c → ⊥-elim (not-covered (its xs g) c f o) }) (regions (its-ledger s))

    -- And if all are so, the number is known.
    all-covered : (s : State) (g h : Region n) (gs : List (Region n)) → regions (its-ledger s) ≡ g ∷ h ∷ gs → Each (Settled s) (regions (its-ledger s)) → Each (λ g → Covered (its xs g)) (regions (its-ledger s)) → meets (regional s) ≡ true
    all-covered s g h gs e ds cs = all-closed which N (its-ledger s) g h gs e (both (regions (its-ledger s)) (each-on-its-own s ds) cs) (limits s)
      where
      both : {P Q : Region n → Set} (rs : List (Region n)) → Each (λ g → P g → Q g) rs → Each P rs → Each Q rs
      both []       _        _        = tt
      both (r ∷ rs) (f , fs) (p , ps) = f p , both rs fs ps

------------------------------------------------------------------------
-- 5. CA27F's blocks

module _ (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (b : Nat) where
  open Regional which policy last joint tuples as (each tuples as) steps period

  union-between : (us : List (Val j)) → Lists (D.Some as) us → (parts : List Nat) → Between which policy last joint tuples as steps period (Zeros.proved way as tried) b parts (size us)
  union-between us U = Around.around-parts (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U (Zeros.proved way as tried) (zeros-empty way as tried) steps period which policy last b

  blocks-pay-once : (a : Nat) → Different SameKey (paid (after which policy last joint tuples as (each tuples as) steps period b (Zeros.proved way as tried) a))
  blocks-pay-once = no-repeat which policy last joint tuples as (each tuples as) steps period b (Zeros.proved way as tried)
