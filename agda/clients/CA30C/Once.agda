{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30C, what runs: CA29S's test of a path, with one walk. CA29S goes along the path
-- again for each key of the evidence. Here the path is followed once, and each key that it
-- meets is marked in CA19G's index. Then each open key of the sum is looked up. The answer
-- has its proof with it, and it is about the same witness.
module CA30C.Once where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import Kics.Runtime using (ID; Decisions; sameID)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx)
open import CA15E.Assignments using (Assignment; same-key; key-itself)
open import CA18B.Hints using (Item; unit; at; items)
open import CA18B.Justified using (Known-key)
open import CA19F.Package using (Route; hints-for; plain)
open import CA19F.Program using (Point)
open import CA19F.Right using (known-distinct)
open import CA19G.Index using (Index; none; node; find)
open import CA20F.Support using (read)
open import CA27B.Path using (Open)
open import CA28O.Way using (Decided)
open import CA29S.Meet using (Ends; EndsC; On; OnC; Meets; Witness; Witness-route; listed; all-met?)

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. A set of keys. To mark a key and to look for it is one way down the index, as long as
-- the key. A key that is marked twice is there once.

mark : ID → Index ⊤ → Index ⊤
mark []          none          = node (tt ∷ []) none none
mark []          (node _ l r)  = node (tt ∷ []) l r
mark (false ∷ i) none          = node [] (mark i none) none
mark (false ∷ i) (node xs l r) = node xs (mark i l) r
mark (true ∷ i)  none          = node [] none (mark i none)
mark (true ∷ i)  (node xs l r) = node xs l (mark i r)

some : List ⊤ → Bool
some []      = false
some (_ ∷ _) = true

has : ID → Index ⊤ → Bool
has i t = some (find i t)

or-as : Bool → Bool → Bool
or-as true  _ = true
or-as false b = b

has-mark : (i j : ID) (t : Index ⊤) → has j (mark i t) ≡ or-as (sameID i j) (has j t)
has-mark []          []          none         = refl
has-mark []          []          (node _ l r) = refl
has-mark []          (false ∷ j) none         = refl
has-mark []          (false ∷ j) (node _ l r) = refl
has-mark []          (true ∷ j)  none         = refl
has-mark []          (true ∷ j)  (node _ l r) = refl
has-mark (false ∷ i) []          none         = refl
has-mark (false ∷ i) []          (node _ l r) = refl
has-mark (false ∷ i) (false ∷ j) none         = has-mark i j none
has-mark (false ∷ i) (false ∷ j) (node _ l r) = has-mark i j l
has-mark (false ∷ i) (true ∷ j)  none         = refl
has-mark (false ∷ i) (true ∷ j)  (node _ l r) = refl
has-mark (true ∷ i)  []          none         = refl
has-mark (true ∷ i)  []          (node _ l r) = refl
has-mark (true ∷ i)  (false ∷ j) none         = refl
has-mark (true ∷ i)  (false ∷ j) (node _ l r) = refl
has-mark (true ∷ i)  (true ∷ j)  none         = has-mark i j none
has-mark (true ∷ i)  (true ∷ j)  (node _ l r) = has-mark i j r

Has : Index ⊤ → ID → Set
Has t i = has i t ≡ true

marked : (j i : ID) (t : Index ⊤) → Has (mark j t) i → (j ≡ i) ⊎ Has t i
marked j i t h = by (sameID j i) refl (trans (sym (has-mark j i t)) h)
  where
  by : (b : Bool) → sameID j i ≡ b → or-as b (has i t) ≡ true → (j ≡ i) ⊎ Has t i
  by true  q _ = inl (same-key j i q)
  by false q h = inr h

mark-new : (i : ID) (t : Index ⊤) → Has (mark i t) i
mark-new i t rewrite has-mark i i t | key-itself i = refl

mark-old : (j i : ID) (t : Index ⊤) → Has t i → Has (mark j t) i
mark-old j i t h = trans (has-mark j i t) (by (sameID j i))
  where
  by : (b : Bool) → or-as b (has i t) ≡ true
  by true  = refl
  by false = h

------------------------------------------------------------------------
-- 2. One walk along the path of `e` through all numbers of the sum. The next number begins
-- where the last one has a value, and a failure ends the walk. A key that comes again gets
-- the same bit, because the path is one assignment.

module _ (e : Assignment) (γ : Envᴸ Γ) where

  walk   : List (Item Γ) → Index ⊤ → Index ⊤
  along  : Natᴸ → List (Item Γ) → Index ⊤ → Index ⊤
  alongC : Bool → Natᴸ → Natᴸ → List (Item Γ) → Index ⊤ → Index ⊤
  walk []          t = t
  walk (unit ∷ us) t = walk us t
  walk (at x ∷ us) t = along (valueᴸ x γ) us t
  along zeroᴸ           us t = walk us t
  along (sucᴸ a)        us t = along a us t
  along (choiceᴺ j l r) us t = alongC (e j) l r us (mark j t)
  along failᴺ           us t = t
  alongC false l r us t = along l us t
  alongC true  l r us t = along r us t

  -- What is marked in the end was marked before or is met on the path, and all of that is.
  module _ (i : ID) where

    walk-met   : (us : List (Item Γ)) (t : Index ⊤) → Has (walk us t) i → Has t i ⊎ Meets e γ us i
    along-met  : (a : Natᴸ) (us : List (Item Γ)) (t : Index ⊤) → Has (along a us t) i → Has t i ⊎ (On e a i ⊎ (Ends e a × Meets e γ us i))
    alongC-met : (b : Bool) (l r : Natᴸ) (us : List (Item Γ)) (t : Index ⊤) → Has (alongC b l r us t) i → Has t i ⊎ (OnC b e l r i ⊎ (EndsC b e l r × Meets e γ us i))
    walk-met []          t h = inl h
    walk-met (unit ∷ us) t h = walk-met us t h
    walk-met (at x ∷ us) t h = along-met (valueᴸ x γ) us t h
    along-met zeroᴸ           us t h = by (walk-met us t h)
      where
      by : Has t i ⊎ Meets e γ us i → _
      by (inl h) = inl h
      by (inr m) = inr (inr (tt , m))
    along-met (sucᴸ a)        us t h = along-met a us t h
    along-met failᴺ           us t h = inl h
    along-met (choiceᴺ j l r) us t h = by (alongC-met (e j) l r us (mark j t) h)
      where
      first : (j ≡ i) ⊎ Has t i → _
      first (inl p) = inr (inl (inl p))
      first (inr h) = inl h
      by : Has (mark j t) i ⊎ _ → _
      by (inl h)       = first (marked j i t h)
      by (inr (inl o)) = inr (inl (inr o))
      by (inr (inr m)) = inr (inr m)
    alongC-met false l r us t h = along-met l us t h
    alongC-met true  l r us t h = along-met r us t h

    walk-keeps   : (us : List (Item Γ)) (t : Index ⊤) → Has t i → Has (walk us t) i
    along-keeps  : (a : Natᴸ) (us : List (Item Γ)) (t : Index ⊤) → Has t i → Has (along a us t) i
    alongC-keeps : (b : Bool) (l r : Natᴸ) (us : List (Item Γ)) (t : Index ⊤) → Has t i → Has (alongC b l r us t) i
    walk-keeps []          t h = h
    walk-keeps (unit ∷ us) t h = walk-keeps us t h
    walk-keeps (at x ∷ us) t h = along-keeps (valueᴸ x γ) us t h
    along-keeps zeroᴸ           us t h = walk-keeps us t h
    along-keeps (sucᴸ a)        us t h = along-keeps a us t h
    along-keeps failᴺ           us t h = h
    along-keeps (choiceᴺ j l r) us t h = alongC-keeps (e j) l r us (mark j t) (mark-old j i t h)
    alongC-keeps false l r us t h = along-keeps l us t h
    alongC-keeps true  l r us t h = along-keeps r us t h

    walk-marks : (us : List (Item Γ)) (t : Index ⊤) → Meets e γ us i → Has (walk us t) i
    on-marks   : (a : Natᴸ) (us : List (Item Γ)) (t : Index ⊤) → On e a i → Has (along a us t) i
    onC-marks  : (b : Bool) (l r : Natᴸ) (us : List (Item Γ)) (t : Index ⊤) → OnC b e l r i → Has (alongC b l r us t) i
    end-marks  : (a : Natᴸ) (us : List (Item Γ)) (t : Index ⊤) → Ends e a → Meets e γ us i → Has (along a us t) i
    endC-marks : (b : Bool) (l r : Natᴸ) (us : List (Item Γ)) (t : Index ⊤) → EndsC b e l r → Meets e γ us i → Has (alongC b l r us t) i
    walk-marks []          t ()
    walk-marks (unit ∷ us) t m             = walk-marks us t m
    walk-marks (at x ∷ us) t (inl o)       = on-marks (valueᴸ x γ) us t o
    walk-marks (at x ∷ us) t (inr (c , m)) = end-marks (valueᴸ x γ) us t c m
    on-marks (sucᴸ a)        us t o          = on-marks a us t o
    on-marks (choiceᴺ j l r) us t (inl refl) = alongC-keeps (e i) l r us (mark i t) (mark-new i t)
    on-marks (choiceᴺ j l r) us t (inr o)    = onC-marks (e j) l r us (mark j t) o
    on-marks zeroᴸ           us t ()
    on-marks failᴺ           us t ()
    onC-marks false l r us t o = on-marks l us t o
    onC-marks true  l r us t o = on-marks r us t o
    end-marks zeroᴸ           us t c m = walk-marks us t m
    end-marks (sucᴸ a)        us t c m = end-marks a us t c m
    end-marks (choiceᴺ j l r) us t c m = endC-marks (e j) l r us (mark j t) c m
    end-marks failᴺ           us t ()
    endC-marks false l r us t c m = end-marks l us t c m
    endC-marks true  l r us t c m = end-marks r us t c m

------------------------------------------------------------------------
-- 3. The test. The path's index is made once, and asked for each key of a list.

in? : (t : Index ⊤) (i : ID) → Decided (Has t i)
in? t i = by (has i t) refl
  where
  no : {c : Bool} → c ≡ true → c ≡ false → ⊥
  no refl ()
  by : (b : Bool) → has i t ≡ b → Decided (Has t i)
  by true  q = inl q
  by false q = inr λ h → no h q

map-decided : {P Q : Set} → (P → Q) → (Q → P) → Decided P → Decided Q
map-decided f g (inl p) = inl (f p)
map-decided f g (inr n) = inr λ q → n (g q)

module _ (e : Assignment) (δ : Decisions) (P : Point) where

  private
    γ = Point.numbers P
    us = items (Point.sum P)
    only-new : {i : ID} → Has none i ⊎ Meets e γ us i → Meets e γ us i
    only-new (inl ())
    only-new (inr m) = m

  -- Every open key of the list is met.
  Met : List ID → Set
  Met ks = (i : ID) → Known-key ks i → Open δ i → Meets e γ us i

  met? : (ks : List ID) → Decided (Met ks)
  met? ks = map-decided
    (λ h i k n → only-new (walk-met e γ i us none (h i k n)))
    (λ w i k n → walk-marks e γ i us none (w i k n))
    (all-in (walk e γ us none))
    where
    all-in : (t : Index ⊤) → Decided ((i : ID) → Known-key ks i → Open δ i → Has t i)
    all-in t = all-met? e δ (in? t) ks

  -- `Witness` is about the list of the evidence. Here the keys are taken as the sum reads
  -- them, repetitions as well: to leave these out costs as many ways down an index.
  once? : Decided (Witness δ e P)
  once? = map-decided
    (λ w i k → w i (listed (read γ us) i k))
    (λ w i k → w i (known-distinct (read γ us) i k))
    (met? (read γ us))

once-route? : (e : Assignment) (r : Route) → Decided (Witness-route e r)
once-route? e (hints-for t P) = once? e [] P
once-route? e plain           = inl tt
