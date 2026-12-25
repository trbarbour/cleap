{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18C, closed cases with results written by hand, and the wrong ways.
module CA18C.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language using (Val; Problem; _is_; _≐_; _≢_)
open import CA13H.Store using (start)
open import CA13H.Brute using (same)
open import CA13H.Enumerate using (listed)
open import CA15B.Program using (Bits; Var; Partial; none; leaf; dead; read)
open import CA15B.Regions using (paths)
open import CA15B.Count using (fill)
open import CA15B.Later using (either; settle)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole

pattern — = nothing
pattern F = just false
pattern T = just true

-- Three bits in common: the label of an alternative, and x and y.
label x y : Var 3
label = inl tt
x     = inr (inl tt)
y     = inr (inr (inl tt))

⟪_,_,_⟫ : Maybe Bool → Maybe Bool → Maybe Bool → Partial 3
⟪ l , p , q ⟫ = l , p , q , tt

⟨_,_,_⟩ : Bool → Bool → Bool → Bits 3
⟨ l , p , q ⟩ = l , p , q , tt

plain opposite : {n : Nat} → Var n → Shows n
plain i    = false , just i
opposite i = true , just i

constantly : {n : Nat} → Bool → Shows n
constantly b = b , nothing

one-bit : {n : Nat} → Shows n → Shown n 1
one-bit s = tt , s

pattern v₁ b   = tt , b
pattern v₂ a b = (tt , a) , b

-- Conditions on the visible bits
seen-is : Bool → Problem 1
seen-is b = inl tt is b ∷ []

------------------------------------------------------------------------
-- Three counts. A derivation is one success. A completion is a success with a whole row.
-- The support is the visible results without repetition.

derivations : {n k : Nat} → List (Entry n k) → Nat
derivations []                  = 0
derivations (answered _ _ ∷ es) = suc (derivations es)
derivations (_ ∷ es)            = derivations es

length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

equal : (k : Nat) → Val k → Val k → Bool
equal zero    _       _       = true
equal (suc k) (v , a) (w , b) = equal k v w && same a b

among : (k : Nat) → Val k → List (Val k) → Bool
among k v []       = false
among k v (w ∷ ws) = equal k v w || among k v ws

-- The first of each
fresh : (k : Nat) → List (Val k) → List (Val k) → List (Val k)
fresh k seen []       = []
fresh k seen (v ∷ vs) = by (among k v seen)
  where
  by : Bool → List (Val k)
  by true  = fresh k seen vs
  by false = v ∷ fresh k (v ∷ seen) vs

support : (n k : Nat) → List (Entry n k) → List (Val k)
support n k es = fresh k [] (map (visible {n}) (each es (tagged-rows n k)))

start-account : (f : Nat) → Search 3 1 → List (Entry 3 1)
start-account f t = account 3 1 f (none 3) t

counts : List (Entry 3 1) → Nat × (Nat × Nat)
counts es = derivations es , (length (each es (tagged-rows 3 1)) , length (support 3 1 es))

------------------------------------------------------------------------
-- 1. Two alternatives with the same visible result, `x`, and a bit `y` that nobody reads.
-- The three counts differ, before and after the condition, and the tags are still there.

both-x : Search 3 1
both-x = either (leaf (one-bit (plain x))) (leaf (one-bit (plain x)))

before after : List (Entry 3 1)
before = start-account 1 both-x
after  = map (narrow 3 1 (seen-is true)) before

three-counts : (counts before ≡ (2 , (8 , 2))) × (counts after ≡ (2 , (4 , 1)))
three-counts = refl , refl

rows-after : each after (tagged-rows 3 1)
           ≡ (⟪ F , — , — ⟫ , ⟨ false , true , false ⟩ , v₁ true) ∷ (⟪ F , — , — ⟫ , ⟨ false , true , true ⟩ , v₁ true)
           ∷ (⟪ T , — , — ⟫ , ⟨ true , true , false ⟩ , v₁ true)  ∷ (⟪ T , — , — ⟫ , ⟨ true , true , true ⟩ , v₁ true) ∷ []
rows-after = refl

expanded-first : filtered 3 1 (seen-is true) (expanded 3 1 1 both-x) ≡ each after (tagged-rows 3 1)
expanded-first = refl

------------------------------------------------------------------------
-- 2. Wrong: merging successes that look the same before narrowing. One shows `x`, the
-- other its opposite. Both can show each bit, so one of them seems to be enough.

x-or-not : Search 3 1
x-or-not = either (leaf (one-bit (plain x))) (leaf (one-bit (opposite x)))

covers : (k : Nat) → List (Val k) → List (Val k) → Bool
covers k []       ws = true
covers k (v ∷ vs) ws = among k v ws && covers k vs ws

-- Drops a success if one that is already kept can show all that it can show.
merged : (n k : Nat) → List (Val k) → List (Entry n k) → List (Entry n k)
merged n k kept []                      = []
merged n k kept (e@(answered _ _) ∷ es) = by (covers k (support n k (e ∷ [])) kept)
  where
  by : Bool → List (Entry n k)
  by true  = merged n k kept es
  by false = e ∷ merged n k (support n k (e ∷ []) ++ kept) es
merged n k kept (e ∷ es)                = e ∷ merged n k kept es

unseen-before : support 3 1 (merged 3 1 [] (start-account 1 x-or-not)) ≡ support 3 1 (start-account 1 x-or-not)
unseen-before = refl

-- After the condition the merged account has no row with `x` false. The program returns
-- `true` there.
right-rows wrong-rows : List (Tagged 3 1)
right-rows = delivered 3 1 1 (seen-is true) x-or-not
wrong-rows = each (map (narrow 3 1 (seen-is true)) (merged 3 1 [] (start-account 1 x-or-not))) (tagged-rows 3 1)

merged-too-early : (map (λ e → fst (snd e)) right-rows ≡ ⟨ false , true , false ⟩ ∷ ⟨ false , true , true ⟩ ∷ ⟨ true , false , false ⟩ ∷ ⟨ true , false , true ⟩ ∷ [])
                 × (map (λ e → fst (snd e)) wrong-rows ≡ ⟨ false , true , false ⟩ ∷ ⟨ false , true , true ⟩ ∷ [])
merged-too-early = refl , refl

-- Even a caller that sees only the visible bit can tell, if the kept one is only wider.
-- `x` covers the constant `true`. After the condition there are two derivations, not one.
x-or-true : Search 3 1
x-or-true = either (leaf (one-bit (plain x))) (leaf (one-bit (constantly true)))

lost-derivation : (derivations (map (narrow 3 1 (seen-is true)) (start-account 1 x-or-true)) ≡ 2)
                × (derivations (map (narrow 3 1 (seen-is true)) (merged 3 1 [] (start-account 1 x-or-true))) ≡ 1)
lost-derivation = refl , refl

------------------------------------------------------------------------
-- 3. A success, a contradiction, a failure and a stop, each under its tag

-- The first side shows the constant `false`. On the other side `y` false fails, and `y`
-- true reads x only then.
mixed : Search 3 1
mixed = read label (leaf (one-bit (constantly false))) (read y dead (read x (leaf (one-bit (plain x))) (leaf (one-bit (plain x)))))

data Kind : Set where
  success contradiction failing stop : Kind

kind : {n k : Nat} → Entry n k → Partial n × Kind
kind (answered σ _)   = σ , success
kind (contradicted σ) = σ , contradiction
kind (failed σ)       = σ , failing
kind (stopped σ _ _)  = σ , stop

four-kinds : (map kind (start-account 2 mixed) ≡ (⟪ F , — , — ⟫ , success) ∷ (⟪ T , — , F ⟫ , failing) ∷ (⟪ T , — , T ⟫ , stop) ∷ [])
           × (map kind (map (narrow 3 1 (seen-is true)) (start-account 2 mixed)) ≡ (⟪ F , — , — ⟫ , contradiction) ∷ (⟪ T , — , F ⟫ , failing) ∷ (⟪ T , — , T ⟫ , stop) ∷ [])
four-kinds = refl , refl

-- The stopped path owes the condition. With one more unit of fuel it has a success and a
-- contradiction.
going-on : each (map (narrow 3 1 (seen-is true)) (start-account 2 mixed)) (onward 3 1 1) ≡ map (narrow 3 1 (seen-is true)) (start-account 3 mixed)
going-on = refl

then-kinds : map kind (map (narrow 3 1 (seen-is true)) (start-account 3 mixed))
           ≡ (⟪ F , — , — ⟫ , contradiction) ∷ (⟪ T , — , F ⟫ , failing) ∷ (⟪ T , F , T ⟫ , contradiction) ∷ (⟪ T , T , T ⟫ , success) ∷ []
then-kinds = refl

-- Wrong: a stopped path that forgets what it owes.
forgetful : {n k : Nat} → Entry n k → Entry n k
forgetful (stopped σ u _) = stopped σ u []
forgetful e               = e

owed-forgotten : length (each (each (map (λ e → forgetful (narrow 3 1 (seen-is true) e)) (start-account 2 mixed)) (onward 3 1 1)) (tagged-rows 3 1)) ≡ 2
owed-forgotten = refl

owed-kept : length (each (each (map (narrow 3 1 (seen-is true)) (start-account 2 mixed)) (onward 3 1 1)) (tagged-rows 3 1)) ≡ 1
owed-kept = refl

------------------------------------------------------------------------
-- 4. A bit that is read twice, and bits that are seen and weren't read

again : Search 3 1
again = read x (read x (leaf (one-bit (plain y))) (leaf (one-bit (constantly true)))) dead

-- The second read costs nothing, and its other side has no path. `y` is seen and open.
read-twice : (map kind (start-account 1 again) ≡ (⟪ — , F , — ⟫ , success) ∷ (⟪ — , T , — ⟫ , failing) ∷ [])
           × (counts (start-account 1 again) ≡ (1 , (4 , 2)))
           × (delivered 3 1 1 (seen-is true) again
              ≡ (⟪ — , F , — ⟫ , ⟨ false , false , true ⟩ , v₁ true) ∷ (⟪ — , F , — ⟫ , ⟨ true , false , true ⟩ , v₁ true) ∷ [])
read-twice = refl , refl , refl

-- Wrong: `false` for every bit that wasn't read, before the caller has spoken.
hasty : Entry 3 1 → Entry 3 1
hasty (answered σ a) = by (paths 3 0 (full (settle 3 σ)) (leaf (one-bit (plain y))))
  where
  full : Bits 3 → Partial 3
  full (a , b , c , _) = just a , just b , just c , tt
  by : List _ → Entry 3 1
  by (p ∷ _) = entry 3 1 p
  by []      = failed σ
hasty e = e

chosen-too-early : derivations (map (λ e → narrow 3 1 (seen-is true) (hasty e)) (start-account 1 again)) ≡ 0
chosen-too-early = refl

-- Two visible bits, both open and not read, and a condition that relates them
both-seen : Search 3 2
both-seen = leaf ((tt , plain x) , plain y)

related : delivered 3 2 0 (inl tt ≢ inr (inl tt) ∷ []) both-seen
        ≡ (⟪ — , — , — ⟫ , ⟨ false , false , true ⟩ , v₂ false true) ∷ (⟪ — , — , — ⟫ , ⟨ false , true , false ⟩ , v₂ true false)
        ∷ (⟪ — , — , — ⟫ , ⟨ true , false , true ⟩ , v₂ false true)  ∷ (⟪ — , — , — ⟫ , ⟨ true , true , false ⟩ , v₂ true false) ∷ []
related = refl

------------------------------------------------------------------------
-- 5. The order. If the first bit is the NEWEST unknown, which looks simpler, the store
-- lists the same rows, with the first bit fastest.

swapped : Val 2 → Bits 2
swapped ((_ , b) , a) = a , b , tt

other-order : (map swapped (listed 2 (start 2)) ≡ (false , false , tt) ∷ (true , false , tt) ∷ (false , true , tt) ∷ (true , true , tt) ∷ [])
            × (fill 2 (none 2) ≡ (false , false , tt) ∷ (false , true , tt) ∷ (true , false , tt) ∷ (true , true , tt) ∷ [])
other-order = refl , refl
