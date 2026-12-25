{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19C, closed runs of `Kics.Runtime.search` with results written by hand, and the
-- wrong ways to find a region for an answer.
module CA19C.Controls where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst; each)
open import Kics.Runtime using (search; Outcome; outcome; answers; status; exhausted; cut)
open import CA13H.Language using (Problem; _is_; _≢_)
open import CA15B.Program using (Var; leaf; dead; read; none)
open import CA15B.Link using (Keys; Distinct; tree)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole using (tagged-rows; delivered)
open import CA18C.Controls using (—; F; T; label; x; y; ⟪_,_,_⟫; ⟨_,_,_⟩; v₁; v₂; plain; constantly; one-bit; seen-is; length; kind; success; contradiction; failing; stop)
open import CA19C.Noted hiding (success)
open import CA19C.Linked
open import CA19C.Resumed

-- Three bits, with a key for each: the label of an alternative, x and y.
key : Keys 3
key (inl _)             = []
key (inr (inl _))       = false ∷ []
key (inr (inr (inl _))) = true ∷ []

key-distinct : Distinct 3 key
key-distinct (inl _)             (inl _)             _ = refl
key-distinct (inr (inl _))       (inr (inl _))       _ = refl
key-distinct (inr (inr (inl _))) (inr (inr (inl _))) _ = refl
key-distinct (inl _)             (inr (inl _))       ()
key-distinct (inl _)             (inr (inr (inl _))) ()
key-distinct (inr (inl _))       (inl _)             ()
key-distinct (inr (inl _))       (inr (inr (inl _))) ()
key-distinct (inr (inr (inl _))) (inl _)             ()
key-distinct (inr (inr (inl _))) (inr (inl _))       ()

-- The runtime's search, of a program and of its noted copy
runs : {k : Nat} → Nat → Search 3 k → Outcome (Shown 3 k)
runs f t = search f [] (tree 3 key t)

noted-runs : {k : Nat} → Nat → Search 3 k → Outcome (Success 3 (Shown 3 k))
noted-runs f t = search f [] (tree 3 key (noted 3 (none 3) t))

-- A choice between two programs is the first bit.
alternatives : {k : Nat} → Search 3 k → Search 3 k → Search 3 k
alternatives = read label

always : Bool → Shown 3 1
always b = one-bit (constantly b)

------------------------------------------------------------------------
-- 1. A cut on the left, and an answer on the right

cut-left : Search 3 1
cut-left = alternatives (read x (leaf (one-bit (plain y))) (leaf (always true))) (leaf (always false))

left-is-cut : (runs 1 cut-left ≡ outcome (always false ∷ []) cut)
            × (noted-runs 1 cut-left ≡ outcome ((⟪ T , — , — ⟫ , always false) ∷ []) cut)
left-is-cut = refl , refl

all-the-fuel : noted-runs 2 cut-left ≡ outcome ((⟪ F , F , — ⟫ , one-bit (plain y)) ∷ (⟪ F , T , — ⟫ , always true) ∷ (⟪ T , — , — ⟫ , always false) ∷ []) exhausted
all-the-fuel = refl

-- Replaced in place: the list above. Put behind: the answer from the right comes first.
in-its-place : each (each (map (narrow 3 1 (seen-is true)) (account 3 1 1 (none 3) cut-left)) (onward 3 1 1)) (tagged-rows 3 1)
             ≡ (⟪ F , F , — ⟫ , ⟨ false , false , true ⟩ , v₁ true) ∷ (⟪ F , T , — ⟫ , ⟨ false , true , false ⟩ , v₁ true) ∷ (⟪ F , T , — ⟫ , ⟨ false , true , true ⟩ , v₁ true) ∷ []
in-its-place = refl

put-behind : appended 3 1 1 (none 3) cut-left ≡ (⟪ T , — , — ⟫ , always false) ∷ (⟪ F , F , — ⟫ , one-bit (plain y)) ∷ (⟪ F , T , — ⟫ , always true) ∷ []
put-behind = refl

------------------------------------------------------------------------
-- 2. Equal values from regions of different size

twins : Search 3 1
twins = alternatives (leaf (always true)) (read x dead (leaf (always true)))

twins-found : (runs 2 twins ≡ outcome (always true ∷ always true ∷ []) exhausted)
            × (regions 3 2 (none 3) twins ≡ ⟪ F , — , — ⟫ ∷ ⟪ T , T , — ⟫ ∷ [])
twins-found = refl , refl

-- Four rows and two, in this order
twins-rows : map (λ e → fst (snd e)) (narrow-then-read 3 1 [] (answers (noted-runs 2 twins)))
           ≡ ⟨ false , false , false ⟩ ∷ ⟨ false , false , true ⟩ ∷ ⟨ false , true , false ⟩ ∷ ⟨ false , true , true ⟩ ∷ ⟨ true , true , false ⟩ ∷ ⟨ true , true , true ⟩ ∷ []
twins-rows = refl

-- Wrong: the region of the first one for each equal value. Rows of the first are listed
-- twice, and those of the second not at all.
one-for-all : length (narrow-then-read 3 1 [] (attach (⟪ F , — , — ⟫ ∷ ⟪ F , — , — ⟫ ∷ []) (answers (runs 2 twins)))) ≡ 8
one-for-all = refl

------------------------------------------------------------------------
-- 3. A region that a condition refuses as a whole, and two conditions in a row

refused-region : (map kind (narrowed 3 1 (seen-is true) (answers (noted-runs 2 (alternatives (leaf (always false)) (leaf (one-bit (plain y)))))))
                   ≡ (⟪ F , — , — ⟫ , contradiction) ∷ (⟪ T , — , — ⟫ , success) ∷ [])
               × (map (λ e → fst (snd e)) (narrow-then-read 3 1 (seen-is true) (answers (noted-runs 2 (alternatives (leaf (always false)) (leaf (one-bit (plain y)))))))
                   ≡ ⟨ true , false , true ⟩ ∷ ⟨ true , true , true ⟩ ∷ [])
refused-region = refl , refl

-- Two visible bits, x and y. They must differ, and then the last one must be `true`.
two-seen : Search 3 2
two-seen = alternatives (leaf ((tt , plain x) , plain y)) (read x (leaf ((tt , plain x) , constantly true)) dead)

differ last-true : Problem 2
differ    = inl tt ≢ inr (inl tt) ∷ []
last-true = inl tt is true ∷ []

two-filters : (each (map (narrow 3 2 last-true) (narrowed 3 2 differ (answers (noted-runs 2 two-seen)))) (tagged-rows 3 2)
                ≡ (⟪ F , — , — ⟫ , ⟨ false , false , true ⟩ , v₂ false true) ∷ (⟪ T , F , — ⟫ , ⟨ true , false , false ⟩ , v₂ false true) ∷ (⟪ T , F , — ⟫ , ⟨ true , false , true ⟩ , v₂ false true) ∷ [])
            × (filtered 3 2 last-true (expand-then-filter 3 2 differ (answers (noted-runs 2 two-seen)))
                ≡ narrow-then-read 3 2 (differ ++ last-true) (answers (noted-runs 2 two-seen)))
two-filters = refl , refl

------------------------------------------------------------------------
-- 4. A list without regions isn't enough. Two programs give the same outcome, and the
-- rows behind it are different.

if-false if-true : Search 3 1
if-false = read x (leaf (always true)) dead
if-true  = read x dead (leaf (always true))

same-outcome : (runs 1 if-false ≡ outcome (always true ∷ []) exhausted) × (runs 1 if-true ≡ outcome (always true ∷ []) exhausted)
same-outcome = refl , refl

-- So no function finds the rows from the outcome, for all programs at once.
no-rebuilding : (g : Outcome (Shown 3 1) → List (Tagged 3 1)) → ((t : Search 3 1) → g (runs 1 t) ≡ delivered 3 1 1 [] t) → ⊥
no-rebuilding g h = off (cong first (trans (sym (h if-false)) (h if-true)))
  where
  first : List (Tagged 3 1) → Maybe Bool
  first []                          = nothing
  first ((_ , (_ , (b , _)) , _) ∷ _) = just b
  off : just false ≡ just true → ⊥
  off e = subst (λ { (just true) → ⊥ ; _ → ⊤ }) e tt

-- The noted copies are told apart.
told-apart : (answers (noted-runs 1 if-false) ≡ (⟪ — , F , — ⟫ , always true) ∷ []) × (answers (noted-runs 1 if-true) ≡ (⟪ — , T , — ⟫ , always true) ∷ [])
told-apart = refl , refl

------------------------------------------------------------------------
-- 5. A search that begins with a decision, here for x. To read x costs no fuel then, and
-- the note has to begin with the same decision (`Agree`).

begun : Nat → Outcome (Success 3 (Shown 3 1))
begun f = search f ((key x , true) ∷ []) (tree 3 key (noted 3 ⟪ — , T , — ⟫ (read x dead (leaf (always true)))))

begun-right : begun 0 ≡ outcome ((⟪ — , T , — ⟫ , always true) ∷ []) exhausted
begun-right = refl

-- A program that doesn't read x: noted from nothing, it claims eight rows, and four are right.
unread-start : (noted 3 (none 3) (leaf (always true)) ≡ leaf (⟪ — , — , — ⟫ , always true))
             × ((length (narrow-then-read 3 1 [] (answers (search 0 ((key x , true) ∷ []) (tree 3 key (noted 3 (none 3) (leaf (always true))))))) ≡ 8)
             × (length (narrow-then-read 3 1 [] (answers (search 0 ((key x , true) ∷ []) (tree 3 key (noted 3 ⟪ — , T , — ⟫ (leaf (always true))))))) ≡ 4))
unread-start = refl , refl , refl

-- With no fuel nothing is found, and the status says that something is left.
no-fuel : runs 0 cut-left ≡ outcome [] cut
no-fuel = refl
