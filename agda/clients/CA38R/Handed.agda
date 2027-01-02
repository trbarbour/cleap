{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38R, a direct count with the cap and without it, whoever was there before. First for any sound ledger and safe limits that are handed over, and then for
-- one count of all blocks. `Right` puts the client before it.
module CA38R.Handed where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller-greatest ; smaller-fits)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (+-zero ; ≤-refl ; ≤-trans)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; tuples ; power-of)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; lowest ; highest)
open import CA32D.Many using (Choice)
open import CA36D.Regions using (regions)
open import CA36R.Right using (module For)
open import CA37G.OfBlocks using (around ; one-turn ; unknown-around)
open import CA37G.Packed using (State ; low ; high ; paid ; work ; members ; meet-blocks ; turn ; go ; total ; choices ; unknown)
open import CA37G.Turns using (narrower ; not-higher)
open import CA37R.Parts
open import CA37R.PartsRight using (Inside ; begun-good ; direct-good ; direct-ends ; needed-at-first ; pays-no-more ; all-need ; in-regions ; not-more ; nothing-at-first ; begun-within ; direct-within)
open import CA38D.Cap using (below)
import CA38D.Fewer as F
open import CA38D.Universe using (union-fits ; no-higher ; is-smaller)
open import CA38G.OfBlocks using (First-entries ; turns-pay ; paid-log ; paid-once ; All-differ)
import CA38R.Fewer as Fewer
open import CA38R.First
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)

private variable
  j n : Nat

Meet-at : Limits → Nat → Set
Meet-at k u = (lowest k ≡ u) × (highest k ≡ u)

------------------------------------------------------------------------
-- 1. The cap on any limits

cut-lower : (c : Cap) (j h : Nat) → cut c j h ≤ h
cut-lower with-cap j h = fst (no-higher j h)
cut-lower without  j h = ≤-refl h

cut-within : (c : Cap) (k : Limits) → Fewer.Within (cut-limits c j k) k
cut-within {j} c k = ≤-refl (lowest k) , cut-lower c j (highest k)

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) where
  cut-above : (c : Cap) (h : Nat) → size us ≤ h → size us ≤ cut c j h
  cut-above with-cap h l = subst (size us ≤_) (sym (is-smaller j h)) (smaller-greatest h (power-of j) (size us) l (union-fits as us U))
  cut-above without  h l = l

  cut-safe : (c : Cap) (k : Limits) → Inside k (size us) → Inside (cut-limits c j k) (size us)
  cut-safe c k (l , h) = l , cut-above c (highest k) h

------------------------------------------------------------------------
-- 2. From any sound ledger and safe limits. CA38K's and CA38D's clients are two of those that hand over such.

module _ {j n : Nat} (which : {m : Nat} → Choice m) (as : Family (Block j) n) where
  private
    N = each tuples as

  handed-on : Cap → Ledger n → Limits → Nat → Count j
  handed-on c t k b = direct b (begun which as N t (cut-limits c j k))

  handed-pays : (c : Cap) (t : Ledger n) (k : Limits) (b : Nat) → paid-in-all (parts (handed-on c t k b)) ≤ b
  handed-pays c t k b = subst (λ x → paid-in-all (parts (handed-on c t k b)) ≤ x) (trans (cong (b +_) (nothing-at-first which as N t (cut-limits c j k))) (+-zero b)) (not-more b (begun which as N t (cut-limits c j k)))

  handed-low : (t : Ledger n) (k : Limits) (b : Nat) → highest (whole (handed-on with-cap t k b)) ≤ power-of j
  handed-low t k b = ≤-trans (highest (whole (handed-on with-cap t k b))) (highest (whole (begun which as N t (cut-limits with-cap j k)))) (power-of j) (snd (direct-within b (begun which as N t (cut-limits with-cap j k))))
    (≤-trans (highest (whole (begun which as N t (cut-limits with-cap j k)))) (below j (highest k)) (power-of j) (snd (begun-within which as N t (cut-limits with-cap j k))) (snd (no-higher j (highest k))))

  module _ (t : Ledger n) (s : For.T.Sound j as t) (us : List (Val j)) (U : Lists (D.Some as) us) (k : Limits) (i : Inside k (size us)) where
    handed-safe : (c : Cap) (b : Nat) → Inside (whole (handed-on c t k b)) (size us)
    handed-safe c b = fst (direct-good which as t s us U b _ (begun-good which as t s us U (cut-limits c j k) (cut-safe as us U c k i)))

    handed-ends : (c : Cap) (b : Nat) → in-regions {j} (regions t) ≤ b → Meet-at (whole (handed-on c t k b)) (size us)
    handed-ends c b m = direct-ends which as t s us U b b₀ (begun-good which as t s us U (cut-limits c j k) (cut-safe as us U c k i))
        (≤-trans (all-need (parts b₀)) (in-regions {j} (regions t)) b (needed-at-first which as N t (cut-limits c j k)) m)
      where b₀ = begun which as N t (cut-limits c j k)

    handed-fewer : (b : Nat) → paid-in-all (parts (handed-on with-cap t k b)) ≤ paid-in-all (parts (handed-on without t k b))
    handed-fewer = Fewer.never-dearer as which t s us U (cut-limits with-cap j k) k (cut-within {j} with-cap k) (cut-safe as us U with-cap k i) i

------------------------------------------------------------------------
-- 3. One count of all blocks

module _ {j n : Nat} (as : Family (Block j) n) where
  private
    ms = members as

    first : Cap → State {j}
    first c = from-members c ms

  at-once-pays : (c : Cap) (a : Nat) → First-entries as (a + 0) (turn a (first c))
  at-once-pays c a = turns-pay as 0 (cut c j (total ms)) (a ∷ [])

  at-once-alike : (a : Nat) → All-differ {j} (paid-log as a)
  at-once-alike a = paid-once as a

  at-once-within : (c : Cap) (a : Nat) → paid (turn a (first c)) ≤ a
  at-once-within c a = by (high (first c) ≤ᵇ low (first c))
    where
    by : (b : Bool) → paid (choose b (first c) (go a (work (first c)) (low (first c)) (high (first c)) 0 0)) ≤ a
    by true  = tt
    by false = subst (paid (go a (work (first c)) (low (first c)) (high (first c)) 0 0) ≤_) (+-zero a) (pays-no-more a (work (first c)) (low (first c)) (high (first c)) 0 0)

  at-once-low : (a : Nat) → high (turn a (first with-cap)) ≤ power-of j
  at-once-low a = ≤-trans (high (turn a (first with-cap))) (high (first with-cap)) (power-of j) (not-higher (narrower meet-blocks a (first with-cap)))
    (≤-trans (high (first with-cap)) (below j (total ms)) (power-of j) (fst (smaller-fits (below j (total ms)) _ (high (first with-cap)) (≤-refl (high (first with-cap))))) (snd (no-higher j (total ms))))

  at-once-fewer : (a : Nat) → paid (turn a (first with-cap)) ≤ paid (turn a (first without))
  at-once-fewer a = F.from-the-start meet-blocks (a ∷ []) 0 0 (total ms) (below j (total ms)) ms tt (fst (no-higher j (total ms)))

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where
    private
      most : (c : Cap) → size us ≤ cut c j (total ms)
      most c = cut-above as us U c (total ms) (≤-trans (size us) (high (unknown as)) (total ms) (snd (unknown-around as us U [])) (fst (smaller-fits (total ms) _ (high (unknown as)) (≤-refl (high (unknown as))))))

    at-once-safe : (c : Cap) (a : Nat) → (low (turn a (first c)) ≤ size us) × (size us ≤ high (turn a (first c)))
    at-once-safe c a = around as us U 0 (cut c j (total ms)) tt (most c) (a ∷ [])

    at-once-ends : (c : Cap) (a : Nat) → choices {j} (size ms) ≤ a → (low (turn a (first c)) ≡ size us) × (high (turn a (first c)) ≡ size us)
    at-once-ends c a m = one-turn as us U 0 (cut c j (total ms)) tt (most c) a m

    -- With the cap the limits lie within those without it. CA38D's `Ahead`: the two are at the same place, or the one with the cap has ended, and then it has the number.
    at-once-no-wider : (a : Nat) → (low (turn a (first without)) ≤ low (turn a (first with-cap))) × (high (turn a (first with-cap)) ≤ high (turn a (first without)))
    at-once-no-wider a = by (F.ahead-turn meet-blocks a (first with-cap) (first without) (F.level refl refl (≤-refl (low (first without))) less))
      where
      T = turn a (first with-cap)
      S = turn a (first without)
      t = at-once-safe with-cap a
      s = at-once-safe without a
      less : high (first with-cap) ≤ high (first without)
      less = smaller-greatest (total ms) _ (high (first with-cap)) (≤-trans (high (first with-cap)) (below j (total ms)) (total ms) (fst f) (fst (no-higher j (total ms)))) (snd f)
        where f = smaller-fits (below j (total ms)) _ (high (first with-cap)) (≤-refl (high (first with-cap)))
      by : F.Ahead meet-blocks T S → (low S ≤ low T) × (high T ≤ high S)
      by (F.level _ _ l h)   = l , h
      by (F.stopped m _) = ≤-trans (low S) (size us) (low T) (fst s) (≤-trans (size us) (high T) (low T) (snd t) m) , ≤-trans (high T) (size us) (high S) (≤-trans (high T) (low T) (size us) m (fst t)) (snd s)

