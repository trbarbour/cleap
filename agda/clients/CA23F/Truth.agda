{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23F, the number that the bounds are about. `final` is CA20C's table of assignments,
-- filtered by whether the plan has a result under each one. No fuel and no search are in it.
-- Here: it is also the sum over the plan's blocks of their solutions, each with its weight.
module CA23F.Truth where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (to ; from ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA18D.Word
open import CA18D.Paths using (fitting-once)
open import CA18D.Order using (walk ; walkC ; walk-fitting ; select-map ; select-++ ; select-swap)
open import CA19B.Told using (solved ; solved-models)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA19B.Table using (follow ; unguarded)
open import CA20C.Ends
open import CA20C.Assign using (assigned ; result-under ; fate)
open import CA20C.Partition using (Covers ; CoversC ; place ; own ; Asks-only ; covers)
open import CA20C.Order using (assignments ; own-kind)
open import CA20C.Match using (settled)
open import CA20D.Account using (left-to-pay ; settle ; told-by ; account ; accountC)
open import CA20D.InPlace using (runtime ; told-++)
open import CA21E.Fates using (two^ ; winning ; losing ; halting ; tally ; count ; weight)
open import CA21E.Exact using (wins ; won-count ; whole-power)
open import CA23F.Interval
open import CA23F.Numbers hiding (≤-refl)

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. The specification, and the sum over the blocks

has-result : Maybe A → Bool
has-result (just _) = true
has-result nothing  = false

final : (m : Nat) → Keys m → Decisions → Plan A → Nat
final m ws δ p = size (select (λ ρ → has-result (result-under (assigned m ws δ ρ) p)) (assignments m ws δ))

by-blocks  : (m : Nat) → Keys m → Decisions → Plan A → Nat
by-blocksC : Maybe Bool → (m : Nat) → Keys m → Decisions → ID → Plan A → Plan A → Nat
by-blocks m ws δ (block n ks gs g) = size (solved n δ ks gs) * per-row m ws n δ ks
by-blocks m ws δ (split i p q)     = by-blocksC (decided i δ) m ws δ i p q
by-blocksC (just false) m ws δ i p q = by-blocks m ws δ p
by-blocksC (just true)  m ws δ i p q = by-blocks m ws δ q
by-blocksC nothing      m ws δ i p q = by-blocks m ws ((i , false) ∷ δ) p + by-blocks m ws ((i , true) ∷ δ) q

------------------------------------------------------------------------
-- 2. Decisions that decide the same keys give the same numbers.

Same-keys : Decisions → Decisions → Set
Same-keys δ ε = (j : ID) → shut δ j ≡ shut ε j

module _ (m : Nat) (ws : Keys m) where

  same-need : (δ ε : Decisions) → Same-keys δ ε → all-rows m ws δ ≡ all-rows m ws ε
  same-need δ ε h = cong (λ is → two^ (length is)) (open-keys-cong m _ _ h ws)

  same-fill : (n : Nat) (δ ε : Decisions) → Same-keys δ ε → (ks : Keys n) → per-row m ws n δ ks ≡ per-row m ws n ε ks
  same-fill zero    δ ε h _        = same-need δ ε h
  same-fill (suc n) δ ε h (i , is) = same-fill n _ _ (λ j → trans (shut-more i false δ j) (trans (cong (sameID j i ||_) (h j)) (sym (shut-more i false ε j)))) is

private
  other-bit : (i : ID) (b c : Bool) (δ : Decisions) → Same-keys ((i , b) ∷ δ) ((i , c) ∷ δ)
  other-bit i b c δ j = trans (shut-more i b δ j) (sym (shut-more i c δ j))

  decided-before : (i : ID) (b : Bool) (δ : Decisions) → shut δ i ≡ true → Same-keys δ ((i , b) ∷ δ)
  decided-before i b δ e j = trans (go (sameID j i) refl) (sym (shut-more i b δ j))
    where
    go : (s : Bool) → sameID j i ≡ s → shut δ j ≡ (s || shut δ j)
    go true  q = subst (λ k → shut δ k ≡ true) (sym (sameID-sound j i q)) e
    go false q = refl

------------------------------------------------------------------------
-- 3. What CA21E counts, along the draws of a block

module _ (m : Nat) (ws : Keys m) where

  private
    W : Nat → Decisions → Tree A → Nat
    W f δ t = winning (count m ws f δ t)

    tally-++ : (δ : Decisions) (es fs : List (End A)) → winning (tally m ws δ (es ++ fs)) ≡ winning (tally m ws δ es) + winning (tally m ws δ fs)
    tally-++ δ []                 fs = refl
    tally-++ δ ((r , won _) ∷ es)  fs = trans (cong (two^ (need m (follow δ r) ws) +_) (tally-++ δ es fs)) (sym (+-assoc (two^ (need m (follow δ r) ws)) _ _))
    tally-++ δ ((r , lost) ∷ es)   fs = tally-++ δ es fs
    tally-++ δ ((r , halted) ∷ es) fs = tally-++ δ es fs

    tally-step : (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → winning (tally m ws δ (map (step i b) es)) ≡ winning (tally m ws ((i , b) ∷ δ) es)
    tally-step δ i b []                 = refl
    tally-step δ i b ((r , won _) ∷ es)  = cong (two^ (need m (follow ((i , b) ∷ δ) r) ws) +_) (tally-step δ i b es)
    tally-step δ i b ((r , lost) ∷ es)   = tally-step δ i b es
    tally-step δ i b ((r , halted) ∷ es) = tally-step δ i b es

  at-draw : (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → winning (tally m ws δ (endsC nothing (suc f) δ i l r)) ≡ W f ((i , false) ∷ δ) l + W f ((i , true) ∷ δ) r
  at-draw f δ i l r = trans (tally-++ δ (map (step i false) (ends f ((i , false) ∷ δ) l)) _) (plus (tally-step δ i false (ends f _ l)) (tally-step δ i true (ends f _ r)))

  private
    if-kept : Bool → Nat → Nat
    if-kept true  w = w
    if-kept false w = 0

    drawn : (n f : Nat) (δ : Decisions) (ks : Keys n) (k : Bits n → Tree A) (P : Bits n → Bool)
          → ((f : Nat) (δ : Decisions) (ρ : Bits n) → W f δ (k ρ) ≡ if-kept (P ρ) (all-rows m ws δ))
          → left-to-pay (need n δ ks) f ≡ nothing → W f δ (draw n ks k) ≡ size (select P (walk n δ ks)) * per-row m ws n δ ks
    drawn zero f δ _ k P leaf e = trans (leaf f δ tt) (go (P tt))
      where
      go : (b : Bool) → if-kept b (all-rows m ws δ) ≡ size (keep-if b tt []) * all-rows m ws δ
      go true  = sym (+-zero _)
      go false = refl
    drawn {A = A} (suc n) f δ (i , is) k P leaf e = go (decided i δ) refl f e
      where
      K : Bool → Tree A
      K b = draw n is λ ρ → k (b , ρ)
      side : (b : Bool) (xs : List (Bits n)) → size (select (λ ρ → P (b , ρ)) xs) ≡ size (select P (map (b ,_) xs))
      side b xs = sym (trans (cong size (select-map P (b ,_) xs)) (size-map (b ,_) _))
      known-side : (b : Bool) → decided i δ ≡ just b → (f : Nat) → left-to-pay (need n δ is) f ≡ nothing → W f δ (K b) ≡ size (select P (map (b ,_) (walk n δ is))) * per-row m ws (suc n) δ (i , is)
      known-side b u f e = trans (drawn n f δ is _ _ (λ f δ ρ → leaf f δ (b , ρ)) e) (trans (cong (_* per-row m ws n δ is) (side b (walk n δ is)))
        (cong (size (select P (map (b ,_) (walk n δ is))) *_) (same-fill m ws n δ _ (decided-before i false δ (cong known u)) is)))
      go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → left-to-pay (length (open-keysC (known c) n (shut δ) i is)) f ≡ nothing
         → winning (tally m ws δ (endsC c f δ i (K false) (K true))) ≡ size (select P (walkC c n δ i is)) * per-row m ws (suc n) δ (i , is)
      go (just false) u f       e = known-side false u f e
      go (just true)  u f       e = known-side true u f e
      go nothing      u (suc f) e = trans (at-draw f δ i (K false) (K true)) (trans (plus (open-side false) (open-side true))
        (trans (sym (*-plus (size (select P (map (false ,_) (walk n ((i , false) ∷ δ) is)))) _ _)) (cong (_* per-row m ws (suc n) δ (i , is))
          (trans (sym (size-++ (select P (map (false ,_) (walk n ((i , false) ∷ δ) is))) _)) (cong size (sym (select-++ P (map (false ,_) (walk n ((i , false) ∷ δ) is)) _)))))))
        where
        paid-on : (b : Bool) → left-to-pay (need n ((i , b) ∷ δ) is) f ≡ nothing
        paid-on b = trans (cong (λ is → left-to-pay (length is) f) (open-keys-cong n _ _ (shut-more i b δ) is)) e
        open-side : (b : Bool) → W f ((i , b) ∷ δ) (K b) ≡ size (select P (map (b ,_) (walk n ((i , b) ∷ δ) is))) * per-row m ws (suc n) δ (i , is)
        open-side b = trans (drawn n f ((i , b) ∷ δ) is _ _ (λ f δ ρ → leaf f δ (b , ρ)) (paid-on b)) (trans (cong (_* per-row m ws n ((i , b) ∷ δ) is) (side b (walk n ((i , b) ∷ δ) is)))
          (cong (size (select P (map (b ,_) (walk n ((i , b) ∷ δ) is))) *_) (same-fill m ws n _ _ (other-bit i b false δ) is)))

    tested : (n : Nat) (gs : Guards n) (ρ : Bits n) (v : A) (f : Nat) (δ : Decisions) → W f δ (test n gs ρ (ret v)) ≡ if-kept (satisfies n gs ρ) (all-rows m ws δ)
    tested n []       ρ v f δ = +-zero _
    tested n (g ∷ gs) ρ v f δ = go (check n ρ g)
      where
      go : (b : Bool) → W f δ (when b (test n gs ρ (ret v))) ≡ if-kept (b && satisfies n gs ρ) (all-rows m ws δ)
      go true  = tested n gs ρ v f δ
      go false = refl

    models-walked : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → select (satisfies n gs) (walk n δ ks) ≡ solved n δ ks gs
    models-walked n δ ks gs = trans (cong (select (satisfies n gs)) (walk-fitting n δ ks)) (trans (select-swap (satisfies n gs) (consistent n δ ks) (rows n)) (sym (solved-models n δ ks gs)))

  -- A block that is paid: its solutions, each with the weight of one
  block-count : (n f : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → left-to-pay (need n δ ks) f ≡ nothing
              → winning (count m ws f δ (program n ks gs g)) ≡ size (solved n δ ks gs) * per-row m ws n δ ks
  block-count n f δ ks gs g e = trans (drawn n f δ ks _ (satisfies n gs) (λ f δ ρ → tested n gs ρ (g ρ) f δ) e) (cong (λ xs → size xs * per-row m ws n δ ks) (models-walked n δ ks gs))

------------------------------------------------------------------------
-- 4. Enough fuel: the whole plan

  private
    split-done : (p q : Status) → Exhausted (both p q) → Exhausted p × Exhausted q
    split-done exhausted q e = tt , e

    paid-block : (o : Maybe Nat) (δ : Decisions) (π : _) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Exhausted (status (told-by (settle o δ π n ks gs g))) → o ≡ nothing
    paid-block nothing  δ π n ks gs g e = refl
    paid-block (just _) δ π n ks gs g ()

    all-paid : (f : Nat) (δ : Decisions) (π : _) (p : Plan A) → Exhausted (status (told-by (account f δ π p))) → winning (count m ws f δ (tree p)) ≡ by-blocks m ws δ p
    all-paid f δ π (block n ks gs g) x = block-count n f δ ks gs g (paid-block _ δ π n ks gs g x)
    all-paid f δ π (split i p q)     x = go (decided i δ) f x
      where
      go : (c : Maybe Bool) (f : Nat) → Exhausted (status (told-by (accountC c f δ π i p q))) → winning (tally m ws δ (endsC c f δ i (tree p) (tree q))) ≡ by-blocksC c m ws δ i p q
      go (just false) f       x = all-paid f δ _ p x
      go (just true)  f       x = all-paid f δ _ q x
      go nothing      zero    ()
      go nothing      (suc f) x = let a , b = split-done (status (told-by l)) _ (subst (λ o → Exhausted (status o)) (told-++ l _) x) in
        trans (at-draw f δ i (tree p) (tree q)) (plus (all-paid f _ _ p a) (all-paid f _ _ q b))
        where l = account f ((i , false) ∷ δ) _ p

  exhausted-count : (f : Nat) (δ : Decisions) (p : Plan A) → Exhausted (status (search f δ (tree p))) → winning (count m ws f δ (tree p)) ≡ by-blocks m ws δ p
  exhausted-count f δ p x = all-paid f δ [] p (subst (λ o → Exhausted (status o)) (runtime p f δ []) x)

------------------------------------------------------------------------
-- 5. The table

  private
    select-on : (p q : B → Bool) (xs : List B) → ((x : B) → x ∈ xs → p x ≡ q x) → select p xs ≡ select q xs
    select-on p q []       h = refl
    select-on p q (x ∷ xs) h = trans (cong (λ b → keep-if b x (select p xs)) (h x (inl refl))) (cong (keep-if (q x) x) (select-on p q xs λ y i → h y (inr i)))

    of-kind : (k : Kind A) → wins k ≡ has-result (outcome-of k)
    of-kind (won _) = refl
    of-kind lost    = refl
    of-kind halted  = refl

  by-blocks-final : (δ : Decisions) (p : Plan A) → Asks-only m ws δ p → final m ws δ p ≡ by-blocks m ws δ p
  by-blocks-final δ p asks = trans (cong size (select-on _ _ (assignments m ws δ) as-won)) (trans (sym (won-count m ws δ (tree p) cover F)) (exhausted-count F δ p done))
    where
    F = height (tree p)
    cover = covers m ws δ p asks
    done : Exhausted (status (search F δ (tree p)))
    done = exhausts F δ (tree p) (≤-refl F)
    as-won : (ρ : Bits m) → ρ ∈ assignments m ws δ → has-result (result-under (assigned m ws δ ρ) p) ≡ wins (own-kind m ws δ (tree p) cover F ρ)
    as-won ρ i = trans (cong has-result (settled m ws δ p asks F ρ e q c (no-halt (ends F δ (tree p)) (subst (λ o → Exhausted (status o)) (searched F δ (tree p)) done) q)))
      (trans (sym (of-kind (snd e))) (cong (λ e → wins (snd e)) (own m ws ρ δ F δ (tree p) cover e q c)))
      where
      at = to (place m ws ρ F δ (tree p) cover) (to (fitting-once m δ ws ρ) (subst (ρ ∈_) (unguarded m δ ws) i))
      e = fst at
      q = fst (snd at)
      c = snd (snd at)
