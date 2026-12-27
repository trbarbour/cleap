{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26F, the theorems. The winners of a block are the assignments of the request under which
-- its guards hold, in the order of the request. `row-of` indexes into that list, `number-of` is its
-- inverse, and the list has two to the power of `digits` members, or none. Nothing of this needs
-- coverage. Coverage makes these rows the completions of the answers that the search finds.
module CA26F.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _*_)
open import Kics.Bag using (_≅_ ; iso ; to ; from ; from-to ; each ; yes ; no ; unique ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program using (Keys ; Bits ; Var ; look ; Term ; bit ; var ; Atom ; _≐_ ; _≠_ ; Guards ; value ; flip ; same-bit ; check ; satisfies ; map ; rows ; select)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA14C.Paths using (select-in)
open import CA14C.Project using (size)
open import CA15C.Finite using () renaming (Once to No-repeats)
open import CA13H.Language using (Val ; Problem)
import CA13H.Language as S
open import CA13H.Store using (Store ; Form ; val ; solve ; top)
open import CA13H.Brute using (same ; both-bits)
open import CA13H.Enumerate using (listed ; listed? ; count ; models ; listed-count) renaming (extend to grown)
open import CA15A.Translate using (row ; aged ; row-aged ; aged-row ; problem)
open import CA15D.Rows using (Row)
open import CA18D.Word using (key-at ; consistent ; Consistent ; need)
open import CA18D.Paths using (fitting-once)
open import CA18D.Order using (select-cong ; select-swap)
open import CA19B.Told using (later-term ; solved ; solved-models ; fixed-word)
open import CA19B.Table using (unguarded)
open import CA19B.Plan using (block ; tree)
open import CA20C.Assign using (draws ; if-holds ; result-under ; assigned ; or-false ; runs-tree ; fate ; fate-result ; assigned-respects)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends ; searched ; outcome-of ; Goes-on ; no-halt)
open import CA20C.Partition using (Covers ; own) renaming (place to end-of)
open import CA20C.Order using (assignments ; assignments-once ; by-path-once ; permutation)
open import CA21G.Position using (two^)
open import CA21J.Tuples using (Selection)
open import CA22G.Exact using (_!_ ; mapped ; wins ; winning-rows)
open import CA24K.Classes using (classes ; as-row ; older ; speaks ; mentions ; if-seen ; free-classes)
open import CA24L.Slice using (take)
open import CA24L.Exact using (drop)
open import CA26F.Digits
open import CA26F.Block

private variable
  A B : Set

private
  the : A → Maybe A → A
  the _ (just x) = x
  the x nothing  = x

  two : (f : A → A → B) {a a′ b b′ : A} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)


  !-map : (g : A → B) (xs : List A) (k : Nat) → map g xs ! k ≡ mapped g (xs ! k)
  !-map g []       k       = refl
  !-map g (x ∷ xs) zero    = refl
  !-map g (x ∷ xs) (suc k) = !-map g xs k

  hit : (xs : List A) (k : Nat) {x : A} → xs ! k ≡ just x → x ∈ xs
  hit (y ∷ xs) zero    {x} e = inl (cong (the x) e)
  hit (y ∷ xs) (suc k) e = inr (hit xs k e)

  place-of : (xs : List A) {x : A} → x ∈ xs → Σ Nat λ k → xs ! k ≡ just x
  place-of (_ ∷ xs) (inl e) = 0 , cong just e
  place-of (_ ∷ xs) (inr i) = let k , e = place-of xs i in suc k , e

  select-once : (p : A → Bool) (xs : List A) → No-repeats xs → No-repeats (select p xs)
  select-once p xs o y q r = trans (sym (from-to s q)) (trans (cong (from s) (pair-same (o y _ _) (bit-once _ _))) (from-to s r))
    where
    s = select-in p xs y
    pair-same : {P Q : Set} {a a′ : P} {b b′ : Q} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
    pair-same refl refl = refl
    bit-once : {b : Bool} (e e′ : b ≡ true) → e ≡ e′
    bit-once {b} = unique (λ { false false → yes refl ; false true → no (λ ()) ; true false → no (λ ()) ; true true → yes refl })

-- Is there something?
found : Maybe A → Bool
found nothing  = false
found (just _) = true

in-range : (xs : List A) (k : Nat) → found (xs ! k) ≡ (k < size xs)
in-range []       k       = refl
in-range (x ∷ xs) zero    = refl
in-range (x ∷ xs) (suc k) = in-range xs k

amount : Maybe Nat → Nat
amount nothing  = 0
amount (just c) = two^ c

------------------------------------------------------------------------
-- 1. Digits

private
  half-step : (k : Nat) → half (suc (suc k)) ≡ suc (half k)
  half-step k = moved k 1
    where
    open import Agda.Builtin.Nat using (div-helper)
    moved : (k j : Nat) → div-helper 1 1 k j ≡ suc (div-helper 0 1 k j)
    moved = more 0
      where
      more : (a k j : Nat) → div-helper (suc a) 1 k j ≡ suc (div-helper a 1 k j)
      more a zero    j       = refl
      more a (suc k) zero    = more (suc a) k 1
      more a (suc k) (suc j) = more a k j

  half-back : (b : Bool) (r : Nat) → half (shifted b r) ≡ r
  half-back false zero    = refl
  half-back true  zero    = refl
  half-back false (suc r) = trans (cong (λ k → half (suc k)) (+-suc r r)) (trans (half-step (r + r)) (cong suc (half-back false r)))
  half-back true  (suc r) = trans (cong (λ k → half (suc (suc k))) (+-suc r r)) (trans (half-step (suc (r + r))) (cong suc (half-back true r)))

  odd-back : (b : Bool) (r : Nat) → odd (shifted b r) ≡ b
  odd-back false zero    = refl
  odd-back true  zero    = refl
  odd-back false (suc r) = trans (cong (λ k → odd (suc k)) (+-suc r r)) (odd-back false r)
  odd-back true  (suc r) = trans (cong (λ k → odd (suc (suc k))) (+-suc r r)) (odd-back true r)

  whole : (k : Nat) → shifted (odd k) (half k) ≡ k
  whole zero          = refl
  whole (suc zero)    = refl
  whole (suc (suc k)) = trans (cong (shifted (odd k)) (half-step k)) (trans (next (odd k) (half k)) (cong (λ k → suc (suc k)) (whole k)))
    where
    next : (b : Bool) (r : Nat) → shifted b (suc r) ≡ suc (suc (shifted b r))
    next false r = cong suc (+-suc r r)
    next true  r = cong (λ k → suc (suc k)) (+-suc r r)

------------------------------------------------------------------------
-- 2. On a store: both inverse laws

private
  same-self : (b : Bool) → same b b ≡ true
  same-self true  = refl
  same-self false = refl

  same-sound : (a b : Bool) → same a b ≡ true → a ≡ b
  same-sound true  true  e = refl
  same-sound false false e = refl

rank-unrank : (n : Nat) (σ : Store n) (ρ : Val n) (k : Nat) → rank n σ ρ ≡ just k → unrank n σ k ≡ just ρ
rank-unrank zero    σ             ρ       k e    = cong (unrank 0 σ) (sym (cong (the 0) e))
rank-unrank (suc n) (σ , nothing) (ρ , b) k e    = go (rank n σ ρ) refl e
  where
  go : (r : Maybe Nat) → rank n σ ρ ≡ r → digit b r ≡ just k → unrank (suc n) (σ , nothing) k ≡ just (ρ , b)
  go (just r) q e = subst (λ k → unrank (suc n) (σ , nothing) k ≡ just (ρ , b)) (cong (the 0) e)
    (trans (cong (λ c → with-bit c (unrank n σ (half (shifted b r)))) (odd-back b r))
      (cong (with-bit b) (trans (cong (unrank n σ) (half-back b r)) (rank-unrank n σ ρ r q))))
rank-unrank (suc n) (σ , just h)  (ρ , b) k e    = go (same b (val n ρ h)) refl e
  where
  go : (s : Bool) → same b (val n ρ h) ≡ s → keep s (rank n σ ρ) ≡ just k → unrank (suc n) (σ , just h) k ≡ just (ρ , b)
  go true q e = trans (cong (with-form n h) (rank-unrank n σ ρ k e)) (cong (λ c → just (ρ , c)) (sym (same-sound b _ q)))

unrank-rank : (n : Nat) (σ : Store n) (k : Nat) (ρ : Val n) → unrank n σ k ≡ just ρ → rank n σ ρ ≡ just k
unrank-rank zero    σ             zero    ρ       e = refl
unrank-rank (suc n) (σ , nothing) k       (ρ , b) e = go (unrank n σ (half k)) refl e
  where
  go : (o : Maybe (Val n)) → unrank n σ (half k) ≡ o → with-bit (odd k) o ≡ just (ρ , b) → digit b (rank n σ ρ) ≡ just k
  go (just θ) q e = subst (λ x → digit (snd x) (rank n σ (fst x)) ≡ just k) (cong (the (ρ , b)) e)
    (trans (cong (digit (odd k)) (unrank-rank n σ (half k) θ q)) (cong just (whole k)))
unrank-rank (suc n) (σ , just h)  k       (ρ , b) e = go (unrank n σ k) refl e
  where
  go : (o : Maybe (Val n)) → unrank n σ k ≡ o → with-form n h o ≡ just (ρ , b) → keep (same b (val n ρ h)) (rank n σ ρ) ≡ just k
  go (just θ) q e = subst (λ x → keep (same (snd x) (val n (fst x) h)) (rank n σ (fst x)) ≡ just k) (cong (the (ρ , b)) e)
    (trans (cong (λ s → keep s (rank n σ θ)) (same-self (val n θ h))) (unrank-rank n σ k θ q))

------------------------------------------------------------------------
-- 3. On a store: the order and the number are those of CA13H's list.

listed-at : (n : Nat) (σ : Store n) (k : Nat) → listed n σ ! k ≡ unrank n σ k
listed-at zero    σ             zero    = refl
listed-at zero    σ             (suc _) = refl
listed-at (suc n) (σ , nothing) k       = trans (pairs (listed n σ) k) (cong (with-bit (odd k)) (listed-at n σ (half k)))
  where
  pairs : (ρs : List (Val n)) (k : Nat) → each ρs both-bits ! k ≡ with-bit (odd k) (ρs ! half k)
  pairs []       k             = refl
  pairs (ρ ∷ ρs) zero          = refl
  pairs (ρ ∷ ρs) (suc zero)    = refl
  pairs (ρ ∷ ρs) (suc (suc k)) = trans (pairs ρs k) (cong (λ j → with-bit (odd k) ((ρ ∷ ρs) ! j)) (sym (half-step k)))
listed-at (suc n) (σ , just h)  k       = trans (ones (listed n σ) k) (cong (with-form n h) (listed-at n σ k))
  where
  ones : (ρs : List (Val n)) (k : Nat) → each ρs (grown n (just h)) ! k ≡ with-form n h (ρs ! k)
  ones []       k       = refl
  ones (ρ ∷ ρs) zero    = refl
  ones (ρ ∷ ρs) (suc k) = ones ρs k

listed-number : (n : Nat) (σ : Store n) → count (listed n σ) ≡ two^ (opens n σ)
listed-number n σ = trans (listed-count n σ) (powers n σ)
  where
  powers : (n : Nat) (σ : Store n) → models n σ ≡ two^ (opens n σ)
  powers zero    σ             = refl
  powers (suc n) (σ , nothing) = trans (two _+_ (powers n σ) (powers n σ)) (sym (double (two^ (opens n σ))))
    where
    double : (s : Nat) → s * 2 ≡ s + s
    double zero    = refl
    double (suc s) = cong suc (trans (cong suc (double s)) (sym (+-suc s s)))
  powers (suc n) (σ , just _)  = powers n σ

------------------------------------------------------------------------
-- 4. The block's conditions mean the same when they are said of the request.

private
  later-value : (m : Nat) (b : Bool) (ρ : Bits m) (t : Term m) → value (suc m) (b , ρ) (later-term t) ≡ value m ρ t
  later-value m b ρ (bit c) = refl
  later-value m b ρ (var x) = refl

  at-key : (n : Nat) (α : ID → Bool) (ks : Keys n) (x : Var n) → look n (draws n α ks) x ≡ α (key-at n ks x)
  at-key (suc n) α (i , is) (inl _) = refl
  at-key (suc n) α (i , is) (inr x) = at-key n α is x

-- A key's term has the bit that the assignment gives the key, consistent or not.
place-value : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) (i : ID) → value m ρ (place m ws (or-false (decided i δ)) i) ≡ assigned m ws δ ρ i
place-value zero    _        δ _       i = refl
place-value (suc m) (j , js) δ (b , ρ) i with sameID i j
... | true  = refl
... | false = trans (later-value m b ρ (place m js (or-false (decided i δ)) i)) (place-value m js δ ρ i)

private
  -- A selection that shows a name for each coordinate
  names : (m j : Nat) → (S.Var j → S.Var m) → Selection m j
  names m zero    at = tt
  names m (suc j) at = names m j (λ x → at (inr x)) , at (inl tt)

-- CA24K's readout of all names
everything : (m : Nat) → Selection m m
everything m = names m m λ x → x

private
  -- The row of forms has this name in it, as it is.
  Has : (w j : Nat) → Row w j → S.Var w → Set
  Has w zero    r       x = ⊥
  Has w (suc j) (r , f) x = Has w j r x ⊎ (f ≡ (false , just x))

  names-has : (m j : Nat) (at : S.Var j → S.Var m) (x : S.Var j) → Has m j (as-row m j (names m j at)) (at x)
  names-has m (suc j) at (inl _) = inr refl
  names-has m (suc j) at (inr x) = inl (names-has m j (λ y → at (inr y)) x)

  mentioned : (w j : Nat) (r : Row (suc w) j) → Has (suc w) j r (inl tt) → mentions w j r ≡ true
  mentioned w (suc j) (r , f) (inr refl) = refl
  mentioned w (suc j) (r , f) (inl i)    = or-true (speaks w (top w f)) (mentioned w j r i)
    where
    or-true : (a : Bool) {b : Bool} → b ≡ true → (a || b) ≡ true
    or-true true  e = refl
    or-true false e = e

  older-has : (w j : Nat) (h : Form w) (r : Row (suc w) j) (x : S.Var w) → Has (suc w) j r (inr x) → Has w j (older w j h r) x
  older-has w (suc j) h (r , f) x (inl i)    = inl (older-has w j h r x i)
  older-has w (suc j) h (r , f) x (inr refl) = inr refl

  -- Then each open name is a class of its own.
  all-classes : (w j : Nat) (σ : Store w) (r : Row w j) → ((x : S.Var w) → Has w j r x) → classes w j σ r ≡ opens w σ
  all-classes zero    j σ             r a = refl
  all-classes (suc w) j (σ , just h)  r a = all-classes w j σ _ λ x → older-has w j h r x (a (inr x))
  all-classes (suc w) j (σ , nothing) r a = trans (cong (λ b → if-seen b (classes w j σ (older w j (false , nothing) r))) (mentioned w j r (a (inl tt))))
    (cong suc (all-classes w j σ _ λ x → older-has w j (false , nothing) r x (a (inr x))))

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) where

  -- The specification: does the block succeed under the row's assignment?
  succeeds : Bits m → Bool
  succeeds ρ = satisfies n gs (draws n (assigned m ws δ ρ) ks)

  winners : List (Bits m)
  winners = select succeeds (assignments m ws δ)

  private
    s = solutions m ws δ n ks gs

    term-right : (ρ : Bits m) (t : Term n) → value m ρ (carried-term m ws δ n ks t) ≡ value n (draws n (assigned m ws δ ρ) ks) t
    term-right ρ (bit b) = refl
    term-right ρ (var x) = trans (place-value m ws δ ρ (key-at n ks x)) (sym (at-key n (assigned m ws δ ρ) ks x))

    atom-right : (ρ : Bits m) (g : Atom n) → check m ρ (carried-atom m ws δ n ks g) ≡ check n (draws n (assigned m ws δ ρ) ks) g
    atom-right ρ (t ≐ u) = two same-bit (term-right ρ t) (term-right ρ u)
    atom-right ρ (t ≠ u) = two (λ a b → same-bit a (flip b)) (term-right ρ t) (term-right ρ u)

    all-right : (ρ : Bits m) (hs : Guards n) → satisfies m (carried m ws δ n ks hs) ρ ≡ satisfies n hs (draws n (assigned m ws δ ρ) ks)
    all-right ρ []       = refl
    all-right ρ (h ∷ hs) = two _&&_ (atom-right ρ h) (all-right ρ hs)

  carried-right : (ρ : Bits m) → satisfies m (carried m ws δ n ks gs) ρ ≡ succeeds ρ
  carried-right ρ = all-right ρ gs

  -- So the winners are what CA19B's solver lists for the request with these conditions.
  winners-solved : winners ≡ solved m δ ws (carried m ws δ n ks gs)
  winners-solved = trans (select-cong (λ ρ → sym (carried-right ρ)) (assignments m ws δ)) (trans
    (cong (select (satisfies m (carried m ws δ n ks gs))) (unguarded m δ ws))
    (trans (select-swap (satisfies m (carried m ws δ n ks gs)) (consistent m δ ws) (rows m)) (sym (solved-models m δ ws (carried m ws δ n ks gs)))))

  -- No row is there twice.
  winners-once : No-repeats winners
  winners-once = select-once succeeds (assignments m ws δ) (assignments-once m ws δ (fail {A = ⊤}) tt 0)

  ----------------------------------------------------------------------
  -- 5. The number of a winner

  -- The winner with the number `k`, for every `k`. Past the last one there is `nothing` on both sides.
  row-winner : (k : Nat) → row-of m s k ≡ winners ! k
  row-winner k = trans (stored s) (cong (_! k) (sym winners-solved))
    where
    stored : (s : Maybe (Store m)) → row-of m s k ≡ map (row m) (listed? m s) ! k
    stored nothing  = refl
    stored (just σ) = trans (shown (unrank m σ k)) (sym (trans (!-map (row m) (listed m σ) k) (cong (mapped (row m)) (listed-at m σ k))))
      where
      shown : (o : Maybe (Val m)) → row-shown m o ≡ mapped (row m) o
      shown nothing  = refl
      shown (just _) = refl

  number-row : (ρ : Bits m) (k : Nat) → number-of m s ρ ≡ just k → row-of m s k ≡ just ρ
  number-row ρ k = by s
    where
    by : (s : Maybe (Store m)) → number-of m s ρ ≡ just k → row-of m s k ≡ just ρ
    by nothing  ()
    by (just σ) e = trans (cong (row-shown m) (rank-unrank m σ (aged m ρ) k e)) (cong just (row-aged m ρ))

  row-number : (k : Nat) (ρ : Bits m) → row-of m s k ≡ just ρ → number-of m s ρ ≡ just k
  row-number k ρ = by s
    where
    by : (s : Maybe (Store m)) → row-of m s k ≡ just ρ → number-of m s ρ ≡ just k
    by nothing  ()
    by (just σ) e = go (unrank m σ k) refl e
      where
      go : (o : Maybe (Val m)) → unrank m σ k ≡ o → row-shown m o ≡ just ρ → rank m σ (aged m ρ) ≡ just k
      go (just θ) q e = subst (λ ρ → rank m σ (aged m ρ) ≡ just k) (cong (the ρ) e) (trans (cong (rank m σ) (aged-row m θ)) (unrank-rank m σ k θ q))

  -- Exactly the winners have a number. So a row that isn't consistent or doesn't succeed has none.
  numbered : (ρ : Bits m) → ρ ∈ winners → Σ Nat λ k → number-of m s ρ ≡ just k
  numbered ρ i = let k , e = place-of winners i in k , row-number k ρ (trans (row-winner k) e)

  number-wins : (ρ : Bits m) (k : Nat) → number-of m s ρ ≡ just k → ρ ∈ winners
  number-wins ρ k e = hit winners k (trans (sym (row-winner k)) (number-row ρ k e))

  -- How many there are, before any of them is made
  how-many : size winners ≡ amount (digits m s)
  how-many = trans (cong size winners-solved) (by s)
    where
    by : (s : Maybe (Store m)) → size (map (row m) (listed? m s)) ≡ amount (digits m s)
    by nothing  = refl
    by (just σ) = trans (sizes (listed m σ)) (listed-number m σ)
      where
      sizes : (ρs : List (Val m)) → size (map (row m) ρs) ≡ count ρs
      sizes []       = refl
      sizes (_ ∷ ρs) = cong suc (sizes ρs)

  -- A number is served exactly if it is below that.
  served : (k : Nat) → found (row-of m s k) ≡ (k < amount (digits m s))
  served k = trans (cong found (row-winner k)) (trans (in-range winners k) (cong (k <_) how-many))

  page-winners : (k n : Nat) → page m s k n ≡ take n (drop k winners)
  page-winners k n = trans (reads k n) (window winners k n)
    where
    -- The page, read off any list by numbers
    page-of : List (Bits m) → (k n : Nat) → List (Bits m)
    begin : List (Bits m) → Nat → Nat → Maybe (Bits m) → List (Bits m)
    page-of xs k zero    = []
    page-of xs k (suc n) = begin xs k n (xs ! k)
    begin xs k n nothing  = []
    begin xs k n (just ρ) = ρ ∷ page-of xs (suc k) n
    reads : (k n : Nat) → page m s k n ≡ page-of winners k n
    reads k zero    = refl
    reads k (suc n) = trans (go (row-of m s k)) (cong (begin winners k n) (row-winner k))
      where
      go : (o : Maybe (Bits m)) → page-from m s k n o ≡ begin winners k n o
      go nothing  = refl
      go (just ρ) = cong (ρ ∷_) (reads (suc k) n)
    past : (x : Bits m) (xs : List (Bits m)) (k n : Nat) → page-of (x ∷ xs) (suc k) n ≡ page-of xs k n
    past x xs k zero    = refl
    past x xs k (suc n) = go (xs ! k)
      where
      go : (o : Maybe (Bits m)) → begin (x ∷ xs) (suc k) n o ≡ begin xs k n o
      go nothing  = refl
      go (just ρ) = cong (ρ ∷_) (past x xs (suc k) n)
    window : (xs : List (Bits m)) (k n : Nat) → page-of xs k n ≡ take n (drop k xs)
    window xs       zero    zero    = refl
    window []       zero    (suc n) = refl
    window (x ∷ xs) zero    (suc n) = cong (x ∷_) (trans (past x xs 0 n) (window xs 0 n))
    window []       (suc k) zero    = refl
    window []       (suc k) (suc n) = refl
    window (x ∷ xs) (suc k) n       = trans (past x xs k n) (window xs k n)

  ----------------------------------------------------------------------
  -- 6. The digits are CA24K's free classes, for the selection of all requested positions.

  free-digits : (cs : Problem m) → problem m (conditions m ws δ n ks gs) ≡ just cs → digits m s ≡ free-classes m m (everything m) cs
  free-digits cs e = trans (cong (digits m) (from-problem e)) by
    where
    from-problem : problem m (conditions m ws δ n ks gs) ≡ just cs → s ≡ solve m cs
    from-problem e with problem m (conditions m ws δ n ks gs)
    ... | just _ = cong (λ q → solve m (the cs q)) e
    by : digits m (solve m cs) ≡ free-classes m m (everything m) cs
    by with solve m cs
    ... | nothing = refl
    ... | just σ  = cong just (sym (all-classes m m σ _ (names-has m m λ x → x)))

------------------------------------------------------------------------
-- 7. The search

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) where

  private
    p = block n ks gs g
    t = tree p

  -- What succeeds is what has a result in CA20C's specification of plans.
  by-result : (ρ : Bits m) → found (result-under (assigned m ws δ ρ) p) ≡ succeeds m ws δ n ks gs ρ
  by-result ρ = tested (succeeds m ws δ n ks gs ρ)
    where
    tested : {v : A} (b : Bool) → found (if-holds b v) ≡ b
    tested true  = refl
    tested false = refl

  -- Fuel for each open key of the block, counted once, is enough.
  enough : (f : Nat) → need n δ ks ≤ f → Exhausted (status (search f δ t))
  enough f q = subst (λ o → Exhausted (status o)) (sym (fixed-word n f δ ks gs g)) (by (≤-or-more (need n δ ks) f))
    where
    beyond : (a b : Nat) → a ≤ b → suc b ≤ a → ⊥
    beyond (suc a) (suc b) p q = beyond a b p q
    by : (c : (need n δ ks ≤ f) ⊎ (suc f ≤ need n δ ks)) → Exhausted (status (at-fuel {n = need n δ ks} {f} c (map g (solved n δ ks gs))))
    by (inl _) = tt
    by (inr l) = beyond (need n δ ks) f q l

  module _ (f : Nat) (h : Covers m ws δ t) (x : Exhausted (status (search f δ t))) where

    private
      α : Bits m → ID → Bool
      α ρ = assigned m ws δ ρ

    -- A consistent row succeeds in the specification exactly if its own path ends with an answer.
    same-test : (ρ : Bits m) → Consistent m δ ws ρ → wins (snd (fate (α ρ) f δ t)) ≡ succeeds m ws δ n ks gs ρ
    same-test ρ c = trans (settled (snd (fate (α ρ) f δ t))) (trans (cong found (sym (trans (sym (runs-tree (α ρ) p)) (fate-result (α ρ) f δ t (assigned-respects m ws δ ρ c) goes-on)))) (by-result ρ))
      where
      settled : (k : Kind A) → wins k ≡ found (outcome-of k)
      settled (won _) = refl
      settled lost    = refl
      settled halted  = refl
      goes-on : Goes-on (snd (fate (α ρ) f δ t))
      goes-on = let e , i , q = to (end-of m ws ρ f δ t h) c in
        subst (λ e → Goes-on (snd e)) (own m ws ρ δ f δ t h e i q) (no-halt (ends f δ t) (subst (λ o → Exhausted (status o)) (searched f δ t) x) i)

    -- The winners are the completions of the successful paths, CA22G's list, in another order.
    winners-found : (ρ : Bits m) → ρ ∈ winning-rows m ws f δ t h ≅ ρ ∈ winners m ws δ n ks gs
    winners-found ρ = iso there back (λ i → select-once _ _ (by-path-once m ws δ t h f) ρ _ i) (λ i → winners-once m ws δ n ks gs ρ _ i)
      where
      P = permutation m ws δ t h f ρ
      consistent-row : ρ ∈ assignments m ws δ → Consistent m δ ws ρ
      consistent-row i = to (fitting-once m δ ws ρ) (subst (ρ ∈_) (unguarded m δ ws) i)
      there : ρ ∈ winning-rows m ws f δ t h → ρ ∈ winners m ws δ n ks gs
      there i = let j , e = to (select-in _ _ ρ) i ; l = to P j in from (select-in _ _ ρ) (l , trans (sym (same-test ρ (consistent-row l))) e)
      back : ρ ∈ winners m ws δ n ks gs → ρ ∈ winning-rows m ws f δ t h
      back i = let l , e = to (select-in _ _ ρ) i in from (select-in _ _ ρ) (from P l , trans (same-test ρ (consistent-row l)) e)
