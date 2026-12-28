{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31I, the theorems, for all plans, fuel and first decisions. A place gives back the very state that
-- it was saved from, so all that follows is the same: replies, order, repetitions and status. And whatever
-- place is accepted, the reader does come to that state after some number of answers.
module CA31I.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; sameID ; mapMaybe ; search ; answers ; _≤_)
open import CA10C.Polynomials using (+-suc ; +-zero)
open import CA11C.Compressed using (at)
open import CA13H.Enumerate using (listed)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store ; Form ; val ; In ; Defined)
open import CA14C.Contract using (≤-or-more)
open import CA14C.Program using (Guards ; same-bit)
open import CA15A.Solve using (store)
open import CA15E.Assignments using (same-key ; key-itself)
open import CA18D.Word using (length)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA23G.Cursor
open import CA30I.Exact using (reads-on)
open import CA30I.Known
open import CA30I.Reader
open import CA31I.Place

private variable
  A X : Set
  δ : Decisions

-- What holds of a state, if there is one, and what holds of each block with those behind it
Whenever : (X → Set) → Maybe X → Set
Whenever P nothing  = ⊤
Whenever P (just x) = P x

Throughout : (X → List X → Set) → List X → Set
Throughout P []       = ⊤
Throughout P (x ∷ xs) = P x xs × Throughout P xs

private
  both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true b e = refl , e

  same-bit-self : (b : Bool) → same-bit b b ≡ true
  same-bit-self true  = refl
  same-bit-self false = refl

  same-bit-true : (a b : Bool) → same-bit a b ≡ true → a ≡ b
  same-bit-true true  true  _ = refl
  same-bit-true false false _ = refl

  assoc : (as bs cs : List X) → as ++ (bs ++ cs) ≡ (as ++ bs) ++ cs
  assoc []       bs cs = refl
  assoc (a ∷ as) bs cs = cong (a ∷_) (assoc as bs cs)

  nil : (xs : List X) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

------------------------------------------------------------------------
-- 1. Rows

filled-cells : (n : Nat) (ρ : Val n) → filled n (cells n ρ) ≡ just ρ
filled-cells zero    tt      = refl
filled-cells (suc n) (ρ , b) = cong (with-bit n b) (filled-cells n ρ)

is-row-yes : (n : Nat) (σ : Store n) (ρ : Val n) → In n ρ σ → is-row n σ ρ ≡ true
is-row-yes zero    σ       ρ       _       = refl
is-row-yes (suc n) (σ , d) (ρ , b) (m , e) = by d e
  where
  by : (d : Maybe (Form n)) → Defined n ρ b d → (fits n ρ b d && is-row n σ ρ) ≡ true
  by nothing  _    = is-row-yes n σ ρ m
  by (just f) refl = trans (cong (_&& is-row n σ ρ) (same-bit-self (val n ρ f))) (is-row-yes n σ ρ m)

is-row-only : (n : Nat) (σ : Store n) (ρ : Val n) → is-row n σ ρ ≡ true → In n ρ σ
is-row-only zero    σ       ρ       _ = tt
is-row-only (suc n) (σ , d) (ρ , b) e = is-row-only n σ ρ (snd two) , by d (fst two)
  where
  two = both-true (fits n ρ b d) (is-row n σ ρ) e
  by : (d : Maybe (Form n)) → fits n ρ b d ≡ true → Defined n ρ b d
  by nothing  _ = tt
  by (just f) h = same-bit-true b (val n ρ f) h

-- The cursor stays among the rows.
grown-in : (n : Nat) (σ : Store n) (d : Maybe (Form n)) (ρ : Val n) → In n ρ σ → In (suc n) (grown n d ρ) (σ , d)
grown-in n σ nothing  ρ m = m , tt
grown-in n σ (just f) ρ m = m , refl

first-row : (n : Nat) (σ : Store n) → In n (first-in n σ) σ
first-row zero    σ       = tt
first-row (suc n) (σ , d) = grown-in n σ d (first-in n σ) (first-row n σ)

next-row : (n : Nat) (σ : Store n) (ρ : Val n) → In n ρ σ → Whenever (λ τ → In n τ σ) (next-in n σ ρ)
next-row zero    σ       ρ       _       = tt
next-row (suc n) (σ , d) (ρ , b) (m , _) = by d b
  where
  carry : (d : Maybe (Form n)) (r : Maybe (Val n)) → Whenever (λ τ → In n τ σ) r → Whenever (λ τ → In (suc n) τ (σ , d)) (carried n d r)
  carry d nothing  _ = tt
  carry d (just τ) h = grown-in n σ d τ h
  by : (d : Maybe (Form n)) (b : Bool) → Whenever (λ τ → In (suc n) τ (σ , d)) (next-at n σ d ρ b)
  by nothing  false = m , tt
  by nothing  true  = carry nothing (next-in n σ ρ) (next-row n σ ρ m)
  by (just f) b     = carry (just f) (next-in n σ ρ) (next-row n σ ρ m)

-- A reader's walk in two parts
module _ {S B : Set} (sh : S → B) (af : S → Maybe S) where

  later-none : (q : Nat) → later-on sh af q nothing ≡ nothing
  later-none zero    = refl
  later-none (suc q) = refl

  later-sum : (a b : Nat) (m : Maybe S) → later-on sh af (a + b) m ≡ later-on sh af b (later-on sh af a m)
  later-sum zero    b m        = refl
  later-sum (suc a) b nothing  = sym (later-none b)
  later-sum (suc a) b (just s) = later-sum a b (af s)

-- Each row is reached from the first one.
Reached : (n : Nat) → Store n → Val n → Set
Reached n σ ρ = Σ Nat λ q → later-on itself (next-in n σ) q (just (first-in n σ)) ≡ just ρ

row-reached : (n : Nat) (σ : Store n) (ρ : Val n) → In n ρ σ → Reached n σ ρ
row-reached zero    σ       ρ       _       = 0 , refl
row-reached (suc n) (σ , d) (ρ , b) (m , e) = by d b e
  where
  N = row-reached n σ ρ m
  older = later-on itself (next-in n σ)
  -- One step of the older bits is one step for a defined bit, and two for an open one.
  one : (f : Form n) (q : Nat) (r : Maybe (Val n)) → later-on itself (next-in (suc n) (σ , just f)) q (carried n (just f) r) ≡ carried n (just f) (older q r)
  one f zero    r        = refl
  one f (suc q) nothing  = refl
  one f (suc q) (just τ) = one f q (next-in n σ τ)
  double : Nat → Nat
  double zero    = zero
  double (suc q) = suc (suc (double q))
  two : (q : Nat) (r : Maybe (Val n)) → later-on itself (next-in (suc n) (σ , nothing)) (double q) (carried n nothing r) ≡ carried n nothing (older q r)
  two zero    r        = refl
  two (suc q) nothing  = refl
  two (suc q) (just τ) = two q (next-in n σ τ)
  at-false : later-on itself (next-in (suc n) (σ , nothing)) (double (fst N)) (just (first-in (suc n) (σ , nothing))) ≡ just (ρ , false)
  at-false = trans (two (fst N) (just (first-in n σ))) (cong (carried n nothing) (snd N))
  by : (d : Maybe (Form n)) (b : Bool) → Defined n ρ b d → Reached (suc n) (σ , d) (ρ , b)
  by nothing  false _    = double (fst N) , at-false
  by nothing  true  _    = double (fst N) + 1 , trans (later-sum itself (next-in (suc n) (σ , nothing)) (double (fst N)) 1 _) (cong (later-on itself (next-in (suc n) (σ , nothing)) 1) at-false)
  by (just f) b     refl = fst N , trans (one f (fst N) (just (first-in n σ))) (cong (carried n (just f)) (snd N))

------------------------------------------------------------------------
-- 2. The choices of a block lead back to it, with its index and the blocks behind it.

newest-onto : (π : Route) (δ : Decisions) (r : Route) → newest-of (length π) (onto π δ) r ≡ newest-of 0 δ (π ++ r)
newest-onto π δ r = trans (cong (λ k → newest-of k (onto π δ) r) (sym (+-zero (length π)))) (go π δ 0 r)
  where
  go : (π : Route) (δ : Decisions) (k : Nat) (r : Route) → newest-of (length π + k) (onto π δ) r ≡ newest-of k δ (π ++ r)
  go []      δ k r = refl
  go (d ∷ π) δ k r = trans (cong (λ j → newest-of j (onto π (d ∷ δ)) r) (sym (+-suc (length π) k))) (go π (d ∷ δ) (suc k) r)

-- What a block says of itself: its decisions are the first ones and these choices.
Led : Nat → Decisions → Route → Ready A → Set
Led t δ π r = (Ready.here r ≡ onto π δ) × (draws r ≡ length π + t)

led-way : (δ : Decisions) (π : Route) (r : Ready A) → Led 0 δ π r → way r ≡ π
led-way δ π r (h , k) = trans (cong (λ j → newest-of j (Ready.here r) []) (trans k (+-zero (length π)))) (trans (cong (λ ε → newest-of (length π) ε []) h) (trans (newest-onto π δ []) (nil π)))

one-more-draw : (t : Nat) (δ : Decisions) (i : ID) (b : Bool) (π : Route) (r : Ready A) → Led (suc t) ((i , b) ∷ δ) π r → Led t δ ((i , b) ∷ π) r
one-more-draw t δ i b π r (h , k) = h , trans k (+-suc (length π) t)

-- Whatever holds of each block that the choices lead to, with the blocks behind it, holds throughout.
leads-back : (P : Ready A → List (Ready A) → Set) (t : Nat) (K : Kept δ) (p : Plan A) (rs : List (Ready A)) → Throughout P rs
           → ((π : Route) (r : Ready A) (rs′ : List (Ready A)) → Led t δ π r → down t K p π rs ≡ just (r , rs′) → P r rs′) → Throughout P (walk t K p rs)
leads-back P t K (block n ks gs g) rs old new = new [] (ready t K n ks gs g) rs (refl , refl) refl , old
leads-back {A} {δ} P t K (split i p q) rs old new = by (at (trie K) i) new
  where
  by : (d : Maybe Bool) → ((π : Route) (r : Ready A) (rs′ : List (Ready A)) → Led t δ π r → downC d t K i p q π rs ≡ just (r , rs′) → P r rs′) → Throughout P (walkC d t K i p q rs)
  by (just false) new = leads-back P t K p rs old new
  by (just true)  new = leads-back P t K q rs old new
  by nothing      new = leads-back P (suc t) (extend K i false) p _
    (leads-back P (suc t) (extend K i true) q rs old λ π r rs′ l h → new ((i , true) ∷ π) r rs′ (one-more-draw t δ i true π r l) (trans (cong (λ c → turn c true t K i p q π rs) (key-itself i)) h))
    λ π r rs′ l h → new ((i , false) ∷ π) r rs′ (one-more-draw t δ i false π r l) (trans (cong (λ c → turn c false t K i p q π rs) (key-itself i)) h)

-- And only there: the block that is found has these choices, and it is one of the plan's blocks.
Among : List (Ready A) → Ready A → List (Ready A) → Set
Among {A} xs r rs = Σ (List (Ready A)) λ bs → xs ≡ bs ++ (r ∷ rs)

private
  over  : (t : Nat) (K : Kept δ) (p : Plan A) (xs : List (Ready A)) → Σ (List (Ready A)) λ cs → walk t K p xs ≡ cs ++ xs
  over t K (block n ks gs g) xs = ready t K n ks gs g ∷ [] , refl
  over {A = A} t K (split i p q) xs = go (at (trie K) i)
    where
    go : (d : Maybe Bool) → Σ (List (Ready A)) λ cs → walkC d t K i p q xs ≡ cs ++ xs
    go (just false) = over t K p xs
    go (just true)  = over t K q xs
    go nothing      = fst P ++ fst Q , trans (snd P) (trans (cong (fst P ++_) (snd Q)) (assoc (fst P) (fst Q) xs))
      where
      Q = over (suc t) (extend K i true) q xs
      P = over (suc t) (extend K i false) p (walk (suc t) (extend K i true) q xs)

leads-only : (t : Nat) (K : Kept δ) (p : Plan A) (π : Route) (rs : List (Ready A)) → Whenever (λ x → Led t δ π (fst x) × Among (walk t K p rs) (fst x) (snd x)) (down t K p π rs)
leads-only t K (block n ks gs g) []      rs = (refl , refl) , [] , refl
leads-only t K (block n ks gs g) (_ ∷ _) rs = tt
leads-only {δ} {A} t K (split i p q) π rs = by (at (trie K) i) π
  where
  behind = walk (suc t) (extend K i true) q rs
  Good : Maybe Bool → Route → Ready A × List (Ready A) → Set
  Good d π x = Led t δ π (fst x) × Among (walkC d t K i p q rs) (fst x) (snd x)
  into : {P Q : Ready A × List (Ready A) → Set} → ((x : Ready A × List (Ready A)) → P x → Q x) → (m : Found A) → Whenever P m → Whenever Q m
  into h nothing  _ = tt
  into h (just x) y = h x y
  by : (d : Maybe Bool) (π : Route) → Whenever (Good d π) (downC d t K i p q π rs)
  by (just false) π             = leads-only t K p π rs
  by (just true)  π             = leads-only t K q π rs
  by nothing      []            = tt
  by nothing      ((j , b) ∷ π) = same (sameID i j) b refl
    where
    front = over (suc t) (extend K i false) p behind
    same : (c b : Bool) → sameID i j ≡ c → Whenever (Good nothing ((j , b) ∷ π)) (turn c b t K i p q π rs)
    same false b     h = tt
    same true  false h = subst (λ j → Whenever (Good nothing ((j , false) ∷ π)) (down (suc t) (extend K i false) p π behind)) (same-key i j h)
      (into (λ x y → one-more-draw t δ i false π (fst x) (fst y) , snd y) (down (suc t) (extend K i false) p π behind) (leads-only (suc t) (extend K i false) p π behind))
    same true  true  h = subst (λ j → Whenever (Good nothing ((j , true) ∷ π)) (down (suc t) (extend K i true) q π rs)) (same-key i j h)
      (into (λ x y → one-more-draw t δ i true π (fst x) (fst y) , (fst front ++ fst (snd y) , trans (snd front) (trans (cong (fst front ++_) (snd (snd y))) (assoc (fst front) (fst (snd y)) (fst x ∷ snd x)))))
        (down (suc t) (extend K i true) q π rs) (leads-only (suc t) (extend K i true) q π rs))

------------------------------------------------------------------------
-- 3. States

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  first-state : Maybe (At {A} f)
  first-state = seek f (blocks f δ p)

  -- The reader's state after `q` answers
  state-at : Nat → Maybe (At {A} f)
  state-at q = later-on (shown f) (after f) q first-state

  priced : (r : Ready A) → Guards (width r) × Nat
  priced r = told-and-priced (width r) (index r) (keys r)

  Paid-for : Ready A → Set
  Paid-for r = Σ (draws r + snd (priced r) ≤ f) λ h → ≤-or-more (draws r + snd (priced r)) f ≡ inl h

  -- The choices of a block find it again.
  Refound : Ready A → List (Ready A) → Set
  Refound r rs = down 0 (start δ) p (way r) [] ≡ just (r , rs)

  Stands : At {A} f → Set
  Stands (at-row r σ ρ rs) = Refound r rs × (Throughout Refound rs × (Paid-for r × ((store (width r) (fst (priced r) ++ guards r) ≡ just σ) × In (width r) ρ σ)))

  private
    all-refound : Throughout Refound (blocks f δ p)
    all-refound = leads-back Refound 0 (start δ) p [] tt λ π r rs l h → trans (cong (λ π → down 0 (start δ) p π []) (led-way δ π r l)) h

    seek-stands : (rs : List (Ready A)) → Throughout Refound rs → Whenever Stands (seek f rs)
    seek-stands []       _         = tt
    seek-stands (r ∷ rs) (h , hs) = paid (≤-or-more (draws r + snd (priced r)) f) refl
      where
      solved : (k : Paid-for r) (m : Maybe (Store (width r))) → store (width r) (fst (priced r) ++ guards r) ≡ m → Whenever Stands (opened f r m rs)
      solved k nothing  _ = seek-stands rs hs
      solved k (just σ) e = h , hs , k , e , first-row (width r) σ
      paid : (c : Paid {A} f (draws r + snd (priced r))) → ≤-or-more (draws r + snd (priced r)) f ≡ c → Whenever Stands (paying f r (fst (priced r)) (draws r + snd (priced r)) c rs)
      paid (inl k) e = solved (k , e) (store (width r) (fst (priced r) ++ guards r)) refl
      paid (inr _) e = seek-stands rs hs

    after-stands : (s : At {A} f) → Stands s → Whenever Stands (after f s)
    after-stands (at-row r σ ρ rs) (h , hs , k , e , m) = by (next-in (width r) σ ρ) (next-row (width r) σ ρ m)
      where
      by : (n : Maybe (Val (width r))) → Whenever (λ τ → In (width r) τ σ) n → Whenever Stands (moved f r σ n rs)
      by nothing  _ = seek-stands rs hs
      by (just τ) m = h , hs , k , e , m

    later-stands : (q : Nat) (m : Maybe (At {A} f)) → Whenever Stands m → Whenever Stands (later-on (shown f) (after f) q m)
    later-stands zero    m        h = h
    later-stands (suc q) nothing  h = tt
    later-stands (suc q) (just s) h = later-stands q (after f s) (after-stands s h)

    comes-again : (s : At {A} f) → Stands s → back f δ p (save f δ p s) ≡ just s
    comes-again (at-row r σ ρ rs) (h , hs , k , e , m) = trans (cong (standing f bs) h) (trans (cong (λ c → settling f bs r cs (draws r + snd (priced r)) c rs) (snd k))
      (trans (cong (λ s → refilled f r s (filled (width r) bs) rs) e) (trans (cong (λ v → refilled f r (just σ) v rs) (filled-cells (width r) ρ)) (cong (λ b → if-row f b (at-row r σ ρ rs)) (is-row-yes (width r) σ ρ m)))))
      where
      bs = cells (width r) ρ
      cs = fst (priced r)

  -- THE STATE COMES BACK, whole: the block, its index, the solved store, the row, and the blocks behind it.
  comes-back : (q : Nat) → Whenever (λ s → back f δ p (save f δ p s) ≡ just s) (state-at q)
  comes-back q = by (state-at q) (later-stands q first-state (seek-stands (blocks f δ p) all-refound))
    where
    by : (m : Maybe (At {A} f)) → Whenever Stands m → Whenever (λ s → back f δ p (save f δ p s) ≡ just s) m
    by nothing  _ = tt
    by (just s) h = comes-again s h

  -- So a reader that keeps places reads what the search has from there on,
  on-from-place : (q k : Nat) → Whenever (λ s → ask (shown f) (after f) k (back f δ p (save f δ p s)) ≡ firsts k (without q (answers (search f δ (tree p))))) (state-at q)
  on-from-place q k = by (state-at q) (comes-back q) (reads-on f δ p q k)
    where
    by : (m : Maybe (At {A} f)) → Whenever (λ s → back f δ p (save f δ p s) ≡ just s) m → ask (shown f) (after f) k m ≡ firsts k (without q (answers (search f δ (tree p))))
       → Whenever (λ s → ask (shown f) (after f) k (back f δ p (save f δ p s)) ≡ firsts k (without q (answers (search f δ (tree p))))) m
    by nothing  _ _ = tt
    by (just s) h g = trans (cong (ask (shown f) (after f) k) h) g

  -- and it sees the same status of the blocks that are still to come.
  same-still : (q : Nat) → Whenever (λ s → mapMaybe (still f) (back f δ p (save f δ p s)) ≡ just (still f s)) (state-at q)
  same-still q = by (state-at q) (comes-back q)
    where
    by : (m : Maybe (At {A} f)) → Whenever (λ s → back f δ p (save f δ p s) ≡ just s) m → Whenever (λ s → mapMaybe (still f) (back f δ p (save f δ p s)) ≡ just (still f s)) m
    by nothing  _ = tt
    by (just s) h = cong (mapMaybe (still f)) h

  ----------------------------------------------------------------------
  -- 4. NOTHING ELSE COMES BACK. A place that is accepted is one where the reader comes by.

  Passes : Maybe (At {A} f) → Maybe (At {A} f) → Set
  Passes m m′ = Σ Nat λ q → later-on (shown f) (after f) q m ≡ m′

  private
    on : {a b c : Maybe (At {A} f)} → Passes a b → Passes b c → Passes a c
    on {a} (q , h) (k , g) = q + k , trans (later-sum (shown f) (after f) q k a) (trans (cong (later-on (shown f) (after f) k) h) g)

    -- All rows of a block, and what comes after them
    rows-pass : (r : Ready A) (σ : Store (width r)) (rs : List (Ready A)) (m : Maybe (Val (width r))) (ρs : List (Val (width r))) → Gives itself (next-in (width r) σ) m ρs → Passes (moved f r σ m rs) (seek f rs)
    rows-pass r σ rs m []       refl                   = 0 , refl
    rows-pass r σ rs m (ρ ∷ ρs) (_ , refl , refl , g) = suc (fst G) , snd G
      where G = rows-pass r σ rs (next-in (width r) σ ρ) ρs g

    block-passes : (r : Ready A) (rs : List (Ready A)) → Passes (seek f (r ∷ rs)) (seek f rs)
    block-passes r rs = paid (≤-or-more (draws r + snd (priced r)) f)
      where
      solved : (m : Maybe (Store (width r))) → Passes (opened f r m rs) (seek f rs)
      solved nothing  = 0 , refl
      solved (just σ) = rows-pass r σ rs (just (first-in (width r) σ)) (listed (width r) σ) (gives-listed (width r) σ)
      paid : (c : Paid {A} f (draws r + snd (priced r))) → Passes (paying f r (fst (priced r)) (draws r + snd (priced r)) c rs) (seek f rs)
      paid (inl _) = solved (store (width r) (fst (priced r) ++ guards r))
      paid (inr _) = 0 , refl

    blocks-pass : (bs rs : List (Ready A)) → Passes (seek f (bs ++ rs)) (seek f rs)
    blocks-pass []       rs = 0 , refl
    blocks-pass (b ∷ bs) rs = on (block-passes b (bs ++ rs)) (blocks-pass bs rs)

    row-passes : (r : Ready A) (σ : Store (width r)) (rs : List (Ready A)) (q : Nat) (m : Maybe (Val (width r))) (ρ : Val (width r))
               → later-on itself (next-in (width r) σ) q m ≡ just ρ → later-on (shown f) (after f) q (moved f r σ m rs) ≡ just (at-row r σ ρ rs)
    row-passes r σ rs zero    m        ρ h = cong (λ m → moved f r σ m rs) h
    row-passes r σ rs (suc q) nothing  ρ h = none h
      where
      none : nothing ≡ just ρ → _
      none ()
    row-passes r σ rs (suc q) (just τ) ρ h = row-passes r σ rs q (next-in (width r) σ τ) ρ h

  -- The state has the choices of the place, and so the index of the decisions after them.
  Rightly : Place f δ p → At {A} f → Set
  Rightly x s = (Ready.here (ready-of s) ≡ onto (choices x) δ) × Passes first-state (just s)

  only-its-own : (x : Place f δ p) → Whenever (Rightly x) (back f δ p x)
  only-its-own x = found (down 0 (start δ) p (choices x) []) (leads-only 0 (start δ) p (choices x) [])
    where
    found : (m : Found A) → Whenever (λ y → Led 0 δ (choices x) (fst y) × Among (blocks f δ p) (fst y) (snd y)) m → Whenever (Rightly x) (standing f (row x) m)
    found nothing         _                   = tt
    found (just (r , rs)) ((h , _) , bs , e) = paid (≤-or-more (draws r + snd (priced r)) f) refl
      where
      cs = fst (priced r)
      paid : (c : Paid {A} f (draws r + snd (priced r))) → ≤-or-more (draws r + snd (priced r)) f ≡ c → Whenever (Rightly x) (settling f (row x) r cs (draws r + snd (priced r)) c rs)
      paid (inr _) _ = tt
      paid (inl k) c = solved (store (width r) (cs ++ guards r)) refl (filled (width r) (row x))
        where
        solved : (m : Maybe (Store (width r))) → store (width r) (cs ++ guards r) ≡ m → (v : Maybe (Val (width r))) → Whenever (Rightly x) (refilled f r m v rs)
        solved nothing  _ v        = tt
        solved (just σ) _ nothing  = tt
        solved (just σ) g (just ρ) = checked (is-row (width r) σ ρ) refl
          where
          opens : seek f (r ∷ rs) ≡ just (at-row r σ (first-in (width r) σ) rs)
          opens = trans (cong (λ c → paying f r cs (draws r + snd (priced r)) c rs) c) (cong (λ m → opened f r m rs) g)
          checked : (b : Bool) → is-row (width r) σ ρ ≡ b → Whenever (Rightly x) (if-row f b (at-row r σ ρ rs))
          checked false _ = tt
          checked true  t = h , on (subst (λ bs → Passes (seek f bs) (seek f (r ∷ rs))) (sym e) (blocks-pass bs (r ∷ rs)))
                                   (fst R , trans (cong (later-on (shown f) (after f) (fst R)) opens) (row-passes r σ rs (fst R) (just (first-in (width r) σ)) ρ (snd R)))
            where R = row-reached (width r) σ ρ (is-row-only (width r) σ ρ t)

------------------------------------------------------------------------
-- 5. A state that is kept, with its choices in the type. Its index is the one of the decisions after them.

record Held {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) (π : Route) : Set where
  constructor held
  field
    state : At {A} f
    right : Rightly f δ p (place π []) state
open Held public using (state)

index-of : {f : Nat} {p : Plan A} {π : Route} → Held f δ p π → Kept (onto π δ)
index-of (held (at-row r _ _ _) (h , _)) = subst Kept h (index r)

-- A place gives such a state, or nothing.
hold : (f : Nat) (δ : Decisions) (p : Plan A) (x : Place f δ p) → Maybe (Held f δ p (choices x))
hold f δ p x = by (back f δ p x) (only-its-own f δ p x)
  where
  by : (m : Maybe (At f)) → Whenever (Rightly f δ p x) m → Maybe (Held f δ p (choices x))
  by nothing  _ = nothing
  by (just s) h = just (held s h)

------------------------------------------------------------------------
-- 6. Slips

private
  same-nat-self : (a : Nat) → same-nat a a ≡ true
  same-nat-self zero    = refl
  same-nat-self (suc a) = same-nat-self a

  same-nat-true : (a b : Nat) → same-nat a b ≡ true → a ≡ b
  same-nat-true zero    zero    _ = refl
  same-nat-true (suc a) (suc b) e = cong suc (same-nat-true a b e)

  same-given-self : (δ : Decisions) → same-given δ δ ≡ true
  same-given-self []            = refl
  same-given-self ((i , b) ∷ δ) = trans (cong (_&& (sameID i i && same-given δ δ)) (same-bit-self b)) (trans (cong (_&& same-given δ δ) (key-itself i)) (same-given-self δ))

  same-given-true : (δ ε : Decisions) → same-given δ ε ≡ true → δ ≡ ε
  same-given-true []            []            _ = refl
  same-given-true ((i , b) ∷ δ) ((j , c) ∷ ε) e = three (same-bit-true b c (fst E)) (same-key i j (fst F)) (same-given-true δ ε (snd F))
    where
    E = both-true (same-bit b c) (sameID i j && same-given δ ε) e
    F = both-true (sameID i j) (same-given δ ε) (snd E)
    three : b ≡ c → i ≡ j → δ ≡ ε → ((i , b) ∷ δ) ≡ ((j , c) ∷ ε)
    three refl refl refl = refl

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  own-slip : (x : Place f δ p) → admit f δ p (written-out f δ x) ≡ just x
  own-slip (place π bs) = cong (λ b → if-same b π bs) (trans (cong (_&& same-given δ δ) (same-nat-self f)) (same-given-self δ))

  -- A slip of another fuel or of other decisions gives no place.
  no-other : (z : Slip) → Whenever (λ x → (Slip.for-fuel z ≡ f) × ((Slip.for-given z ≡ δ) × (written-out f δ x ≡ z))) (admit f δ p z)
  no-other (slip g ε π bs) = by (same-nat g f && same-given ε δ) refl
    where
    by : (b : Bool) → (same-nat g f && same-given ε δ) ≡ b → Whenever (λ x → (g ≡ f) × ((ε ≡ δ) × (written-out f δ x ≡ slip g ε π bs))) (if-same b π bs)
    by false _ = tt
    by true  e = a , d , same a d
      where
      E = both-true (same-nat g f) (same-given ε δ) e
      a = same-nat-true g f (fst E)
      d = same-given-true ε δ (snd E)
      same : g ≡ f → ε ≡ δ → slip f δ π bs ≡ slip g ε π bs
      same refl refl = refl
