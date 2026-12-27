{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30I, the theorems, for all plans, decisions, fuel and numbers of answers. A name may be
-- repeated in a block, in a split behind another one, and in the decisions, where the newest one
-- counts. The price of each block is CA18D's, the conditions are CA27D's, and the replies are those
-- of CA23G's reader and of the search.
module CA30I.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime hiding (left ; right)
open import CA10C.Polynomials using (+-suc ; +-zero)
open import CA10D.Agreement using (newest ; decided-newest)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (Trie ; leaf ; node ; at ; put ; meet ; same ; beyond ; inside ; apart)
open import CA13H.Enumerate using (listed ; listed?)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA14C.Program using (Keys ; Bits ; Guards ; Term ; Var ; bit ; map ; same-bit)
open import CA15A.Solve using (store)
open import CA15A.Translate using (row)
open import CA18D.Word using (need)
open import CA19B.Exact using (exact-plan)
open import CA19B.Plan
open import CA19B.Told using (solved ; paid)
open import CA23G.Cursor
import CA23G.Reader as List-read
open import CA23G.Right using (read-store ; ends-right)
open import CA27D.Cost using (writes-exact ; spent ; if-new)
open import CA27D.Exact using (indexed-right)
open import CA27D.Index using (Index ; decisions ; learn ; pass ; indexed)
open import CA28A.Exact using (same-solutions)
open import CA30I.Known
open import CA30I.Reader

private variable
  A B : Set
  δ : Decisions

------------------------------------------------------------------------
-- 1. The index of the history is CA27D's, with other values.

retyped-put : (f : A → B) (i : ID) (a : A) (T : Trie A) → retyped f (put i a T) ≡ put i (f a) (retyped f T)
retyped-put f i a leaf           = refl
retyped-put f i a (node w m l r) = go (meet w i)
  where
  open import CA11C.Compressed using (putM ; fork)
  node-l : {l l′ r : Trie B} {m : Maybe B} → l ≡ l′ → node w m l r ≡ node w m l′ r
  node-l refl = refl
  node-r : {l r r′ : Trie B} {m : Maybe B} → r ≡ r′ → node w m l r ≡ node w m l r′
  node-r refl = refl
  go : (M : _) → retyped f (putM M i a w m l r) ≡ putM M i (f a) w (mapMaybe f m) (retyped f l) (retyped f r)
  go same              = refl
  go (beyond false j)  = node-l (retyped-put f j a l)
  go (beyond true j)   = node-r (retyped-put f j a r)
  go (inside false u)  = refl
  go (inside true u)   = refl
  go (apart false u j) = refl
  go (apart true u j)  = refl

same-index : {m : Nat} (δ : Decisions) → retyped (bit {m}) (known δ) ≡ decisions δ
same-index []            = refl
same-index ((i , b) ∷ δ) = trans (retyped-put bit i b (known δ)) (cong (put i (bit b)) (same-index δ))

in-block-right : {m : Nat} (K : Kept δ) → in-block {m = m} K ≡ decisions δ
in-block-right {δ} K = trans (cong (retyped bit) (right K)) (same-index δ)

-- What it says of a name is the newest decision.
known-right : (δ : Decisions) (i : ID) → at (known δ) i ≡ decided i δ
known-right []            i = refl
known-right ((j , b) ∷ δ) i = trans (at-put j b (known δ) i) (trans (cong (newest (sameID i j) b) (known-right δ i)) (sym (decided-newest j b δ i)))

asked-right : (K : Kept δ) (i : ID) → at (trie K) i ≡ decided i δ
asked-right {δ} K i = trans (cong (λ T → at T i) (right K)) (known-right δ i)

------------------------------------------------------------------------
-- 2. ONE BLOCK: CA27D's conditions and CA18D's price

told-same : {m : Nat} (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) → fst (pass⁺ n to T ks) ≡ fst (pass n to T ks)
told-same zero    to T _        = refl
told-same (suc n) to T (i , is) = cong (CA27D.Index.tell (at T i) (to (inl tt))) (told-same n _ (learn (at T i) i (to (inl tt)) T) is)

counted-same : {m : Nat} (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) → snd (pass⁺ n to T ks) ≡ spent (if-new (λ _ _ → 1)) n to T ks
counted-same zero    to T _        = refl
counted-same {m} (suc n) to T (i , is) = trans (cong (counted (at T i)) (counted-same n _ (learn (at T i) i (to (inl tt)) T) is)) (go (at T i) _)
  where
  go : (r : Maybe (Term m)) (k : Nat) → counted r k ≡ if-new (λ _ _ → 1) r i T + k
  go (just _) k = refl
  go nothing  k = refl

told-right : (n : Nat) (K : Kept δ) (ks : Keys n) → fst (told-and-priced n K ks) ≡ indexed n δ ks
told-right {δ} n K ks = trans (told-same n (λ x → x) (in-block K) ks) (cong (λ T → fst (pass n (λ x → x) T ks)) (in-block-right K))

price-right : (n : Nat) (K : Kept δ) (ks : Keys n) → snd (told-and-priced n K ks) ≡ need n δ ks
price-right {δ} n K ks = trans (counted-same n (λ x → x) (in-block K) ks) (trans (cong (λ T → spent (if-new (λ _ _ → 1)) n (λ x → x) T ks) (in-block-right K)) (writes-exact n δ ks))

------------------------------------------------------------------------
-- 3. What the blocks of `walk` give is CA19B's account of the plan.

private
  two-joined : {a b c d : Outcome A} → a ≡ b → c ≡ d → join a c ≡ join b d
  two-joined refl refl = refl

  pair : {xs ys : List A} {s t : Status} → xs ≡ ys → s ≡ t → outcome xs s ≡ outcome ys t
  pair refl refl = refl

  join-assoc : (a b c : Outcome A) → join (join a b) c ≡ join a (join b c)
  join-assoc a b c = pair (++-assoc (answers a) (answers b) (answers c)) (both-assoc (status a) (status b) (status c))
    where
    ++-assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
    ++-assoc []       ys zs = refl
    ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)
    both-assoc : (a b c : Status) → both (both a b) c ≡ both a (both b c)
    both-assoc exhausted b c = refl
    both-assoc cut       b c = refl

  join-none : (o : Outcome A) → join o none ≡ o
  join-none (outcome xs s) = pair (nil xs) (stays s)
    where
    nil : {A : Set} (xs : List A) → xs ++ [] ≡ xs
    nil []       = refl
    nil (x ∷ xs) = cong (x ∷_) (nil xs)
    stays : (s : Status) → both s exhausted ≡ s
    stays exhausted = refl
    stays cut       = refl

module _ {A : Set} (f : Nat) where

  of-block : Ready A → Outcome A
  of-block r = paid (draws r + need (width r) (here r) (keys r)) f (map (result r) (solved (width r) (here r) (keys r) (guards r)))

  all-of : List (Ready A) → Outcome A
  all-of []       = none
  all-of (r ∷ rs) = join (of-block r) (all-of rs)

  private
    -- CA19B's account of blocks that lie behind `t` draws
    behind : Nat → Entry → Entry
    behind t nothing        = nothing
    behind t (just (u , ε)) = just (t + u , ε)

    of-branch : Nat → Decisions → Branch A → Outcome A
    of-branch t δ β = entered (behind t (enter δ (route β))) f (width′ β) (keys′ β) (guards′ β) (result′ β)
      where open Branch renaming (width to width′ ; keys to keys′ ; guards to guards′ ; result to result′)

    from : Nat → Decisions → List (Branch A) → Outcome A
    from t δ []       = none
    from t δ (β ∷ βs) = join (of-branch t δ β) (from t δ βs)

    from-++ : (t : Nat) (δ : Decisions) (βs γs : List (Branch A)) → from t δ (βs ++ γs) ≡ join (from t δ βs) (from t δ γs)
    from-++ t δ []       γs = refl
    from-++ t δ (β ∷ βs) γs = trans (cong (join (of-branch t δ β)) (from-++ t δ βs γs)) (sym (join-assoc (of-branch t δ β) (from t δ βs) (from t δ γs)))

    -- One side of a split, by what is decided about its name
    if-same : Bool → Outcome A → Outcome A
    if-same true  o = o
    if-same false o = none

    side : Maybe Bool → Nat → Decisions → ID → Bool → List (Branch A) → Outcome A
    side (just c) t δ i b βs = if-same (same-bit c b) (from t δ βs)
    side nothing  t δ i b βs = from (suc t) ((i , b) ∷ δ) βs

    side-right : (d : Maybe Bool) (t : Nat) (δ : Decisions) (i : ID) (b : Bool) → decided i δ ≡ d → (βs : List (Branch A)) → from t δ (map (via i b) βs) ≡ side d t δ i b βs
    side-right (just c) t δ i b e []       = by (same-bit c b)
      where
      by : (s : Bool) → none ≡ if-same s none
      by true  = refl
      by false = refl
    side-right nothing  t δ i b e []       = refl
    side-right d        t δ i b e (β ∷ βs) = trans (two-joined (cong (λ d → R (behind t (enterC d δ i b (route β)))) e) (side-right d t δ i b e βs)) (first-block d)
      where
      R : Entry → Outcome A
      R E = entered E f (Branch.width β) (Branch.keys β) (Branch.guards β) (Branch.result β)
      more : (E : Entry) → R (behind t (one-more E)) ≡ R (behind (suc t) E)
      more nothing        = refl
      more (just (u , ε)) = cong (λ k → R (just (k , ε))) (+-suc t u)
      first-block : (d : Maybe Bool) → join (R (behind t (enterC d δ i b (route β)))) (side d t δ i b βs) ≡ side d t δ i b (β ∷ βs)
      first-block nothing  = cong (λ o → join o (from (suc t) ((i , b) ∷ δ) βs)) (more (enter ((i , b) ∷ δ) (route β)))
      first-block (just c) = by (same-bit c b)
        where
        by : (s : Bool) → join (R (behind t (only-if s (enter δ (route β))))) (if-same s (from t δ βs)) ≡ if-same s (from t δ (β ∷ βs))
        by true  = refl
        by false = refl

  walk-right : (t : Nat) (K : Kept δ) (p : Plan A) (rs : List (Ready A)) → all-of (walk t K p rs) ≡ join (from t δ (branches p)) (all-of rs)
  walk-right {δ} t K (block n ks gs g) rs = trans (cong (λ k → join (paid (k + need n δ ks) f (map g (solved n δ ks gs))) (all-of rs)) (sym (+-zero t))) (sym (join-assoc (paid (t + 0 + need n δ ks) f (map g (solved n δ ks gs))) none (all-of rs)))
  walk-right {δ} t K (split i p q) rs = trans (by (at (trie K) i) (asked-right K i)) (cong (λ o → join o (all-of rs)) (sym (from-++ t δ (map (via i false) (branches p)) (map (via i true) (branches q)))))
    where
    by : (d : Maybe Bool) → d ≡ decided i δ → all-of (walkC d t K i p q rs) ≡ join (join (from t δ (map (via i false) (branches p))) (from t δ (map (via i true) (branches q)))) (all-of rs)
    by d e = trans (go d) (cong (λ o → join o (all-of rs)) (sym (two-joined (side-right d t δ i false (sym e) (branches p)) (side-right d t δ i true (sym e) (branches q)))))
      where
      go : (d : Maybe Bool) → all-of (walkC d t K i p q rs) ≡ join (join (side d t δ i false (branches p)) (side d t δ i true (branches q))) (all-of rs)
      go (just false) = trans (walk-right t K p rs) (cong (λ o → join o (all-of rs)) (sym (join-none (from t δ (branches p)))))
      go (just true)  = walk-right t K q rs
      go nothing      = trans (walk-right (suc t) (extend K i false) p _) (trans (cong (join (from (suc t) ((i , false) ∷ δ) (branches p))) (walk-right (suc t) (extend K i true) q rs))
        (sym (join-assoc (from (suc t) ((i , false) ∷ δ) (branches p)) (from (suc t) ((i , true) ∷ δ) (branches q)) (all-of rs))))

  private
    from-zero : (δ : Decisions) (βs : List (Branch A)) → from 0 δ βs ≡ all-observed f δ βs
    from-zero δ []       = refl
    from-zero δ (β ∷ βs) = two-joined (at-zero (enter δ (route β))) (from-zero δ βs)
      where
      at-zero : (E : Entry) → entered (behind 0 E) f (Branch.width β) (Branch.keys β) (Branch.guards β) (Branch.result β) ≡ entered E f (Branch.width β) (Branch.keys β) (Branch.guards β) (Branch.result β)
      at-zero nothing  = refl
      at-zero (just _) = refl

  -- THE BLOCKS OF A PLAN GIVE THE SEARCH'S OUTCOME: answers, order, repetitions and status
  blocks-right : (δ : Decisions) (p : Plan A) → all-of (blocks f δ p) ≡ search f δ (tree p)
  blocks-right δ p = trans (walk-right 0 (start δ) p []) (trans (join-none (from 0 δ (branches p))) (trans (from-zero δ (branches p)) (sym (exact-plan p f δ))))

  ----------------------------------------------------------------------
  -- 4. The reader gives them one by one.

  private
    From : Maybe (At {A} f) → List A → Set
    From = Gives (shown f) (after f)

    through : (r : Ready A) (σ : Store (width r)) (rs : List (Ready A)) (ys : List A) → From (seek f rs) ys
            → (m : Maybe (Val (width r))) (ρs : List (Val (width r))) → Gives itself (next-in (width r) σ) m ρs
            → From (moved f r σ m rs) (map (result r) (map (row (width r)) ρs) ++ ys)
    through r σ rs ys h m []       refl                   = h
    through r σ rs ys h m (ρ ∷ ρs) (_ , refl , refl , g) = at-row r σ ρ rs , refl , refl , through r σ rs ys h (next-in (width r) σ ρ) ρs g

    rows-of : (r : Ready A) (s : Maybe (Store (width r))) (rs : List (Ready A)) (ys : List A) → From (seek f rs) ys
            → From (opened f r s rs) (map (result r) (map (row (width r)) (listed? (width r) s)) ++ ys)
    rows-of r nothing  rs ys h = h
    rows-of r (just σ) rs ys h = through r σ rs ys h (just (first-in (width r) σ)) (listed (width r) σ) (gives-listed (width r) σ)

  gives : (rs : List (Ready A)) → From (seek f rs) (answers (all-of rs))
  gives []       = refl
  gives (r ∷ rs) = with-price (snd gk) (price-right (width r) (index r) (keys r))
    where
    n = width r
    ε = here r
    gk = told-and-priced n (index r) (keys r)
    ys = answers (all-of rs)
    with-price : (k : Nat) → k ≡ need n ε (keys r) → From (paying f r (fst gk) (draws r + k) (≤-or-more (draws r + k) f) rs) (answers (of-block r) ++ ys)
    with-price k refl = by (≤-or-more (draws r + k) f)
      where
      by : (c : Paid {A} f (draws r + k)) → From (paying f r (fst gk) (draws r + k) c rs) (answers (at-fuel {n = draws r + k} {f} c (map (result r) (solved n ε (keys r) (guards r)))) ++ ys)
      by (inl _) = subst (λ ρs → From (opened f r (store n (fst gk ++ guards r)) rs) (map (result r) ρs ++ ys))
        (same-solutions n ε (keys r) (fst gk) (guards r) (λ ρ → trans (cong (λ cs → CA14C.Program.satisfies n cs ρ) (told-right n (index r) (keys r))) (indexed-right n ε (keys r) ρ)))
        (rows-of r (store n (fst gk ++ guards r)) rs ys (gives rs))
      by (inr _) = gives rs

  charges-right : (rs : List (Ready A)) → charges f rs ≡ status (all-of rs)
  charges-right []       = refl
  charges-right (r ∷ rs) = trans (cong (λ k → both (charged {A} f (draws r + k) (≤-or-more (draws r + k) f)) (charges f rs)) (price-right (width r) (index r) (keys r)))
    (trans (cong (both _) (charges-right rs)) (cong (λ s → both s (status (all-of rs))) (by (≤-or-more (draws r + need (width r) (here r) (keys r)) f))))
    where
    by : (c : Paid {A} f (draws r + need (width r) (here r) (keys r)))
       → charged {A} f _ c ≡ status (at-fuel {n = draws r + need (width r) (here r) (keys r)} {f} c (map (result r) (solved (width r) (here r) (keys r) (guards r))))
    by (inl _) = refl
    by (inr _) = refl

------------------------------------------------------------------------
-- 5. THE REPLIES ARE UNCHANGED, for any number q of answers.

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  by-search : (q : Nat) → read f δ p q ≡ firsts q (answers (search f δ (tree p)))
  by-search q = trans (ask-firsts q (seek f (blocks f δ p)) _ (gives f (blocks f δ p))) (cong (λ o → firsts q (answers o)) (blocks-right f δ p))

  same-replies : (q : Nat) → read f δ p q ≡ List-read.read f δ p q
  same-replies q = trans (by-search q) (trans (cong (λ o → firsts q (answers o)) (exact-plan p f δ)) (sym (read-store f δ p q)))

  same-status : ends f δ p ≡ List-read.ends f δ p
  same-status = trans (charges-right f (blocks f δ p)) (trans (cong status (blocks-right f δ p)) (sym (ends-right f δ p)))

  -- A request goes on where the last one ended.
  reads-on : (q r : Nat) → ask (shown f) (after f) r (later-on (shown f) (after f) q (seek f (blocks f δ p))) ≡ firsts r (without q (answers (search f δ (tree p))))
  reads-on q r = trans (ask-firsts r _ _ (goes-on q (seek f (blocks f δ p)) _ (gives f (blocks f δ p)))) (cong (λ o → firsts r (without q (answers o))) (blocks-right f δ p))
