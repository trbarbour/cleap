{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23P, the theorems. For every request, number and row, covered or not, the answers
-- are CA22G's. So its theorems hold here too: refusals, the first rank of a row that is there
-- twice, and the inverses under coverage.
module CA23P.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided)
open import CA14C.Program using (Keys ; Bits ; map ; flip)
open import CA14C.Project using (size)
open import CA18D.Keyed using (assign ; values ; bit-of)
open import CA18D.Word using (need ; length ; open-keys ; open-keysC ; shut ; shut-more ; consistent ; aliases ; sameID-self ; sameID-sound)
open import CA19B.Table using (follow)
open import CA20C.Assign using (assigned ; row-decisions ; or-false)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends ; endsC ; step)
open import CA20C.Partition using (Covers)
open import CA22G.Success as G using (Success ; top ; rest ; ladder ; bits ; number ; read ; open-at ; row-at ; row-number ; more-by)
open import CA22G.Exact as G-exact using (mapped ; successes ; _!_ ; winning-rows)
open import CA22H.Index using (Index ; none ; node ; joined ; count ; put ; start)
open import CA22H.Exact using (member ; requested ; without ; Tracks ; draw ; tracks-start ; tracks-need ; put-member ; put-count ; Right ; one-if)
open import CA23P.Select

private variable
  A : Set

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  pair : {B C : Set} {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → (b , c) ≡ (b′ , c′)
  pair refl refl = refl

------------------------------------------------------------------------
-- 1. Decisions, looked up

private
  earlier : (i : ID) (δ ε : Decisions) (b : Bool) → decided i δ ≡ just b → decided i (δ ++ ε) ≡ just b
  earlier i ((j , c) ∷ δ) ε b e with sameID i j
  ... | true  = e
  ... | false = earlier i δ ε b e

  later : (i : ID) (δ ε : Decisions) → decided i δ ≡ nothing → decided i (δ ++ ε) ≡ decided i ε
  later i []            ε e = refl
  later i ((j , c) ∷ δ) ε e with sameID i j
  later i ((j , c) ∷ δ) ε () | true
  ... | false = later i δ ε e

  shut-just : (i : ID) (δ : Decisions) → shut δ i ≡ true → Σ Bool λ b → decided i δ ≡ just b
  shut-just i δ e with decided i δ
  shut-just i δ e  | just b  = b , refl
  shut-just i δ () | nothing

  shut-nothing : (i : ID) (δ : Decisions) → shut δ i ≡ false → decided i δ ≡ nothing
  shut-nothing i δ e with decided i δ
  shut-nothing i δ () | just b
  shut-nothing i δ e  | nothing = refl

  newest : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
  newest i b δ with sameID i i in q
  ... | true  = refl
  ... | false = ⊥-elim (true≢false (trans (sym (sameID-self i)) q))

  passed : (i j : ID) (b : Bool) (δ : Decisions) → sameID j i ≡ false → decided j ((i , b) ∷ δ) ≡ decided j δ
  passed i j b δ q with sameID j i
  passed i j b δ () | true
  passed i j b δ q  | false = refl

  -- A new decision may stand behind the old ones: they say nothing about its key.
  moved : (i j : ID) (b : Bool) (ε X : Decisions) → decided i ε ≡ nothing → decided j ((i , b) ∷ (ε ++ X)) ≡ decided j (ε ++ (i , b) ∷ X)
  moved i j b ε X u with sameID j i in q
  ... | true  = sym (trans (later j ε _ (trans (cong (λ k → decided k ε) (sameID-sound j i q)) u)) (trans (cong (λ k → decided k ((i , b) ∷ X)) (sameID-sound j i q)) (newest i b X)))
  ... | false = go (decided j ε) refl
    where
    go : (c : Maybe Bool) → decided j ε ≡ c → decided j (ε ++ X) ≡ decided j (ε ++ (i , b) ∷ X)
    go (just c) v = trans (earlier j ε X c v) (sym (earlier j ε _ c v))
    go nothing  v = trans (later j ε X v) (sym (trans (later j ε _ v) (passed i j b X q)))

  values-same : (m : Nat) (η ζ : Decisions) (ws : Keys m) → ((j : ID) → decided j η ≡ decided j ζ) → values m η ws ≡ values m ζ ws
  values-same zero    η ζ _        e = refl
  values-same (suc m) η ζ (i , is) e = pair (cong bit-of (e i)) (values-same m η ζ is e)

------------------------------------------------------------------------
-- 2. The order of the open keys: from the request, by the index

-- For each key that is requested from here on, the index says whether it is open.
Agrees : (m : Nat) → Keys m → (ID → Bool) → Index → Set
Agrees m ws s t = (j : ID) → requested m ws j ≡ true → member j t ≡ flip (s j)

private
  or-right : (a b : Bool) → b ≡ true → (a || b) ≡ true
  or-right true  b e = refl
  or-right false b e = e

  first-named : (m : Nat) (i : ID) (is : Keys m) → requested (suc m) (i , is) i ≡ true
  first-named m i is = cong (_|| requested m is i) (sameID-self i)

  agrees-shut : (m : Nat) (i : ID) (is : Keys m) (s : ID → Bool) (t : Index) → Agrees (suc m) (i , is) s t → Agrees m is s t
  agrees-shut m i is s t h j r = h j (or-right (sameID j i) (requested m is j) r)

  agrees-open : (m : Nat) (i : ID) (is : Keys m) (s : ID → Bool) (t : Index) → Agrees m is s t → Agrees m is (λ j → sameID j i || s j) (put i false t)
  agrees-open m i is s t h j r with sameID j i | put-member i j false t
  ... | true  | e = e
  ... | false | e = trans e (h j r)

agrees : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Index) → Tracks m ws δ t → Agrees m ws (shut δ) t
agrees m ws δ t (_ , h) j r = trans (h j) (trans (cong (λ a → without a (shut δ j)) r) (as-flip (shut δ j)))
  where
  as-flip : (b : Bool) → without true b ≡ flip b
  as-flip true  = refl
  as-flip false = refl

------------------------------------------------------------------------
-- 3. One row

row-same : (m : Nat) (ws : Keys m) (t : Index) (ε : Decisions) (s : ID → Bool) → ((j : ID) → shut ε j ≡ s j) → Agrees m ws s t → (ss : List Nat) (k : Nat)
         → row-from m ws t ε ss k ≡ values m (ε ++ assign (open-keys m s ws) (bits (length (open-keys m s ws)) ss k)) ws
row-same zero    _        t ε s e h ss k = refl
row-same (suc m) (i , is) t ε s e h ss k = go (s i) refl
  where
  Goal : Bool → Bool → Set
  Goal a b = row-fromC a m i is t ε ss k ≡ values (suc m) (ε ++ assign (open-keysC b m s i is) (bits (length (open-keysC b m s i is)) ss k)) (i , is)
  into : (a b : Bool) → member i t ≡ a → s i ≡ b → Goal a b → Goal (member i t) (s i)
  into a b p q g = subst (λ a → Goal a (s i)) (sym p) (subst (Goal a) (sym q) g)
  below = agrees-shut m i is s t h
  go : (b : Bool) → s i ≡ b → Goal (member i t) (s i)
  go true  q = into false true (trans (h i (first-named m i is)) (cong flip q)) q
    (pair (sym (cong bit-of (trans (earlier i ε _ (fst u) (snd u)) (sym (snd u))))) (row-same m is t ε s e below ss k))
    where u = shut-just i ε (trans (e i) q)
  go false q = into true false (trans (h i (first-named m i is)) (cong flip q)) q (by (k < top (rest ss)) refl)
    where
    s′ : ID → Bool
    s′ j = sameID j i || s j
    os = open-keys m s′ is
    u = shut-nothing i ε (trans (e i) q)
    tail : (b : Bool) (l : Nat) → row-from m is (put i false t) ((i , b) ∷ ε) (rest ss) l ≡ values m (ε ++ (i , b) ∷ assign os (bits (length os) (rest ss) l)) is
    tail b l = trans (row-same m is (put i false t) ((i , b) ∷ ε) s′ (λ j → trans (shut-more i b ε j) (cong (sameID j i ||_) (e j))) (agrees-open m i is s t below) (rest ss) l)
      (values-same m _ _ is (λ j → moved i j b ε _ u))
    head : (b : Bool) (X : Decisions) → b ≡ bit-of (decided i (ε ++ (i , b) ∷ X))
    head b X = sym (cong bit-of (trans (later i ε _ u) (newest i b X)))
    by : (c : Bool) → (k < top (rest ss)) ≡ c → row-digit c m i is (put i false t) ε (rest ss) k
       ≡ values (suc m) (ε ++ assign (i ∷ os) (G.digit c (length os) (rest ss) k)) (i , is)
    by true  _ = pair (head false _) (tail false k)
    by false _ = pair (head true _) (tail true (k - top (rest ss)))

private
  -- What the row says of the keys from here on that are open
  Reads : (m : Nat) → Keys m → (ID → Bool) → (ID → Bool) → Bits m → Set
  Reads m ws s α ρ = (j : ID) → s j ≡ false → requested m ws j ≡ true → decided j (row-decisions m ws ρ) ≡ just (α j)

number-same : (m : Nat) (ws : Keys m) (t : Index) (s α : ID → Bool) → Agrees m ws s t → (ss : List Nat) (ρ : Bits m) → Reads m ws s α ρ
            → number-from m ws t ss ρ ≡ number (length (open-keys m s ws)) ss (read α (open-keys m s ws))
number-same zero    _        t s α h ss _       r = refl
number-same (suc m) (i , is) t s α h ss (b , ρ) r = go (s i) refl
  where
  Goal : Bool → Bool → Set
  Goal a c = number-fromC a b m i is t ss ρ ≡ number (length (open-keysC c m s i is)) ss (read α (open-keysC c m s i is))
  into : (a c : Bool) → member i t ≡ a → s i ≡ c → Goal a c → Goal (member i t) (s i)
  into a c p q g = subst (λ a → Goal a (s i)) (sym p) (subst (Goal a) (sym q) g)
  below = agrees-shut m i is s t h
  go : (c : Bool) → s i ≡ c → Goal (member i t) (s i)
  go true  q = into false true (trans (h i (first-named m i is)) (cong flip q)) q (number-same m is t s α below ss ρ later-on)
    where
    later-on : Reads m is s α ρ
    later-on j o n = trans (sym (passed i j b _ other)) (r j o (or-right (sameID j i) _ n))
      where
      other : sameID j i ≡ false
      other with sameID j i in p
      ... | false = refl
      ... | true  = ⊥-elim (true≢false (trans (sym q) (trans (cong s (sym (sameID-sound j i p))) o)))
  go false q = into true false (trans (h i (first-named m i is)) (cong flip q)) q (by b own)
    where
    s′ : ID → Bool
    s′ j = sameID j i || s j
    os = open-keys m s′ is
    own : α i ≡ b
    own = cong or-false (trans (sym (r i q (first-named m i is))) (newest i b _))
    later-on : Reads m is s′ α ρ
    later-on j o n = trans (sym (passed i j b _ (fst (neither (sameID j i) (s j) o)))) (r j (snd (neither (sameID j i) (s j) o)) (or-right (sameID j i) _ n))
      where
      neither : (p q : Bool) → (p || q) ≡ false → (p ≡ false) × (q ≡ false)
      neither false q e = refl , e
      neither true  q ()
    tail : number-from m is (put i false t) (rest ss) ρ ≡ number (length os) (rest ss) (read α os)
    tail = number-same m is (put i false t) s′ α (agrees-open m i is s t below) (rest ss) ρ later-on
    by : (b : Bool) → α i ≡ b → number-fromC true b m i is t ss ρ ≡ number (suc (length os)) ss (α i , read α os)
    by true  e = trans (cong (top (rest ss) +_) tail) (cong (λ b → number (suc (length os)) ss (b , read α os)) (sym e))
    by false e = trans tail (cong (λ b → number (suc (length os)) ss (b , read α os)) (sym e))

private
  -- The bit that CA20C's assignment gives a requested key is the one that stands first.
  row-reads : (m : Nat) (ws : Keys m) (ρ : Bits m) (s : ID → Bool) → Reads m ws s (assigned m ws [] ρ) ρ
  row-reads m ws ρ s j o n = let b , e = there m ws ρ n in trans e (cong just (sym (cong or-false (earlier j (row-decisions m ws ρ) [] b e))))
    where
    there : (m : Nat) (ws : Keys m) (ρ : Bits m) → requested m ws j ≡ true → Σ Bool λ b → decided j (row-decisions m ws ρ) ≡ just b
    there zero    _        _       ()
    there (suc m) (i , is) (b , ρ) n with sameID j i
    ... | true  = b , refl
    ... | false = there m is ρ n

------------------------------------------------------------------------
-- 4. The ends, each with a right index and the right powers

private
  put-same : (i : ID) (t : Index) → Right t → member i t ≡ false → count (put i false t) ≡ count t
  put-same []          none             p           e = refl
  put-same (false ∷ i) none             p           e = refl
  put-same (true ∷ i)  none             p           e = refl
  put-same []          (node h n l r)   (q , _)     e = sym (trans q (cong (λ b → one-if b + (count l + count r)) e))
  put-same (false ∷ i) (node h n l r)   (q , p , _) e = trans (at h _ r) (trans (cong (λ a → one-if h + (a + count r)) (put-same i l p e)) (sym q))
    where
    at : (h : Bool) (l r : Index) → count (joined h l r) ≡ one-if h + (count l + count r)
    at true  l r = refl
    at false l r = refl
  put-same (true ∷ i)  (node h n l r)   (q , _ , p) e = trans (at h l _) (trans (cong (λ a → one-if h + (count l + a)) (put-same i r p e)) (sym q))
    where
    at : (h : Bool) (l r : Index) → count (joined h l r) ≡ one-if h + (count l + count r)
    at true  l r = refl
    at false l r = refl

-- One draw, of any key: the powers stay right.
powers : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (t : Index) (ss : List Nat) → Tracks m ws δ t → ss ≡ ladder (need m δ ws)
       → after (member i t) ss ≡ ladder (need m ((i , b) ∷ δ) ws)
powers m ws δ i b t ss h e = trans (go (member i t) refl) (cong ladder (tracks-need m ws _ _ (draw m ws δ i b t h)))
  where
  counted : ss ≡ ladder (count t)
  counted = trans e (cong ladder (sym (tracks-need m ws δ t h)))
  go : (a : Bool) → member i t ≡ a → after a ss ≡ ladder (count (put i false t))
  go true  q = cong rest (trans counted (cong ladder (put-count i t (fst h) q)))
  go false q = trans counted (cong ladder (sym (put-same i t (fst h) q)))

Fits : (m : Nat) → Keys m → Decisions → List (Marked A) → List (End A) → Set
Fits m ws δ []                    []        = ⊤
Fits m ws δ []                    (_ ∷ _)   = ⊥
Fits m ws δ (_ ∷ _)               []        = ⊥
Fits m ws δ ((e , (t , ss)) ∷ ms) (e′ ∷ es) = (e ≡ e′) × ((Tracks m ws (follow δ (fst e)) t × (ss ≡ ladder (need m (follow δ (fst e)) ws))) × Fits m ws δ ms es)

private
  fits-++ : (m : Nat) (ws : Keys m) (δ : Decisions) (ms ns : List (Marked A)) (es fs : List (End A)) → Fits m ws δ ms es → Fits m ws δ ns fs → Fits m ws δ (ms ++ ns) (es ++ fs)
  fits-++ m ws δ []       ns []       fs g h           = h
  fits-++ m ws δ []       ns (_ ∷ _)  fs () h
  fits-++ m ws δ (_ ∷ _)  ns []       fs () h
  fits-++ m ws δ (_ ∷ ms) ns (_ ∷ es) fs (e , g , h) i = e , g , fits-++ m ws δ ms ns es fs h i

  fits-step : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (ms : List (Marked A)) (es : List (End A)) → Fits m ws ((i , b) ∷ δ) ms es → Fits m ws δ (map (onto i b) ms) (map (step i b) es)
  fits-step m ws δ i b []       []       h           = tt
  fits-step m ws δ i b []       (_ ∷ _)  ()
  fits-step m ws δ i b (_ ∷ _)  []       ()
  fits-step m ws δ i b (_ ∷ ms) (_ ∷ es) (e , g , h) = cong (step i b) e , g , fits-step m ws δ i b ms es h

marked-fits : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Index) (ss : List Nat) (p : Tree A) → Tracks m ws δ t → ss ≡ ladder (need m δ ws) → Fits m ws δ (marked f δ t ss p) (ends f δ p)
marked-fits m ws f δ t ss (ret _)        h e = refl , (h , e) , tt
marked-fits m ws f δ t ss fail           h e = refl , (h , e) , tt
marked-fits {A} m ws f δ t ss (choice i l r) h e = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → Fits m ws δ (markedC c f δ t ss i l r) (endsC c f δ i l r)
  go (just false) f       = marked-fits m ws f δ t ss l h e
  go (just true)  f       = marked-fits m ws f δ t ss r h e
  go nothing      zero    = refl , (h , e) , tt
  go nothing      (suc f) = fits-++ m ws δ _ _ _ _
    (fits-step m ws δ i false _ _ (marked-fits m ws f _ _ _ l (draw m ws δ i false t h) (powers m ws δ i false t ss h e)))
    (fits-step m ws δ i true _ _ (marked-fits m ws f _ _ _ r (draw m ws δ i true t h) (powers m ws δ i true t ss h e)))

------------------------------------------------------------------------
-- 5. Selection and rank

pick-same : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ms : List (Marked A)) (es : List (End A)) → Fits m ws δ ms es → (k : Nat) → pick m ws δ n ms k ≡ G.pick m ws δ n es k
pick-same m ws δ n []      []       h  k = refl
pick-same m ws δ n []      (_ ∷ _)  () k
pick-same m ws δ n (_ ∷ _) []       () k
pick-same m ws δ n (((r , lost) , _) ∷ ms)   (_ ∷ es) (q , _ , h) k = trans (pick-same m ws δ n ms es h k) (cong (λ e → G.pick m ws δ n (e ∷ es) k) q)
pick-same m ws δ n (((r , halted) , _) ∷ ms) (_ ∷ es) (q , _ , h) k = trans (pick-same m ws δ n ms es h k) (cong (λ e → G.pick m ws δ n (e ∷ es) k) q)
pick-same {A} m ws δ n (((r , won v) , (t , ss)) ∷ ms) (_ ∷ es) (q , (g , s) , h) k =
  trans (by (k < top ss)) (trans (cong (λ ss → G.at-win m ws δ n r v es (open-at m ws (follow δ r)) ss k) s) (cong (λ e → G.pick m ws δ n (e ∷ es) k) q))
  where
  by : (b : Bool) → choose b m ws δ n r v ms t ss k ≡ G.choose b m ws δ n r v es (open-at m ws (follow δ r)) ss k
  by true  = cong (λ ρ → just (ρ , r , n , v)) (row-same m ws t (follow δ r) (shut (follow δ r)) (λ _ → refl) (agrees m ws (follow δ r) t g) ss k)
  by false = pick-same m ws δ (suc n) ms es h (k - top ss)

seek-same : (m : Nat) (ws : Keys m) (δ : Decisions) (ms : List (Marked A)) (es : List (End A)) → Fits m ws δ ms es → (ρ : Bits m) → seek m ws δ (aliases m ws ρ) ms ρ ≡ G.seek m ws δ es ρ
seek-same m ws δ []      []       h  ρ = refl
seek-same m ws δ []      (_ ∷ _)  () ρ
seek-same m ws δ (_ ∷ _) []       () ρ
seek-same m ws δ (((r , lost) , _) ∷ ms)   (_ ∷ es) (q , _ , h) ρ = trans (seek-same m ws δ ms es h ρ) (cong (λ e → G.seek m ws δ (e ∷ es) ρ) q)
seek-same m ws δ (((r , halted) , _) ∷ ms) (_ ∷ es) (q , _ , h) ρ = trans (seek-same m ws δ ms es h ρ) (cong (λ e → G.seek m ws δ (e ∷ es) ρ) q)
seek-same {A} m ws δ (((r , won v) , (t , ss)) ∷ ms) (_ ∷ es) (q , (g , s) , h) ρ =
  trans (by (consistent m (follow δ r) ws ρ)) (cong (λ e → G.seek m ws δ (e ∷ es) ρ) q)
  where
  by : (b : Bool) → seek-in b m ws δ (aliases m ws ρ) ms t ss ρ ≡ G.seek-in b m ws δ es (open-at m ws (follow δ r)) ρ
  by true  = cong just (trans (number-same m ws t (shut (follow δ r)) (assigned m ws [] ρ) (agrees m ws (follow δ r) t g) ss ρ (row-reads m ws ρ _)) (cong (λ ss → row-number m ws (open-at m ws (follow δ r)) ss ρ) s))
  by false = trans (cong (more-by (top ss)) (seek-same m ws δ ms es h ρ)) (cong (λ ss → more-by (top ss) (G.seek m ws δ es ρ)) s)

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (p : Tree A) where

  private
    fits : Fits m ws δ (from-index f δ (start m ws δ) p) (ends f δ p)
    fits = marked-fits m ws f δ (start m ws δ) _ p (tracks-start m ws δ) (cong ladder (tracks-need m ws δ _ (tracks-start m ws δ)))

  -- The same answer to every request: each number and each row, served or refused
  selected-same : (k : Nat) → selected m ws f δ p k ≡ G.selected m ws f δ p k
  selected-same = pick-same m ws δ 0 _ _ fits

  ranked-same : (ρ : Bits m) → ranked m ws f δ p ρ ≡ G.ranked m ws f δ p ρ
  ranked-same = seek-same m ws δ _ _ fits

  -- So CA22G's theorems hold here. For any request:
  select-list : (k : Nat) → selected m ws f δ p k ≡ successes m ws δ 0 (ends f δ p) ! k
  select-list k = trans (selected-same k) (G-exact.select-list m ws f δ p k)

  rank-select : (ρ : Bits m) (k : Nat) → ranked m ws f δ p ρ ≡ just k → mapped fst (selected m ws f δ p k) ≡ just ρ
  rank-select ρ k e = trans (cong (mapped fst) (selected-same k)) (G-exact.rank-select m ws f δ p ρ k (trans (sym (ranked-same ρ)) e))

  -- And for one that covers the tree:
  module _ (h : Covers m ws δ p) where

    refused-past : (k : Nat) → (k < size (winning-rows m ws f δ p h)) ≡ false → selected m ws f δ p k ≡ nothing
    refused-past k e = trans (selected-same k) (G-exact.refused-past m ws f δ p h k e)

    select-rank : (k : Nat) (ρ : Bits m) → mapped fst (selected m ws f δ p k) ≡ just ρ → ranked m ws f δ p ρ ≡ just k
    select-rank k ρ e = trans (ranked-same ρ) (G-exact.select-rank m ws f δ p h k ρ (trans (sym (cong (mapped fst) (selected-same k))) e))
