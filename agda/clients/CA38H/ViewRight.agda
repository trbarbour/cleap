{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, when a view is right. `shown i v`: the block with the place i shows v. A view is right if the blocks of each entry really share nothing
-- (`True`). Then each answer of `apart` is true (`apart-right`). Each entry that is added may be used in all orders of its blocks (`add-true`).
--   A list of answers from elsewhere needn't be right. It is enough that each 0 in it is either right or beside an answer for the same blocks that is right
-- (`answers-true`): in the second case that one isn't 0 and the 0 is dropped, or it is 0 and then both are right.
module CA38H.ViewRight where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested)
open import CA29D.Forest using (Family)
open import CA38G.Labels using (Tag ; own ; made) renaming (at to has)
open import CA38H.View

private variable
  X : Set
  n : Nat

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  both-of : {p q : Bool} → (p && q) ≡ true → (p ≡ true) × (q ≡ true)
  both-of {true}  {true}  e = refl , refl
  both-of {true}  {false} ()
  both-of {false} {q}     ()

  one-of-two : (p q : Bool) → (p || q) ≡ true → (p ≡ true) ⊎ (q ≡ true)
  one-of-two true  q e = inl refl
  one-of-two false q e = inr e

  between : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  between zero    zero    _ _ = refl
  between zero    (suc b) _ ()
  between (suc a) zero    () _
  between (suc a) (suc b) p q = cong suc (between a b p q)

  just-same : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-same {x = x} e = cong (λ { (just z) → z ; nothing → x }) e

equal-is : (i k : Nat) → equal i k ≡ true → i ≡ k
equal-is i k e = between i k (means (i ≤ᵇ k) (tested i k) (fst (both-of e))) (means (k ≤ᵇ i) (tested k i) (snd (both-of {i ≤ᵇ k} e)))
  where
  means : {a b : Nat} (c : Bool) → Means a b c → c ≡ true → a ≤ b
  means true  m _ = m
  means false m ()

-- What is found after a change was there before, or it is what was changed.
after-change : (i k : Nat) (f : X → X) (xs : Family X n) (y : X) → at-place k (change-at i f xs) ≡ just y →
               (at-place k xs ≡ just y) ⊎ ((k ≡ i) × Σ X λ x → (at-place k xs ≡ just x) × (y ≡ f x))
after-change {n = zero}  i k f xs       y ()
after-change {X} {suc n} i k f (xs , x) y = by (equal i n) (equal-is i n) (equal k n) (equal-is k n)
  where
  Before : Bool → Maybe X
  Before c = choose c (just x) (at-place k xs)
  After : Bool → Bool → Maybe X
  After b c = choose c (just (snd (new b))) (at-place k (fst (new b)))
    where
    new : Bool → Family X (suc n)
    new b = choose b (xs , f x) (change-at i f xs , x)
  by : (b : Bool) → (b ≡ true → i ≡ n) → (c : Bool) → (c ≡ true → k ≡ n) → After b c ≡ just y → (Before c ≡ just y) ⊎ ((k ≡ i) × Σ X λ x′ → (Before c ≡ just x′) × (y ≡ f x′))
  by true  p true  q e = inr (trans (q refl) (sym (p refl)) , (x , (refl , sym (just-same e))))
  by true  p false q e = inl e
  by false p true  q e = inl e
  by false p false q e = after-change i k f xs y e

-- The same for a cell of a view
after-pair : (i k a b : Nat) (f : Nothing → Nothing) (V : View n) (c : Nothing) → cell-at (change-pair i k f V) a b ≡ just c →
             (cell-at V a b ≡ just c) ⊎ (((a ≡ i) × (b ≡ k)) × Σ Nothing λ c′ → (cell-at V a b ≡ just c′) × (c ≡ f c′))
after-pair {n} i k a b f V c e = row (at-place a (change-at i (change-at k f) V)) refl e
  where
  row : (r : Maybe (Family Nothing n)) → at-place a (change-at i (change-at k f) V) ≡ r → row-cell b r ≡ just c →
        (cell-at V a b ≡ just c) ⊎ (((a ≡ i) × (b ≡ k)) × Σ Nothing λ c′ → (cell-at V a b ≡ just c′) × (c ≡ f c′))
  row nothing  p ()
  row (just r) p h with after-change i a (change-at k f) V r p
  ... | inl q = inl (trans (cong (row-cell b) q) h)
  ... | inr (ai , (r′ , (q , refl))) with after-change k b f r′ c h
  ...   | inl u = inl (trans (cong (row-cell b) q) u)
  ...   | inr (bk , (c′ , (u , w))) = inr ((ai , bk) , (c′ , (trans (cong (row-cell b) q) u , w)))

module Right {A : Set} (shown : Nat → A → Bool) where

  None₂ : Nat → Nat → Set
  None₂ a b = (v : A) → shown a v ≡ true → shown b v ≡ true → ⊥

  None₃ : Nat → Nat → Nat → Set
  None₃ a b c = (v : A) → shown a v ≡ true → shown b v ≡ true → shown c v ≡ true → ⊥

  Share-nothing : Blocks → Set
  Share-nothing (two a b)     = None₂ a b
  Share-nothing (three a b c) = None₃ a b c

  True-cell : Nat → Nat → Nothing → Set
  True-cell a b c = (both c ≡ true → None₂ a b) × ((x : Nat) → x ∈ with-third c → None₃ x a b)

  record True (V : View n) : Set where
    field
      each-cell : (a b : Nat) (c : Nothing) → cell-at V a b ≡ just c → True-cell a b c
  open True public

  ------------------------------------------------------------------------
  -- 1. Entries

  private
    change-true : (i k : Nat) (f : Nothing → Nothing) (V : View n) → ((c : Nothing) → True-cell i k c → True-cell i k (f c)) → True V → True (change-pair i k f V)
    change-true i k f V h T = record { each-cell = cell }
      where
      cell : (a b : Nat) (c : Nothing) → cell-at (change-pair i k f V) a b ≡ just c → True-cell a b c
      cell a b c e with after-pair i k a b f V c e
      ... | inl q = each-cell T a b c q
      ... | inr ((refl , refl) , (c′ , (q , refl))) = h c′ (each-cell T i k c′ q)

    pair-true : (a b : Nat) → None₂ a b → (c : Nothing) → True-cell a b c → True-cell a b (add-pair c)
    pair-true a b n c (_ , t) = (λ _ → n) , t

    third-true : (x a b : Nat) → None₃ x a b → (c : Nothing) → True-cell a b c → True-cell a b (add-third x c)
    third-true x a b n c (p , t) = p , λ { y (inl refl) → n ; y (inr i) → t y i }

  add-true : (q : Blocks) (V : View n) → Share-nothing q → True V → True (add q V)
  add-true (two a b)     V n T = change-true a b add-pair _ (pair-true a b n) (change-true b a add-pair V (pair-true b a λ v p q → n v q p) T)
  add-true (three a b c) V n T =
    change-true b c (add-third a) _ (third-true a b c n) (change-true c b (add-third a) _ (third-true a c b λ v x y z → n v x z y)
      (change-true a c (add-third b) _ (third-true b a c λ v x y z → n v y x z) (change-true c a (add-third b) _ (third-true b c a λ v x y z → n v z x y)
        (change-true a b (add-third c) _ (third-true c a b λ v x y z → n v y z x) (change-true b a (add-third c) V (third-true c b a λ v x y z → n v z y x) T)))))

  add-all-true : (qs : List Blocks) (V : View n) → ((q : Blocks) → q ∈ qs → Share-nothing q) → True V → True (add-all qs V)
  add-all-true []       V h T = T
  add-all-true (q ∷ qs) V h T = add-true q (add-all qs V) (h q (inl refl)) (add-all-true qs V (λ p i → h p (inr i)) T)

  ------------------------------------------------------------------------
  -- 2. What the walk is told

  -- `p` and `q` say what the two members were made from, and each has its own block in it.
  apart-right : (V : View n) → True V → (p q : Tag) → has (own p) (made p) ≡ true → has (own q) (made q) ≡ true → apart V p q ≡ true →
                (v : A) → ((i : Nat) → has i (made p) ≡ true → shown i v ≡ true) → ((i : Nat) → has i (made q) ≡ true → shown i v ≡ true) → ⊥
  apart-right V T p q op oq e v hp hq = by (cell-at V (own p) (own q)) refl e
    where
    some : (xs : List Nat) → any-of xs p ≡ true → Σ Nat λ x → (x ∈ xs) × (has x (made p) ≡ true)
    some []       ()
    some (x ∷ xs) e with one-of-two (has x (made p)) (any-of xs p) e
    ... | inl h = x , (inl refl , h)
    ... | inr h = let y , (i , k) = some xs h in y , (inr i , k)
    by : (c : Maybe Nothing) → cell-at V (own p) (own q) ≡ c → told-by c p ≡ true → ⊥
    by nothing  k ()
    by (just c) k e with one-of-two (both c) (any-of (with-third c) p) e
    ... | inl b = fst (each-cell T (own p) (own q) c k) b v (hp (own p) op) (hq (own q) oq)
    ... | inr t = let x , (i , m) = some (with-third c) t in snd (each-cell T (own p) (own q) c k) x i v (hp x m) (hp (own p) op) (hq (own q) oq)

  ------------------------------------------------------------------------
  -- 3. Answers from elsewhere

  Right-answer : Answer → Set
  Right-answer (q , zero)  = Share-nothing q
  Right-answer (q , suc _) = Σ A λ v → (i : Nat) → one-of i q ≡ true → shown i v ≡ true

  private
    All : Blocks → A → Set
    All q v = (i : Nat) → one-of i q ≡ true → shown i v ≡ true

    share : (q : Blocks) → ((v : A) → All q v → ⊥) → Share-nothing q
    share (two a b) h v p q = h v λ i e → by i (one-of-two (equal i a) (equal i b) e)
      where
      by : (i : Nat) → (equal i a ≡ true) ⊎ (equal i b ≡ true) → shown i v ≡ true
      by i (inl e) = trans (cong (λ k → shown k v) (equal-is i a e)) p
      by i (inr e) = trans (cong (λ k → shown k v) (equal-is i b e)) q
    share (three a b c) h v p q r = h v λ i e → by i (one-of-two (equal i a) (equal i b || equal i c) e)
      where
      by : (i : Nat) → (equal i a ≡ true) ⊎ ((equal i b || equal i c) ≡ true) → shown i v ≡ true
      by i (inl e) = trans (cong (λ k → shown k v) (equal-is i a e)) p
      by i (inr e) with one-of-two (equal i b) (equal i c) e
      ... | inl f = trans (cong (λ k → shown k v) (equal-is i b f)) q
      ... | inr f = trans (cong (λ k → shown k v) (equal-is i c f)) r

    equal-self : (i : Nat) → equal i i ≡ true
    equal-self i = by (i ≤ᵇ i) (tested i i)
      where
      refl-≤ : (i : Nat) → i ≤ i
      refl-≤ zero    = tt
      refl-≤ (suc i) = refl-≤ i
      never : (i : Nat) → suc i ≤ i → ⊥
      never zero    ()
      never (suc i) l = never i l
      by : (b : Bool) → Means i i b → (b && b) ≡ true
      by true  _ = refl
      by false m = ⊥-elim (never i m)

    or-right : (p : Bool) {q : Bool} → q ≡ true → (p || q) ≡ true
    or-right true  e = refl
    or-right false e = e
    or-left : {p q : Bool} → p ≡ true → (p || q) ≡ true
    or-left refl = refl

    nothing-in-it : (q : Blocks) → Share-nothing q → (v : A) → All q v → ⊥
    nothing-in-it (two a b)     n v h = n v (h a (or-left (equal-self a))) (h b (or-right (equal b a) (equal-self b)))
    nothing-in-it (three a b c) n v h = n v (h a (or-left (equal-self a))) (h b (or-right (equal b a) (or-left (equal-self b)))) (h c (or-right (equal c a) (or-right (equal c b) (equal-self c))))

    -- If all blocks of p are in q, what q shows p shows.
    inside-shows : (p q : Blocks) → inside p q ≡ true → (v : A) → All q v → All p v
    inside-shows (two a b) q e v h i m with one-of-two (equal i a) (equal i b) m
    ... | inl f = trans (cong (λ k → shown k v) (equal-is i a f)) (h a (fst (both-of e)))
    ... | inr f = trans (cong (λ k → shown k v) (equal-is i b f)) (h b (snd (both-of {one-of a q} e)))
    inside-shows (three a b c) q e v h i m with one-of-two (equal i a) (equal i b || equal i c) m
    ... | inl f = trans (cong (λ k → shown k v) (equal-is i a f)) (h a (fst (both-of e)))
    ... | inr r with one-of-two (equal i b) (equal i c) r
    ...   | inl f = trans (cong (λ k → shown k v) (equal-is i b f)) (h b (fst (both-of (snd (both-of {one-of a q} e)))))
    ...   | inr f = trans (cong (λ k → shown k v) (equal-is i c f)) (h c (snd (both-of {one-of b q} (snd (both-of {one-of a q} e)))))

    zero-is : (k : Nat) → is-zero k ≡ true → k ≡ 0
    zero-is zero    e = refl
    zero-is (suc _) ()

    -- Not denied: each answer for the same blocks is 0.
    all-zero : (q : Blocks) (es : List Answer) → denied q es ≡ false → (p : Blocks) (k : Nat) → (p , k) ∈ es → same-blocks q p ≡ true → k ≡ 0
    all-zero q []             d p k ()
    all-zero q ((r , l) ∷ es) d p k (inr i) s = all-zero q es (second (choose (is-zero l) false (same-blocks q r)) d) p k i s
      where
      second : (a : Bool) {b : Bool} → (a || b) ≡ false → b ≡ false
      second true  ()
      second false e = e
    all-zero q ((r , l) ∷ es) d p k (inl e) s = trans (sym (cong snd e)) (at-first l (subst (λ r → same-blocks q r ≡ true) (sym (cong fst e)) s) d)
      where
      at-first : (l : Nat) → same-blocks q r ≡ true → (choose (is-zero l) false (same-blocks q r) || denied q es) ≡ false → l ≡ 0
      at-first zero    s d = refl
      at-first (suc l) s d = ⊥-elim (true≢false (trans (sym (trans (cong (_|| denied q es) s) refl)) d))

  -- For the blocks of this answer there is one in the list that is right.
  Backed : List Answer → Answer → Set
  Backed es (q , _) = Σ Answer λ f → (f ∈ es) × ((same-blocks q (fst f) ≡ true) × Right-answer f)

  kept-right : (es rs : List Answer) → ((e : Answer) → e ∈ rs → Backed es e) → (q : Blocks) → q ∈ kept-zeros es rs → Share-nothing q
  kept-right es []             h q ()
  kept-right es ((p , k) ∷ rs) h q = by (is-zero k) (denied p es) refl
    where
    later = kept-right es rs (λ e i → h e (inr i)) q
    by : (z d : Bool) → denied p es ≡ d → q ∈ choose (z && choose d false true) (p ∷ kept-zeros es rs) (kept-zeros es rs) → Share-nothing q
    by false d     e i          = later i
    by true  true  e i          = later i
    by true  false e (inr i)    = later i
    by true  false e (inl refl) = backed (h (p , k) (inl refl))
      where
      backed : Backed es (p , k) → Share-nothing p
      backed ((f , l) , (i , (s , r))) = at-zero l (all-zero p es e f l i s) r
        where
        at-zero : (l : Nat) → l ≡ 0 → Right-answer (f , l) → Share-nothing p
        at-zero zero    _ r = share p λ v a → nothing-in-it f r v (inside-shows f p (snd (both-of {inside p f} s)) v a)
        at-zero (suc _) ()

  blank-true : True (blank {n})
  blank-true {n} = record { each-cell = λ a b c e → row a b c (at-place a (blank {n})) (rows a) e }
    where
    each-is : {X : Set} {m : Nat} (x : X) (i : Nat) (y : X) → at-place i (all-of {m = m} x) ≡ just y → y ≡ x
    each-is {m = zero}  x i y ()
    each-is {m = suc m} x i y = by (equal i m)
      where
      by : (b : Bool) → choose b (just x) (at-place i (all-of {m = m} x)) ≡ just y → y ≡ x
      by true  e = sym (just-same e)
      by false e = each-is {m = m} x i y e
    rows : (i : Nat) (r : Family Nothing n) → at-place i (blank {n}) ≡ just r → r ≡ all-of (nothing-in false [])
    rows i r = each-is {m = n} (all-of (nothing-in false [])) i r
    row : (a b : Nat) (c : Nothing) (r : Maybe (Family Nothing n)) → ((r′ : Family Nothing n) → r ≡ just r′ → r′ ≡ all-of (nothing-in false [])) → row-cell b r ≡ just c → True-cell a b c
    row a b c nothing  h ()
    row a b c (just r) h e = subst (True-cell a b) (sym (each-is {m = n} (nothing-in false []) b c (subst (λ r → at-place b r ≡ just c) (h r refl) e))) ((λ ()) , λ x ())

  -- A view from answers of which not all are right
  answers-true : (es : List Answer) → ((e : Answer) → e ∈ es → Backed es e) → True (from-answers {n} es)
  answers-true es h = add-all-true (kept-zeros es es) blank (kept-right es es h) blank-true
