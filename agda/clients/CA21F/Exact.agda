{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21F, the theorem: the rows path after path are literally the table of all
-- assignments exactly if every paid split takes the first open key. Nothing is asked of
-- the request, not even that it covers the tree: the equality itself implies what is needed.
module CA21F.Exact where

open import Kics.Base
open import Kics.Bag using (_≅_ ; id≅ ; _∘≅_ ; to ; from ; each ; ∈-++⁺ ; ∈-++ ; to-from ; Dec ; yes ; no ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided ; search ; status ; Exhausted)
open import CA14C.Program using (Keys ; Bits ; map ; look)
open import CA14C.Order using (each-++)
open import CA14C.Project using (size)
open import CA18D.Word using (Alias ; Consistent ; need ; sameID-self ; sameID-sound)
open import CA18D.Paths using (fitting-once ; added-in)
open import CA19B.Table using (completions ; unguarded ; how-many ; power)
open import CA20C.Ends using (End ; ends ; endsC ; step)
open import CA20C.Assign using (Named ; less ; more ; drawn-bit)
open import CA20C.Order using (assignments ; by-path ; assignments-once ; first-open ; first-openC ; Ordered ; OrderedC ; literal)
open import CA21F.Paid

private variable
  A B : Set

------------------------------------------------------------------------
-- Lists

private
  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  nil : (xs : List A) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

  first : A → List A → A
  first a []      = a
  first a (x ∷ _) = x

  rest : List A → List A
  rest []       = []
  rest (_ ∷ xs) = xs

  next : {x y : A} {xs ys : List A} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  next refl refl = refl

  Each : (A → Set) → List A → Set
  Each P xs = {x : _} → x ∈ xs → P x

  -- Where the members of the two parts have different labels, a list is cut in one way.
  one-cut : {P Q : A → Set} → ({x : A} → P x → Q x → ⊥) → (xs us : List A) {ys vs : List A}
          → Each P xs → Each Q ys → Each P us → Each Q vs → xs ++ ys ≡ us ++ vs → (xs ≡ us) × (ys ≡ vs)
  one-cut {P = P} {Q} no-both = go
    where
    go : (xs us : List _) {ys vs : List _} → Each P xs → Each Q ys → Each P us → Each Q vs → xs ++ ys ≡ us ++ vs → (xs ≡ us) × (ys ≡ vs)
    go []       []       a b c d e = refl , e
    go []       (u ∷ us) a b c d e = ⊥-elim (no-both (c (inl refl)) (b (subst (u ∈_) (sym e) (inl refl))))
    go (x ∷ xs) []       a b c d e = ⊥-elim (no-both (a (inl refl)) (d (subst (x ∈_) e (inl refl))))
    go (x ∷ xs) (u ∷ us) a b c d e = let p , q = go xs us (λ m → a (inr m)) b (λ m → c (inr m)) d (cong rest e) in next (cong (first x) e) p , q

  -- Of two first parts of the same list, one contains the other.
  nested : (xs us : List A) {ys vs : List A} → xs ++ ys ≡ us ++ vs → ({u : A} → u ∈ us → u ∈ xs) ⊎ ({x : A} → x ∈ xs → x ∈ us)
  nested []       us       e = inr λ ()
  nested (x ∷ xs) []       e = inl λ ()
  nested (x ∷ xs) (u ∷ us) e with nested xs us (cong rest e)
  ... | inl h = inl λ { (inl q) → inl (trans (cong (first x) e) q) ; (inr m) → inr (h m) }
  ... | inr h = inr λ { (inl q) → inl (trans (sym (cong (first x) e)) q) ; (inr m) → inr (h m) }

  some : (xs : List A) (n : Nat) → size xs ≡ suc n → Σ A (_∈ xs)
  some (x ∷ xs) n e = x , inl refl

  listed : {xs ys : List A} {v : A} → xs ≡ ys → v ∈ xs ≅ v ∈ ys
  listed refl = id≅

------------------------------------------------------------------------
-- The table holds the consistent rows, and there is one for any decisions

member : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) → ρ ∈ assignments m ws δ ≅ Consistent m δ ws ρ
member m ws δ ρ = listed (unguarded m δ ws) ∘≅ fitting-once m δ ws ρ

consistent-row : (m : Nat) (ws : Keys m) (δ : Decisions) → Σ (Bits m) (Consistent m δ ws)
consistent-row m ws δ = let n , e = positive (need m δ ws) ; ρ , i = some (assignments m ws δ) n (trans (how-many m ws δ []) e) in ρ , to (member m ws δ ρ) i
  where
  positive : (k : Nat) → Σ Nat λ n → power k ≡ suc n
  positive zero    = 0 , refl
  positive (suc k) = let n , e = positive k in n + power k , cong (_+ power k) e

------------------------------------------------------------------------
-- Keys

private
  the : ID → Maybe ID → ID
  the j (just i) = i
  the j nothing  = j

  is-first-open : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → first-open m ws δ ≡ just i → Named m ws i × (decided i δ ≡ nothing)
  is-first-open zero    _        δ i ()
  is-first-open (suc m) (j , js) δ i o = go (decided j δ) refl o
    where
    go : (c : Maybe Bool) → decided j δ ≡ c → first-openC c m j js δ ≡ just i → Named (suc m) (j , js) i × (decided i δ ≡ nothing)
    go (just _) u o = let (x , e) , v = is-first-open m js δ i o in (inr x , e) , v
    go nothing  u o = (inl tt , cong (the j) o) , subst (λ k → decided k δ ≡ nothing) (cong (the j) o) u

  some-open : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → Named m ws i → decided i δ ≡ nothing → first-open m ws δ ≡ nothing → ⊥
  some-open (suc m) (j , js) δ i n v o = go (decided j δ) refl n o
    where
    go : (c : Maybe Bool) → decided j δ ≡ c → Named (suc m) (j , js) i → first-openC c m j js δ ≡ nothing → ⊥
    go nothing  u n           ()
    go (just b) u (inr x , e) o = some-open m js δ i (x , e) v o
    go (just b) u (inl _ , e) o with trans (sym u) (trans (cong (λ k → decided k δ) e) v)
    ... | ()

  named? : (m : Nat) (ws : Keys m) (i : ID) → Dec (Named m ws i)
  named? zero    _        i = no λ ()
  named? (suc m) (j , js) i with sameID j i in q
  ... | true  = yes (inl tt , sameID-sound j i q)
  ... | false with named? m js i
  ...   | yes (x , e) = yes (inr x , e)
  ...   | no h        = no λ { (inl _ , e) → apart e ; (inr x , e) → h (x , e) }
    where
    apart : j ≡ i → ⊥
    apart e with trans (sym q) (trans (cong (λ k → sameID k i) e) (sameID-self i))
    ... | ()

  open-still : (i j : ID) (b : Bool) (δ : Decisions) → (i ≡ j → ⊥) → decided i δ ≡ nothing → decided i ((j , b) ∷ δ) ≡ nothing
  open-still i j b δ d u with sameID i j in q
  ... | true  = ⊥-elim (d (sameID-sound i j q))
  ... | false = u

  -- A key that the word doesn't name may get any bit.
  unnamed : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) (i : ID) (b : Bool) → (Named m ws i → ⊥) → Consistent m δ ws ρ → Consistent m ((i , b) ∷ δ) ws ρ
  unnamed m δ ws ρ i b h (p , a) = added-in m i b δ ws ρ (free m ws ρ h) p , a
    where
    free : (m : Nat) (ws : Keys m) (ρ : Bits m) → (Named m ws i → ⊥) → Alias m i b ws ρ
    free zero    _        _       h = tt
    free (suc m) (j , js) (c , ρ) h with sameID j i in q
    ... | true  = ⊥-elim (h (inl tt , sameID-sound j i q))
    ... | false = tt , free m js ρ λ { (x , e) → h (inr x , e) }

  -- One bit for the key, at least, agrees with the row.
  extended : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) (i : ID) → Consistent m δ ws ρ → Consistent m ((i , false) ∷ δ) ws ρ ⊎ Consistent m ((i , true) ∷ δ) ws ρ
  extended m δ ws ρ i c with named? m ws i
  ... | no h  = inl (unnamed m δ ws ρ i false h c)
  ... | yes n = go (look m ρ (fst n)) refl
    where
    go : (b : Bool) → look m ρ (fst n) ≡ b → _
    go false e = inl (more m δ ws ρ i false n e c)
    go true  e = inr (more m δ ws ρ i true n e c)

------------------------------------------------------------------------
-- The rows path after path, for any request: each of them is consistent, and each
-- consistent row is there at least once.

private
  by-path-step : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → by-path m ws δ (map (step i b) es) ≡ by-path m ws ((i , b) ∷ δ) es
  by-path-step m ws δ i b []       = refl
  by-path-step m ws δ i b (e ∷ es) = cong (completions m ws ((i , b) ∷ δ) (fst e) ++_) (by-path-step m ws δ i b es)

at-split : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
         → by-path m ws δ (endsC nothing (suc f) δ i l r) ≡ by-path m ws ((i , false) ∷ δ) (ends f ((i , false) ∷ δ) l) ++ by-path m ws ((i , true) ∷ δ) (ends f ((i , true) ∷ δ) r)
at-split m ws f δ i l r = trans (each-++ _ (map (step i false) (ends f _ l)) _) (two (by-path-step m ws δ i false (ends f _ l)) (by-path-step m ws δ i true (ends f _ r)))

sound : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) {ρ : Bits m} → ρ ∈ by-path m ws δ (ends f δ t) → Consistent m δ ws ρ
reached : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) {ρ : Bits m} → Consistent m δ ws ρ → ρ ∈ by-path m ws δ (ends f δ t)

private
  one-end : (m : Nat) (ws : Keys m) (δ : Decisions) {ρ : Bits m} → ρ ∈ (assignments m ws δ ++ []) → Consistent m δ ws ρ
  one-end m ws δ {ρ} i = to (member m ws δ ρ) (subst (ρ ∈_) (nil _) i)

  end-one : (m : Nat) (ws : Keys m) (δ : Decisions) {ρ : Bits m} → Consistent m δ ws ρ → ρ ∈ (assignments m ws δ ++ [])
  end-one m ws δ {ρ} c = subst (ρ ∈_) (sym (nil _)) (from (member m ws δ ρ) c)

sound m ws f δ (ret _)        i = one-end m ws δ i
sound m ws f δ fail           i = one-end m ws δ i
sound {A} m ws f δ (choice k l r) {ρ} i = go (decided k δ) refl f i
  where
  go : (c : Maybe Bool) → decided k δ ≡ c → (f : Nat) → ρ ∈ by-path m ws δ (endsC c f δ k l r) → Consistent m δ ws ρ
  go (just false) u f       i = sound m ws f δ l i
  go (just true)  u f       i = sound m ws f δ r i
  go nothing      u zero    i = one-end m ws δ i
  go nothing      u (suc f) i with ∈-++⁻ (by-path m ws ((k , false) ∷ δ) (ends f _ l)) (subst (ρ ∈_) (at-split m ws f δ k l r) i)
  ... | inl j = less m δ ws ρ k false u (sound m ws f _ l j)
  ... | inr j = less m δ ws ρ k true u (sound m ws f _ r j)

reached m ws f δ (ret _)        c = end-one m ws δ c
reached m ws f δ fail           c = end-one m ws δ c
reached {A} m ws f δ (choice k l r) {ρ} c = go (decided k δ) f
  where
  go : (d : Maybe Bool) (f : Nat) → ρ ∈ by-path m ws δ (endsC d f δ k l r)
  go (just false) f       = reached m ws f δ l c
  go (just true)  f       = reached m ws f δ r c
  go nothing      zero    = end-one m ws δ c
  go nothing      (suc f) = subst (ρ ∈_) (sym (at-split m ws f δ k l r)) (∈-++⁺ (by-path m ws ((k , false) ∷ δ) (ends f _ l)) (by (extended m δ ws ρ k c)))
    where
    by : Consistent m ((k , false) ∷ δ) ws ρ ⊎ Consistent m ((k , true) ∷ δ) ws ρ → _
    by (inl d) = inl (reached m ws f _ l d)
    by (inr d) = inr (reached m ws f _ r d)

------------------------------------------------------------------------
-- 1. Sufficient

-- Deciding the first open key cuts the table in the middle. This is CA20C's `literal` for
-- one draw above two failures.
halves : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → first-open m ws δ ≡ just i
       → assignments m ws ((i , false) ∷ δ) ++ assignments m ws ((i , true) ∷ δ) ≡ assignments m ws δ
halves m ws δ i o = go (decided i δ) (snd (is-first-open m ws δ i o)) (literal m ws 1 δ (choice {A = ⊤} i fail fail))
  where
  go : (c : Maybe Bool) → c ≡ nothing → (OrderedC c m ws δ i (fail {A = ⊤}) fail → by-path m ws δ (endsC c 1 δ i (fail {A = ⊤}) fail) ≡ assignments m ws δ)
     → assignments m ws ((i , false) ∷ δ) ++ assignments m ws ((i , true) ∷ δ) ≡ assignments m ws δ
  go nothing  u h = trans (cong (assignments m ws ((i , false) ∷ δ) ++_) (sym (nil _))) (h (o , tt , tt))
  go (just _) () h

sufficient : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Paid m ws f δ t → by-path m ws δ (ends f δ t) ≡ assignments m ws δ
sufficient m ws f δ (ret _)        p = nil _
sufficient m ws f δ fail           p = nil _
sufficient m ws f δ (choice i l r) p = go (decided i δ) f p
  where
  go : (c : Maybe Bool) (f : Nat) → PaidC c m ws f δ i l r → by-path m ws δ (endsC c f δ i l r) ≡ assignments m ws δ
  go (just false) f       p           = sufficient m ws f δ l p
  go (just true)  f       p           = sufficient m ws f δ r p
  go nothing      zero    p           = nil _
  go nothing      (suc f) (o , p , q) = trans (at-split m ws f δ i l r) (trans (two (sufficient m ws f _ l p) (sufficient m ws f _ r q)) (halves m ws δ i o))

------------------------------------------------------------------------
-- 2. Necessary

private
  false≢true : false ≡ true → ⊥
  false≢true ()

  No-repeats : List A → Set
  No-repeats xs = {x : _} (p q : x ∈ xs) → p ≡ q

  -- The same row on both sides of a cut is there twice.
  not-twice : (xs : List A) {ys : List A} {x : A} → No-repeats (xs ++ ys) → x ∈ xs → x ∈ ys → ⊥
  not-twice xs h p q with trans (sym (back p)) (trans (cong (∈-++⁻ xs) (h (∈-++⁺ xs (inl p)) (∈-++⁺ xs (inr q)))) (forth q))
    where
    back  = λ p → to-from (∈-++ xs) (inl p)
    forth = λ q → to-from (∈-++ xs) (inr q)
  ... | ()

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (i : ID) (u : decided i δ ≡ nothing) (l r : Tree A) where

  private
    L = by-path m ws ((i , false) ∷ δ) (ends f ((i , false) ∷ δ) l)
    R = by-path m ws ((i , true) ∷ δ) (ends f ((i , true) ∷ δ) r)

  -- The key is named: otherwise both sides would hold the same rows.
  named-split : L ++ R ≡ assignments m ws δ → Named m ws i
  named-split e with named? m ws i
  ... | yes n = n
  ... | no h  = let ρ , c = consistent-row m ws δ in
    ⊥-elim (not-twice L (subst No-repeats (sym e) (λ {ρ} → assignments-once m ws δ (fail {A = ⊤}) tt 0 ρ))
      (reached m ws f _ l (unnamed m δ ws ρ i false h c)) (reached m ws f _ r (unnamed m δ ws ρ i true h c)))

  -- The review's two rows. With j before i in the table, `i = 1, j = 0` comes before
  -- `i = 0, j = 1`. In the order of the paths it comes after it.
  inversion : (j : ID) → Named m ws i → first-open m ws δ ≡ just j → (i ≡ j → ⊥) → L ++ R ≡ assignments m ws δ → ⊥
  inversion j n o d e = by (nested L (assignments m ws ((j , false) ∷ δ)) (trans e (sym (halves m ws δ j o))))
    where
    v = snd (is-first-open m ws δ j o)
    k = fst (is-first-open m ws δ j o)
    late = consistent-row m ws ((i , true) ∷ (j , false) ∷ δ)
    early = consistent-row m ws ((j , true) ∷ (i , false) ∷ δ)
    by : ({ρ : Bits m} → ρ ∈ assignments m ws ((j , false) ∷ δ) → ρ ∈ L) ⊎ ({ρ : Bits m} → ρ ∈ L → ρ ∈ assignments m ws ((j , false) ∷ δ)) → ⊥
    by (inl h) = false≢true (trans
      (sym (drawn-bit m δ ws (fst late) i false (sound m ws f _ l (h (from (member m ws _ _) (less m ((j , false) ∷ δ) ws (fst late) i true (open-still i j false δ d u) (snd late))))) n))
      (drawn-bit m ((j , false) ∷ δ) ws (fst late) i true (snd late) n))
    by (inr h) = false≢true (trans
      (sym (drawn-bit m δ ws (fst early) j false (to (member m ws _ _) (h (reached m ws f _ l (less m ((i , false) ∷ δ) ws (fst early) j true (open-still j i false δ (λ q → d (sym q)) v) (snd early))))) k))
      (drawn-bit m ((i , false) ∷ δ) ws (fst early) j true (snd early) k))

  split-first : L ++ R ≡ assignments m ws δ → first-open m ws δ ≡ just i
  split-first e = go (first-open m ws δ) refl
    where
    n = named-split e
    go : (o : Maybe ID) → first-open m ws δ ≡ o → first-open m ws δ ≡ just i
    go nothing  q = ⊥-elim (some-open m ws δ i n u q)
    go (just j) q with sameID i j in s
    ... | true  = trans q (cong just (sym (sameID-sound i j s)))
    ... | false = ⊥-elim (inversion j n q (λ h → apart (trans (sym (trans (cong (sameID i) (sym h)) (sameID-self i))) s)) e)
      where
      apart : true ≡ false → ⊥
      apart ()

  split-sides : L ++ R ≡ assignments m ws δ → (L ≡ assignments m ws ((i , false) ∷ δ)) × (R ≡ assignments m ws ((i , true) ∷ δ))
  split-sides e = one-cut {P = λ ρ → look m ρ (fst n) ≡ false} {Q = λ ρ → look m ρ (fst n) ≡ true} (λ p q → false≢true (trans (sym p) q)) L _
    (λ {ρ} p → drawn-bit m δ ws ρ i false (sound m ws f _ l p) n) (λ {ρ} p → drawn-bit m δ ws ρ i true (sound m ws f _ r p) n)
    (λ {ρ} p → drawn-bit m δ ws ρ i false (to (member m ws _ ρ) p) n) (λ {ρ} p → drawn-bit m δ ws ρ i true (to (member m ws _ ρ) p) n)
    (trans e (sym (halves m ws δ i (split-first e))))
    where n = named-split e

necessary : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → by-path m ws δ (ends f δ t) ≡ assignments m ws δ → Paid m ws f δ t
necessary m ws f δ (ret _)        e = tt
necessary m ws f δ fail           e = tt
necessary m ws f δ (choice i l r) e = go (decided i δ) refl f e
  where
  go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → by-path m ws δ (endsC c f δ i l r) ≡ assignments m ws δ → PaidC c m ws f δ i l r
  go (just false) u f       e = necessary m ws f δ l e
  go (just true)  u f       e = necessary m ws f δ r e
  go nothing      u zero    e = tt
  go nothing      u (suc f) e = let h = trans (sym (at-split m ws f δ i l r)) e ; a , b = split-sides m ws f δ i u l r h in
    split-first m ws f δ i u l r h , necessary m ws f _ l a , necessary m ws f _ r b

------------------------------------------------------------------------
-- 3. So the equality is decided without either list, and `Ordered` is what it means at
-- every fuel.

literal? : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Dec (by-path m ws δ (ends f δ t) ≡ assignments m ws δ)
literal? m ws f δ t with paid? m ws f δ t
... | yes p = yes (sufficient m ws f δ t p)
... | no h  = no λ e → h (necessary m ws f δ t e)

always-ordered : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) → ((f : Nat) → by-path m ws δ (ends f δ t) ≡ assignments m ws δ) → Ordered m ws δ t
always-ordered m ws δ t h = paid-ordered m ws δ t λ f → necessary m ws f δ t (h f)

once-ordered : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Exhausted (status (search f δ t)) → by-path m ws δ (ends f δ t) ≡ assignments m ws δ → Ordered m ws δ t
once-ordered m ws f δ t x e = exhausted-ordered m ws f δ t x (necessary m ws f δ t e)

-- The rows agree at any smaller fuel, too.
less-fuel : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → by-path m ws δ (ends (suc f) δ t) ≡ assignments m ws δ → by-path m ws δ (ends f δ t) ≡ assignments m ws δ
less-fuel m ws f δ t e = sufficient m ws f δ t (paid-less m ws f δ t (necessary m ws (suc f) δ t e))
