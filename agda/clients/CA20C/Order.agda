{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20C, lists of assignments. The completions of one end after those of the other are
-- always a permutation of the table of all assignments. They are the same list if every
-- open draw takes the first open key of the word.
module CA20C.Order where

open import Kics.Base
open import Kics.Bag using (_≅_ ; iso ; to ; from ; from-to ; to-from ; id≅ ; _∘≅_ ; Σ≅ ; ×≅ ; each ; ∈-each ; sym ; trans ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Order using (each-++)
open import CA14C.Project using (size)
open import CA15C.Finite using (size-same) renaming (Once to No-repeats ; size to size′)
open import CA18D.Word
open import CA18D.Paths using (Consistent-unique ; fitting-once)
open import CA18D.Order using (walk ; walkC ; walk-fitting)
open import CA19B.Told using (solved)
open import CA19B.Plan
open import CA19B.Table using (follow ; completions ; unguarded ; how-many ; power)
open import CA20C.Ends
open import CA20C.Assign
open import CA20C.Partition

private variable
  A B : Set

-- All assignments, `false` first and the first key slowest
assignments : (m : Nat) → Keys m → Decisions → List (Bits m)
assignments m ws δ = solved m δ ws []

-- The same rows in the order of the search: a path-dependent enumeration
by-path : (m : Nat) → Keys m → Decisions → List (End A) → List (Bits m)
by-path m ws δ es = each es λ e → completions m ws δ (fst e)

private
  back : {X Y : Set} → X ≅ Y → Y ≅ X
  back h = iso (from h) (to h) (to-from h) (from-to h)

  listed : {xs ys : List A} {v : A} → xs ≡ ys → v ∈ xs ≅ v ∈ ys
  listed refl = id≅

  completion : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) → ρ ∈ solved m δ ws [] ≅ Consistent m δ ws ρ
  completion m ws δ ρ = listed (unguarded m δ ws) ∘≅ fitting-once m δ ws ρ

------------------------------------------------------------------------
-- 4. The permutation: a one-to-one correspondence of the positions of each row

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) (f : Nat) where

  permutation : (ρ : Bits m) → ρ ∈ by-path m ws δ (ends f δ t) ≅ ρ ∈ assignments m ws δ
  permutation ρ = ∈-each (ends f δ t) _ ∘≅ Σ≅ (λ e → ×≅ id≅ (completion m ws (follow δ (fst e)) ρ)) ∘≅ back (place m ws ρ f δ t h) ∘≅ back (completion m ws δ ρ)

  assignments-once : No-repeats (assignments m ws δ)
  assignments-once ρ p q = trans (sym (from-to c p)) (trans (cong (from c) (Consistent-unique m δ ws ρ _ _)) (from-to c q))
    where c = completion m ws δ ρ

  by-path-once : No-repeats (by-path m ws δ (ends f δ t))
  by-path-once ρ p q = trans (sym (from-to (permutation ρ) p)) (trans (cong (from (permutation ρ)) (assignments-once ρ _ _)) (from-to (permutation ρ) q))

  -- The number of all assignments is the sum over the ends, whatever way they end.
  private
    size-++ : (xs ys : List B) → size (xs ++ ys) ≡ size xs + size ys
    size-++ []       ys = refl
    size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

    plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
    plus refl refl = refl

  total : List (End A) → Nat
  total []       = 0
  total (e ∷ es) = power (need m (follow δ (fst e)) ws) + total es

  counted : total (ends f δ t) ≡ power (need m δ ws)
  counted = trans (sym (sized (ends f δ t))) (trans (trans (sizes _) (trans (size-same _ _ by-path-once assignments-once (λ ρ → to (permutation ρ)) (λ ρ → from (permutation ρ))) (sym (sizes _)))) (how-many m ws δ []))
    where
    -- Two copies of the same definition, in CA14C and in CA15C
    sizes : (xs : List B) → size xs ≡ size′ xs
    sizes []       = refl
    sizes (x ∷ xs) = cong suc (sizes xs)
    sized : (es : List (End A)) → size (by-path m ws δ es) ≡ total es
    sized []       = refl
    sized (e ∷ es) = trans (size-++ (completions m ws δ (fst e)) _) (plus (how-many m ws δ (fst e)) (sized es))

  -- With each row the way it ends. No condition on the order is needed.
  own-kind : Bits m → Kind A
  own-kind ρ = snd (fate (assigned m ws δ ρ) f δ t)

  labelled : each (ends f δ t) (λ e → map (_, snd e) (completions m ws δ (fst e))) ≡ map (λ ρ → ρ , own-kind ρ) (by-path m ws δ (ends f δ t))
  labelled = go (ends f δ t) λ _ q → q
    where
    map-++ : {C D : Set} (g : C → D) (xs ys : List C) → map g (xs ++ ys) ≡ map g xs ++ map g ys
    map-++ g []       ys = refl
    map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)
    two : {C : Set} {xs xs′ ys ys′ : List C} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
    two refl refl = refl
    next : {C : Set} {x y : C} {xs ys : List C} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    next refl refl = refl
    rows-of : (e : End A) → e ∈ ends f δ t → (ρs : List (Bits m)) → ((ρ : Bits m) → ρ ∈ ρs → Completes m ws δ (fst e) ρ) → map (_, snd e) ρs ≡ map (λ ρ → ρ , own-kind ρ) ρs
    rows-of e q []       c = refl
    rows-of e q (ρ ∷ ρs) c = next (cong (λ x → ρ , snd x) (own m ws ρ δ f δ t h e q (c ρ (inl refl)))) (rows-of e q ρs λ ω j → c ω (inr j))
    go : (es : List (End A)) → ((e : End A) → e ∈ es → e ∈ ends f δ t) → each es (λ e → map (_, snd e) (completions m ws δ (fst e))) ≡ map (λ ρ → ρ , own-kind ρ) (by-path m ws δ es)
    go []       i = refl
    go (e ∷ es) i = trans (two (rows-of e (i e (inl refl)) _ λ ρ → to (completion m ws (follow δ (fst e)) ρ)) (go es λ x q → i x (inr q))) (sym (map-++ _ (completions m ws δ (fst e)) _))

------------------------------------------------------------------------
-- 5. The same list

first-open  : (m : Nat) → Keys m → Decisions → Maybe ID
first-openC : Maybe Bool → (m : Nat) → ID → Keys m → Decisions → Maybe ID
first-open zero    _        δ = nothing
first-open (suc m) (i , is) δ = first-openC (decided i δ) m i is δ
first-openC (just _) m i is δ = first-open m is δ
first-openC nothing  m i is δ = just i

Ordered  : (m : Nat) → Keys m → Decisions → Tree A → Set
OrderedC : Maybe Bool → (m : Nat) → Keys m → Decisions → ID → Tree A → Tree A → Set
Ordered m ws δ (ret _)        = ⊤
Ordered m ws δ fail           = ⊤
Ordered m ws δ (choice i l r) = OrderedC (decided i δ) m ws δ i l r
OrderedC (just false) m ws δ i l r = Ordered m ws δ l
OrderedC (just true)  m ws δ i l r = Ordered m ws δ r
OrderedC nothing      m ws δ i l r = (first-open m ws δ ≡ just i) × (Ordered m ws ((i , false) ∷ δ) l × Ordered m ws ((i , true) ∷ δ) r)

private
  the : ID → Maybe ID → ID
  the j (just i) = i
  the j nothing  = j

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  newest : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
  newest i b δ with sameID i i | sameID-self i
  ... | true | _ = refl

  -- A decided key stays as it was, because the new one was open.
  kept : (i j : ID) (b c : Bool) (δ : Decisions) → decided i δ ≡ nothing → decided j δ ≡ just c → decided j ((i , b) ∷ δ) ≡ just c
  kept i j b c δ u v with sameID j i in q
  ... | false = v
  ... | true with trans (sym u) (trans (cong (λ k → decided k δ) (sym (sameID-sound j i q))) v)
  ...   | ()

  -- To decide the first open key divides the table in the middle.
  halves : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → decided i δ ≡ nothing → first-open m ws δ ≡ just i
         → walk m δ ws ≡ walk m ((i , false) ∷ δ) ws ++ walk m ((i , true) ∷ δ) ws
  halves zero    _        δ i u ()
  halves (suc m) (j , js) δ i u o = go (decided j δ) refl o
    where
    as : (b c : Bool) → decided j ((i , b) ∷ δ) ≡ just c → walk (suc m) ((i , b) ∷ δ) (j , js) ≡ map (c ,_) (walk m ((i , b) ∷ δ) js)
    as b c v = cong (λ x → walkC x m ((i , b) ∷ δ) j js) v
    go : (x : Maybe Bool) → decided j δ ≡ x → first-openC x m j js δ ≡ just i → walkC x m δ j js ≡ walk (suc m) ((i , false) ∷ δ) (j , js) ++ walk (suc m) ((i , true) ∷ δ) (j , js)
    go (just c) v o = trans (cong (map (c ,_)) (halves m js δ i u o)) (trans (map-++ (c ,_) (walk m ((i , false) ∷ δ) js) _)
      (sym (two (as false c (kept i j false c δ u v)) (as true c (kept i j true c δ u v)))))
    go nothing  v o = trans (cong (λ k → map (false ,_) (walk m ((k , false) ∷ δ) js) ++ map (true ,_) (walk m ((k , true) ∷ δ) js)) j≡i)
      (sym (two (as false false (at-j false)) (as true true (at-j true))))
      where
      j≡i : j ≡ i
      j≡i = cong (the j) o
      at-j : (b : Bool) → decided j ((i , b) ∷ δ) ≡ just b
      at-j b = trans (cong (λ k → decided k ((i , b) ∷ δ)) j≡i) (newest i b δ)

  walked : (m : Nat) → Keys m → Decisions → List (End A) → List (Bits m)
  walked m ws δ es = each es λ e → walk m (follow δ (fst e)) ws

  walked-step : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → walked m ws δ (map (step i b) es) ≡ walked m ws ((i , b) ∷ δ) es
  walked-step m ws δ i b []       = refl
  walked-step m ws δ i b (e ∷ es) = cong (walk m (follow ((i , b) ∷ δ) (fst e)) ws ++_) (walked-step m ws δ i b es)

  nil : (xs : List A) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

  walks  : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Ordered m ws δ t → walked m ws δ (ends f δ t) ≡ walk m δ ws
  walks m ws f δ (ret _)        o = nil _
  walks m ws f δ fail           o = nil _
  walks {A} m ws f δ (choice i l r) o = go (decided i δ) refl f o
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → OrderedC c m ws δ i l r → walked m ws δ (endsC c f δ i l r) ≡ walk m δ ws
    go (just false) u f       o           = walks m ws f δ l o
    go (just true)  u f       o           = walks m ws f δ r o
    go nothing      u zero    o           = nil _
    go nothing      u (suc f) (o , p , q) = trans (each-++ _ (map (step i false) (ends f _ l)) _) (trans
      (two (trans (walked-step m ws δ i false (ends f _ l)) (walks m ws f _ l p)) (trans (walked-step m ws δ i true (ends f _ r)) (walks m ws f _ r q)))
      (sym (halves m ws δ i u o)))

  each-same : {g h : A → List B} → ((a : A) → g a ≡ h a) → (as : List A) → each as g ≡ each as h
  each-same e []       = refl
  each-same e (a ∷ as) = two (e a) (each-same e as)

  as-walk : (m : Nat) (ws : Keys m) (δ : Decisions) → solved m δ ws [] ≡ walk m δ ws
  as-walk m ws δ = trans (unguarded m δ ws) (sym (walk-fitting m δ ws))

-- At every fuel, guards or not
literal : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Ordered m ws δ t → by-path m ws δ (ends f δ t) ≡ assignments m ws δ
literal m ws f δ t o = trans (each-same (λ e → as-walk m ws (follow δ (fst e))) (ends f δ t)) (trans (walks m ws f δ t o) (sym (as-walk m ws δ)))

-- An ordered tree is covered.
private
  named-first : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → first-open m ws δ ≡ just i → Named m ws i
  named-first zero    _        δ i ()
  named-first (suc m) (j , js) δ i o = go (decided j δ) o
    where
    go : (c : Maybe Bool) → first-openC c m j js δ ≡ just i → Named (suc m) (j , js) i
    go (just _) o = let x , e = named-first m js δ i o in inr x , e
    go nothing  o = inl tt , cong (the j) o

ordered-covers : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) → Ordered m ws δ t → Covers m ws δ t
ordered-covers m ws δ (ret _)        o = tt
ordered-covers m ws δ fail           o = tt
ordered-covers m ws δ (choice i l r) o = go (decided i δ) o
  where
  go : (c : Maybe Bool) → OrderedC c m ws δ i l r → CoversC c m ws δ i l r
  go (just false) o           = ordered-covers m ws δ l o
  go (just true)  o           = ordered-covers m ws δ r o
  go nothing      (o , p , q) = named-first m ws δ i o , ordered-covers m ws _ l p , ordered-covers m ws _ r q

------------------------------------------------------------------------
-- Plans that meet the condition for all keys, decisions and guards

private
  ordered-test : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (gs : Guards n) (ρ : Bits n) (v : A) → Ordered m ws δ (test n gs ρ (ret v))
  ordered-test m ws δ n []       ρ v = tt
  ordered-test {A} m ws δ n (g ∷ gs) ρ v = go (check n ρ g)
    where
    go : (b : Bool) → Ordered m ws δ (when b (test n gs ρ (ret v)))
    go true  = ordered-test m ws δ n gs ρ v
    go false = tt

  Grows : Decisions → Decisions → Set
  Grows δ ε = (j : ID) (c : Bool) → decided j δ ≡ just c → decided j ε ≡ just c

  ordered-draw : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (k : Bits n → Tree A)
               → ((ε : Decisions) → Grows δ ε → first-open m ws ε ≡ first-open n ks ε) → ((ε : Decisions) (ρ : Bits n) → Ordered m ws ε (k ρ)) → Ordered m ws δ (draw n ks k)
  ordered-draw m ws δ zero    _        k s o = o δ tt
  ordered-draw {A} m ws δ (suc n) (i , is) k s o = go (decided i δ) refl
    where
    sub : (b : Bool) → Tree A
    sub b = draw n is λ ρ → k (b , ρ)
    past : (ε : Decisions) (c : Bool) → decided i ε ≡ just c → first-open (suc n) (i , is) ε ≡ first-open n is ε
    past ε c u = cong (λ x → first-openC x n i is ε) u
    rest : (ε : Decisions) (b c : Bool) → decided i ε ≡ just c → Grows δ ε → Ordered m ws ε (sub b)
    rest ε b c u g = ordered-draw m ws ε n is (λ ρ → k (b , ρ)) (λ ζ h → trans (s ζ λ j d v → h j d (g j d v)) (past ζ c (h i c u))) λ ζ ρ → o ζ (b , ρ)
    go : (c : Maybe Bool) → decided i δ ≡ c → OrderedC c m ws δ i (sub false) (sub true)
    go (just false) u = rest δ false false u λ _ _ v → v
    go (just true)  u = rest δ true true u λ _ _ v → v
    go nothing      u = trans (s δ λ _ _ v → v) (cong (λ x → first-openC x n i is δ) u)
      , rest _ false false (newest i false δ) (λ j c → kept i j false c δ u) , rest _ true true (newest i true δ) (λ j c → kept i j true c δ u)

-- A fixed word, asked for in the order in which it is drawn
block-ordered : (n : Nat) (ks : Keys n) (δ : Decisions) (gs : Guards n) (g : Bits n → A) → Ordered n ks δ (tree (block n ks gs g))
block-ordered n ks δ gs g = ordered-draw n ks δ n ks _ (λ _ _ → refl) λ ε ρ → ordered-test n ks ε n gs ρ (g ρ)

-- The conditional draw, with any guards: CA19B's table was for none.
conditional-ordered : (x y : ID) (δ : Decisions) (gs : Guards 0) (v : A) (hs : Guards 1) (h : Bool → A) → Ordered 2 (x , y , tt) δ (tree (conditional x y gs v hs h))
conditional-ordered {A} x y δ gs v hs h = go (decided x δ) refl
  where
  ws = x , y , tt
  late : Tree A
  late = tree (block 1 (y , tt) hs λ ρ → h (fst ρ))
  ends-here : (ε : Decisions) → Ordered 2 ws ε (test 0 gs tt (ret v))
  ends-here ε = ordered-test 2 ws ε 0 gs tt v
  more-draws : (ε : Decisions) → decided x ε ≡ just true → Ordered 2 ws ε late
  more-draws ε u = ordered-draw 2 ws ε 1 (y , tt) (λ ρ → test 1 hs ρ (ret (h (fst ρ)))) (λ ζ g → cong (λ c → first-openC c 1 x (y , tt) ζ) (g x true u)) λ ζ ρ → ordered-test 2 ws ζ 1 hs ρ (h (fst ρ))
  go : (c : Maybe Bool) → decided x δ ≡ c → OrderedC c 2 ws δ x (test 0 gs tt (ret v)) late
  go (just false) u = ends-here δ
  go (just true)  u = more-draws δ u
  go nothing      u = cong (λ c → first-openC c 1 x (y , tt) δ) u , ends-here _ , more-draws _ (newest x true δ)
