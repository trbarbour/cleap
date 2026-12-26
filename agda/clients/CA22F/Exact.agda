{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22F, the theorems. The test on first and last rows says `true` exactly if the list of
-- all successful rows, path after path, is rising. If the request covers the tree, that is
-- exactly if the list is the table of assignments without the failed and halted rows.
module CA22F.Exact where

open import Kics.Base
open import Kics.Bag using (to ; from ; each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided)
open import CA14C.Program using (Keys ; Bits ; map ; select ; rows)
open import CA14C.Order using (each-++)
open import CA14C.Paths using (select-in)
open import CA18D.Word using (Alias ; Aliases ; Preset ; Presets ; Same ; Consistent ; sameID-sound)
open import CA18D.Paths using (fitting-once)
open import CA18D.Keyed using (Less ; All ; Rising ; rows-rise ; select-rise)
open import CA19B.Table using (completions ; unguarded)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; step ; ends ; endsC)
open import CA20C.Partition using (Covers)
open import CA20C.Order using (assignments ; by-path ; permutation ; labelled ; own-kind)
open import CA22F.Span

private variable
  A : Set

infix 3 _⇔_
_⇔_ : Set → Set → Set
P ⇔ Q = (P → Q) × (Q → P)

private
  true≢false : true ≡ false → ⊥
  true≢false ()

------------------------------------------------------------------------
-- The order

less-trans : (m : Nat) (ρ ω σ : Bits m) → Less m ρ ω → Less m ω σ → Less m ρ σ
less-trans (suc m) (a , ρ) (b , ω) (c , σ) (inl (p , q)) (inl (r , s)) = ⊥-elim (true≢false (trans (sym q) r))
less-trans (suc m) (a , ρ) (b , ω) (c , σ) (inl (p , q)) (inr (e , l)) = inl (p , trans (sym e) q)
less-trans (suc m) (a , ρ) (b , ω) (c , σ) (inr (e , l)) (inl (r , s)) = inl (trans e r , s)
less-trans (suc m) (a , ρ) (b , ω) (c , σ) (inr (e , l)) (inr (d , k)) = inr (trans e d , less-trans m ρ ω σ l k)

less-irrefl : (m : Nat) (ρ : Bits m) → Less m ρ ρ → ⊥
less-irrefl (suc m) (a , ρ) (inl (p , q)) = true≢false (trans (sym q) p)
less-irrefl (suc m) (a , ρ) (inr (_ , l)) = less-irrefl m ρ l

less?-sound : (m : Nat) (ρ ω : Bits m) → less? m ρ ω ≡ true → Less m ρ ω
less?-sound (suc m) (false , ρ) (true , ω)  e = inl (refl , refl)
less?-sound (suc m) (false , ρ) (false , ω) e = inr (refl , less?-sound m ρ ω e)
less?-sound (suc m) (true , ρ)  (true , ω)  e = inr (refl , less?-sound m ρ ω e)
less?-sound (suc m) (true , ρ)  (false , ω) ()

less?-complete : (m : Nat) (ρ ω : Bits m) → Less m ρ ω → less? m ρ ω ≡ true
less?-complete (suc m) (false , ρ) (true , ω)  l             = refl
less?-complete (suc m) (false , ρ) (false , ω) (inr (_ , l)) = less?-complete m ρ ω l
less?-complete (suc m) (false , ρ) (false , ω) (inl (_ , ()))
less?-complete (suc m) (true , ρ)  (true , ω)  (inr (_ , l)) = less?-complete m ρ ω l
less?-complete (suc m) (true , ρ)  (true , ω)  (inl (() , _))
less?-complete (suc m) (true , ρ)  (false , ω) (inl (() , _))
less?-complete (suc m) (true , ρ)  (false , ω) (inr (() , _))

------------------------------------------------------------------------
-- Rising lists

private
  all-in : {P : A → Set} (xs : List A) → All P xs → (x : A) → x ∈ xs → P x
  all-in {P = P} (y ∷ xs) (p , h) x (inl e) = subst P e p
  all-in (y ∷ xs) (p , h) x (inr q) = all-in xs h x q

  in-all : {P : A → Set} (xs : List A) → ((x : A) → x ∈ xs → P x) → All P xs
  in-all []       h = tt
  in-all (y ∷ xs) h = h y (inl refl) , in-all xs λ x q → h x (inr q)

rise-++ : (m : Nat) (xs ys : List (Bits m)) → Rising m xs → Rising m ys → ((x y : Bits m) → x ∈ xs → y ∈ ys → Less m x y) → Rising m (xs ++ ys)
rise-++ m []       ys p       q h = q
rise-++ m (x ∷ xs) ys (a , p) q h = in-all (xs ++ ys) (λ y i → by y (∈-++⁻ xs i)) , rise-++ m xs ys p q λ u v i j → h u v (inr i) j
  where
  by : (y : Bits m) → (y ∈ xs) ⊎ (y ∈ ys) → Less m x y
  by y (inl i) = all-in xs a y i
  by y (inr j) = h x y (inl refl) j

rise-left : (m : Nat) (xs ys : List (Bits m)) → Rising m (xs ++ ys) → Rising m xs
rise-left m []       ys r       = tt
rise-left m (x ∷ xs) ys (a , r) = in-all xs (λ y i → all-in (xs ++ ys) a y (∈-++ˡ xs i)) , rise-left m xs ys r

rise-right : (m : Nat) (xs ys : List (Bits m)) → Rising m (xs ++ ys) → Rising m ys
rise-right m []       ys r       = r
rise-right m (x ∷ xs) ys (a , r) = rise-right m xs ys r

rise-across : (m : Nat) (xs ys : List (Bits m)) → Rising m (xs ++ ys) → (x y : Bits m) → x ∈ xs → y ∈ ys → Less m x y
rise-across m (x ∷ xs) ys (a , r) u v (inl e) j = subst (λ w → Less m w v) e (all-in (xs ++ ys) a v (∈-++ʳ xs j))
rise-across m (x ∷ xs) ys (a , r) u v (inr i) j = rise-across m xs ys r u v i j

-- Two rising lists with the same members are one list.
rise-unique : (m : Nat) (xs ys : List (Bits m)) → Rising m xs → Rising m ys → ((x : Bits m) → x ∈ xs → x ∈ ys) → ((x : Bits m) → x ∈ ys → x ∈ xs) → xs ≡ ys
rise-unique m []       []       r s h k = refl
rise-unique m []       (y ∷ ys) r s h k = ⊥-elim (k y (inl refl))
rise-unique m (x ∷ xs) []       r s h k = ⊥-elim (h x (inl refl))
rise-unique m (x ∷ xs) (y ∷ ys) (a , r) (b , s) h k = next same (rise-unique m xs ys r s (λ u i → tail (h u (inr i)) λ e → less-irrefl m u (subst (λ w → Less m w u) (trans same e) (all-in xs a u i)))
                                                                                        (λ u i → tail (k u (inr i)) λ e → less-irrefl m u (subst (λ w → Less m w u) (trans (sym same) e) (all-in ys b u i))))
  where
  next : {x y : Bits m} {xs ys : List (Bits m)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  next refl refl = refl
  tail : {P Q : Set} → P ⊎ Q → (P → ⊥) → Q
  tail (inl p) h = ⊥-elim (h p)
  tail (inr q) h = q
  same : x ≡ y
  same = by (h x (inl refl)) (k y (inl refl))
    where
    by : (y ≡ x) ⊎ (x ∈ ys) → (x ≡ y) ⊎ (y ∈ xs) → x ≡ y
    by (inl e) _       = sym e
    by (inr i) (inl e) = e
    by (inr i) (inr j) = ⊥-elim (less-irrefl m x (less-trans m x y x (all-in xs a y j) (all-in ys b x i)))

------------------------------------------------------------------------
-- What a span says of a list of rows

First Last : (m : Nat) → Bits m → List (Bits m) → Set
First m a xs = (a ∈ xs) × ((x : Bits m) → x ∈ xs → (a ≡ x) ⊎ Less m a x)
Last  m z xs = (z ∈ xs) × ((x : Bits m) → x ∈ xs → (x ≡ z) ⊎ Less m x z)

Describes : (m : Nat) → Span m → List (Bits m) → Set
Describes m empty        xs = (x : Bits m) → x ∈ xs → ⊥
Describes m (rising a z) xs = Rising m xs × (First m a xs × Last m z xs)
Describes m inverted     xs = Rising m xs → ⊥

private
  none : (xs : List A) → ((x : A) → x ∈ xs → ⊥) → xs ≡ []
  none []       h = refl
  none (x ∷ xs) h = ⊥-elim (h x (inl refl))

  nil : (xs : List A) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

joined : (m : Nat) (s t : Span m) (xs ys : List (Bits m)) → Describes m s xs → Describes m t ys → Describes m (join s t) (xs ++ ys)
joined m empty        t            xs ys d e = subst (λ zs → Describes m t (zs ++ ys)) (sym (none xs d)) e
joined m inverted     t            xs ys d e = λ r → d (rise-left m xs ys r)
joined m (rising a z) empty        xs ys d e = subst (λ zs → Describes m (rising a z) (xs ++ zs)) (sym (none ys e)) (subst (Describes m (rising a z)) (sym (nil xs)) d)
joined m (rising a z) inverted     xs ys d e = λ r → e (rise-right m xs ys r)
joined m (rising a z) (rising b y) xs ys (p , (ai , ah) , (zi , zh)) (q , (bi , bh) , (yi , yh)) = go (less? m z b) refl
  where
  go : (c : Bool) → less? m z b ≡ c → Describes m (if-less c a y) (xs ++ ys)
  go false e = λ r → true≢false (trans (sym (less?-complete m z b (rise-across m xs ys r z b zi bi))) e)
  go true  e = rise-++ m xs ys p q across , (∈-++ˡ xs ai , λ x i → below x (∈-++⁻ xs i)) , (∈-++ʳ xs yi , λ x i → above x (∈-++⁻ xs i))
    where
    zb : Less m z b
    zb = less?-sound m z b e
    up-to : (u v w : Bits m) → (u ≡ v) ⊎ Less m u v → Less m v w → Less m u w
    up-to u v w (inl e) l = subst (λ k → Less m k w) (sym e) l
    up-to u v w (inr k) l = less-trans m u v w k l
    from-on : (u v w : Bits m) → Less m u v → (v ≡ w) ⊎ Less m v w → Less m u w
    from-on u v w l (inl e) = subst (Less m u) e l
    from-on u v w l (inr k) = less-trans m u v w l k
    across : (u v : Bits m) → u ∈ xs → v ∈ ys → Less m u v
    across u v i j = from-on u b v (up-to u z b (zh u i) zb) (bh v j)
    below : (x : Bits m) → (x ∈ xs) ⊎ (x ∈ ys) → (a ≡ x) ⊎ Less m a x
    below x (inl i) = ah x i
    below x (inr j) = inr (across a x ai j)
    above : (x : Bits m) → (x ∈ xs) ⊎ (x ∈ ys) → (x ≡ y) ⊎ Less m x y
    above x (inl i) = inr (across x y i yi)
    above x (inr j) = yh x j

------------------------------------------------------------------------
-- One block: its first and last row

private
  -- The bits that a rule gives to the keys agree with what is decided and with each other.
  edge-consistent : (d : Bool) (m : Nat) (ε : Decisions) (ws : Keys m) → Consistent m ε ws (edge d m ε ws)
  edge-consistent d m ε ws = bits m ws , same m ws
    where
    α : ID → Bool
    α i = or-else d (decided i ε)
    bits : (m : Nat) (ws : Keys m) → Presets m ε ws (edge d m ε ws)
    bits zero    _        = tt
    bits (suc m) (i , is) = here (decided i ε) , bits m is
      where
      here : (c : Maybe Bool) → Preset c (or-else d c)
      here nothing  = tt
      here (just b) = refl
    others : (m : Nat) (i : ID) (ws : Keys m) → Alias m i (α i) ws (edge d m ε ws)
    others zero    i _        = tt
    others (suc m) i (j , js) = here (sameID j i) refl , others m i js
      where
      here : (b : Bool) → sameID j i ≡ b → Same b (α i) (α j)
      here true  e = cong α (sym (sameID-sound j i e))
      here false e = tt
    same : (m : Nat) (ws : Keys m) → Aliases m ws (edge d m ε ws)
    same zero    _        = tt
    same (suc m) (i , is) = others m i is , same m is

  pair : {m : Nat} {a b : Bool} {ρ ω : Bits m} → a ≡ b → ρ ≡ ω → _≡_ {A = Bits (suc m)} (a , ρ) (b , ω)
  pair refl refl = refl

  edge-first : (m : Nat) (ε : Decisions) (ws : Keys m) (ρ : Bits m) → Presets m ε ws ρ → (edge false m ε ws ≡ ρ) ⊎ Less m (edge false m ε ws) ρ
  edge-first zero    ε _        _       p       = inl refl
  edge-first (suc m) ε (i , is) (b , ρ) (p , q) = go (decided i ε) b p (edge-first m ε is ρ q)
    where
    go : (c : Maybe Bool) (b : Bool) → Preset c b → (edge false m ε is ≡ ρ) ⊎ Less m (edge false m ε is) ρ
       → (_≡_ {A = Bits (suc m)} (or-else false c , edge false m ε is) (b , ρ)) ⊎ Less (suc m) (or-else false c , edge false m ε is) (b , ρ)
    go nothing  true  p _       = inr (inl (refl , refl))
    go nothing  false p (inl e) = inl (pair refl e)
    go nothing  false p (inr l) = inr (inr (refl , l))
    go (just c) b     p (inl e) = inl (pair p e)
    go (just c) b     p (inr l) = inr (inr (p , l))

  edge-last : (m : Nat) (ε : Decisions) (ws : Keys m) (ρ : Bits m) → Presets m ε ws ρ → (ρ ≡ edge true m ε ws) ⊎ Less m ρ (edge true m ε ws)
  edge-last zero    ε _        _       p       = inl refl
  edge-last (suc m) ε (i , is) (b , ρ) (p , q) = go (decided i ε) b p (edge-last m ε is ρ q)
    where
    go : (c : Maybe Bool) (b : Bool) → Preset c b → (ρ ≡ edge true m ε is) ⊎ Less m ρ (edge true m ε is)
       → (_≡_ {A = Bits (suc m)} (b , ρ) (or-else true c , edge true m ε is)) ⊎ Less (suc m) (b , ρ) (or-else true c , edge true m ε is)
    go nothing  false p _       = inr (inl (refl , refl))
    go nothing  true  p (inl e) = inl (pair refl e)
    go nothing  true  p (inr l) = inr (inr (refl , l))
    go (just c) b     p (inl e) = inl (pair (sym p) e)
    go (just c) b     p (inr l) = inr (inr (sym p , l))

block-edges : (m : Nat) (ws : Keys m) (ε : Decisions) → Describes m (rising (edge false m ε ws) (edge true m ε ws)) (completions m ws ε [])
block-edges m ws ε = subst (Describes m (rising (edge false m ε ws) (edge true m ε ws))) (sym (unguarded m ε ws))
  ( select-rise m _ (rows m) (rows-rise m)
  , (from (fitting-once m ε ws _) (edge-consistent false m ε ws) , λ x i → edge-first m ε ws x (fst (to (fitting-once m ε ws x) i)))
  , (from (fitting-once m ε ws _) (edge-consistent true m ε ws) , λ x i → edge-last m ε ws x (fst (to (fitting-once m ε ws x) i))))

------------------------------------------------------------------------
-- 1. The successful rows, path after path. No coverage is assumed.

won-rows : (m : Nat) → Keys m → Decisions → End A → List (Bits m)
won-rows m ws δ (r , won _)  = completions m ws δ r
won-rows m ws δ (r , lost)   = []
won-rows m ws δ (r , halted) = []

successful : (m : Nat) → Keys m → Decisions → List (End A) → List (Bits m)
successful m ws δ es = each es (won-rows m ws δ)

private
  under : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → successful m ws δ (map (step i b) es) ≡ successful m ws ((i , b) ∷ δ) es
  under m ws δ i b []                  = refl
  under m ws δ i b ((r , won _) ∷ es)  = cong (completions m ws ((i , b) ∷ δ) r ++_) (under m ws δ i b es)
  under m ws δ i b ((r , lost) ∷ es)   = under m ws δ i b es
  under m ws δ i b ((r , halted) ∷ es) = under m ws δ i b es

  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

span-right : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Describes m (span m ws f δ t) (successful m ws δ (ends f δ t))
span-right m ws f δ (ret v)        = subst (Describes m (rising (edge false m δ ws) (edge true m δ ws))) (sym (nil (completions m ws δ []))) (block-edges m ws δ)
span-right m ws f δ fail           = λ _ ()
span-right {A} m ws f δ (choice i l r) = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → Describes m (spanC c m ws f δ i l r) (successful m ws δ (endsC c f δ i l r))
  go (just false) f       = span-right m ws f δ l
  go (just true)  f       = span-right m ws f δ r
  go nothing      zero    = λ _ ()
  go nothing      (suc f) = subst (Describes m (join (span m ws f _ l) (span m ws f _ r)))
    (sym (trans (each-++ (won-rows m ws δ) (map (step i false) (ends f _ l)) _) (two (under m ws δ i false (ends f _ l)) (under m ws δ i true (ends f _ r)))))
    (joined m (span m ws f _ l) (span m ws f _ r) _ _ (span-right m ws f _ l) (span-right m ws f _ r))

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) where

  private
    S = successful m ws δ (ends f δ t)

    read : (s : Span m) (xs : List (Bits m)) → Describes m s xs → (in-order s ≡ true) ⇔ Rising m xs
    read empty        xs d = (λ _ → subst (Rising m) (sym (none xs d)) tt) , λ _ → refl
    read (rising a z) xs d = (λ _ → fst d) , λ _ → refl
    read inverted     xs d = (λ ()) , λ r → ⊥-elim (d r)

  exact : (ordered? m ws f δ t ≡ true) ⇔ Rising m S
  exact = read (span m ws f δ t) S (span-right m ws f δ t)

  ----------------------------------------------------------------------
  -- 2. Under coverage: the list is the table without its failed and halted rows.

  module _ (h : Covers m ws δ t) where

    private
      wins : Kind A → Bool
      wins (won _) = true
      wins lost    = false
      wins halted  = false

    -- The fate of one row. No other path is looked at.
    succeeds : Bits m → Bool
    succeeds ρ = wins (own-kind m ws δ t h f ρ)

    -- The table comes in rising order, and `succeeds` keeps some of it.
    in-table : List (Bits m)
    in-table = select succeeds (assignments m ws δ)

    subsequence : S ≡ select succeeds (by-path m ws δ (ends f δ t))
    subsequence = trans (kept (ends f δ t)) (trans (cong (λ xs → map fst (select (λ x → wins (snd x)) xs)) (labelled m ws δ t h f)) (picked (by-path m ws δ (ends f δ t))))
      where
      K = own-kind m ws δ t h f
      select-++ : {B : Set} (p : B → Bool) (xs ys : List B) → select p (xs ++ ys) ≡ select p xs ++ select p ys
      select-++ p []       ys = refl
      select-++ p (x ∷ xs) ys with p x
      ... | true  = cong (x ∷_) (select-++ p xs ys)
      ... | false = select-++ p xs ys
      map-++ : {B C : Set} (g : B → C) (xs ys : List B) → map g (xs ++ ys) ≡ map g xs ++ map g ys
      map-++ g []       ys = refl
      map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)
      all : (v : A) (ρs : List (Bits m)) → ρs ≡ map fst (select (λ x → wins (snd x)) (map (_, won v) ρs))
      all v []       = refl
      all v (ρ ∷ ρs) = cong (ρ ∷_) (all v ρs)
      no-row : (k : Kind A) → wins k ≡ false → (ρs : List (Bits m)) → [] ≡ map fst (select (λ x → wins (snd x)) (map (_, k) ρs))
      no-row k e []       = refl
      no-row k e (ρ ∷ ρs) rewrite e = no-row k e ρs
      label : End A → List (Bits m × Kind A)
      label e = map (_, snd e) (completions m ws δ (fst e))
      one : (e : End A) → won-rows m ws δ e ≡ map fst (select (λ x → wins (snd x)) (label e))
      one (r , won v)  = all v (completions m ws δ r)
      one (r , lost)   = no-row lost refl (completions m ws δ r)
      one (r , halted) = no-row halted refl (completions m ws δ r)
      kept : (es : List (End A)) → successful m ws δ es ≡ map fst (select (λ x → wins (snd x)) (each es label))
      kept []       = refl
      kept (e ∷ es) = trans (two (one e) (kept es)) (sym (trans (cong (map fst) (select-++ _ (label e) _)) (map-++ fst (select _ (label e)) _)))
      picked : (ρs : List (Bits m)) → map fst (select (λ x → wins (snd x)) (map (λ ρ → ρ , K ρ) ρs)) ≡ select succeeds ρs
      picked []       = refl
      picked (ρ ∷ ρs) with wins (K ρ)
      ... | true  = cong (ρ ∷_) (picked ρs)
      ... | false = picked ρs

    private
      table-rises : Rising m in-table
      table-rises = select-rise m succeeds _ (subst (Rising m) (sym (unguarded m δ ws)) (select-rise m _ (rows m) (rows-rise m)))

      there : (ρ : Bits m) → ρ ∈ S → ρ ∈ in-table
      there ρ i = let j , k = to (select-in succeeds _ ρ) (subst (ρ ∈_) subsequence i) in from (select-in succeeds _ ρ) (to (permutation m ws δ t h f ρ) j , k)

      back : (ρ : Bits m) → ρ ∈ in-table → ρ ∈ S
      back ρ i = let j , k = to (select-in succeeds _ ρ) i in subst (ρ ∈_) (sym subsequence) (from (select-in succeeds _ ρ) (from (permutation m ws δ t h f ρ) j , k))

    literal : (ordered? m ws f δ t ≡ true) ⇔ (S ≡ in-table)
    literal = (λ e → rise-unique m S in-table (fst exact e) table-rises there back) , λ e → snd exact (subst (Rising m) (sym e) table-rises)
