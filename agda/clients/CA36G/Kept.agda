{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36G: THE SPARSE AGENDA IS CA35G's AGENDA WITHOUT THE FREE TRIPLES: the same items with the same uses in the same order. Both tables
-- are compared place by place, for the triples that are kept (section 3), and then both ways to read them off (section 4).
module CA36G.Kept where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; everyone ; same)
open import CA30E.Plan using (Plan)
open import CA33G.Sum using (map)
open import CA34G.Forests using (Table ; first ; rest)
open import CA35G.Exact using (Before ; Rising ; in-order-now ; Every ; Once ; Proper ; ONLY-ONCE ; every-three)
open import CA35G.Refining
open import CA36G.Sparse

private variable
  j m n : Nat

------------------------------------------------------------------------
-- 1. Names that are the same

same-three : Three n → Three n → Bool
same-three (three-of a b c) (three-of d e f) = same a d && (same b e && same c f)

private
  same-means : (a b : Var n) → same a b ≡ true → a ≡ b
  same-means {n = suc n} (inl _) (inl _) e = refl
  same-means {n = suc n} (inl _) (inr _) ()
  same-means {n = suc n} (inr _) (inl _) ()
  same-means {n = suc n} (inr a) (inr b) e = cong inr (same-means a b e)

  and-means : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  and-means true  b e = refl , e
  and-means false b ()

  three-is : {a b c d e f : Var n} → a ≡ d → b ≡ e → c ≡ f → three-of a b c ≡ three-of d e f
  three-is refl refl refl = refl

  same-three-means : (w x : Three n) → same-three w x ≡ true → w ≡ x
  same-three-means (three-of a b c) (three-of d e f) h = let p , q = and-means (same a d) _ h ; r , s = and-means (same b e) _ q in three-is (same-means a d p) (same-means b e r) (same-means c f s)

  different : {A : Set} → true ≡ false → A
  different ()

------------------------------------------------------------------------
-- 2. What stands at a place after a change, in CA35G's table and in the chains

module _ (f : List Nat → List Nat) where

  dense-one : (y x : Var n) (xs : Family (List Nat) n) → at (at-one f y xs) x ≡ if-so (same y x) (f (at xs x)) (at xs x)
  dense-one {n = suc n} (inl _) (inl _) xs       = refl
  dense-one {n = suc n} (inl _) (inr _) xs       = refl
  dense-one {n = suc n} (inr _) (inl _) xs       = refl
  dense-one {n = suc n} (inr y) (inr x) (xs , _) = dense-one y x xs

  dense-two : (y z a b : Var n) → Before y z → Before a b → (D : Duo (List Nat) n) → look-two a b (at-two f y z D) ≡ if-so (same y a && same z b) (f (look-two a b D)) (look-two a b D)
  dense-two {n = suc n} (inl _) z       (inl _) b       p q (D , xs) = dense-one z b xs
  dense-two {n = suc n} (inl _) z       (inr _) (inr _) p q D        = refl
  dense-two {n = suc n} (inr _) (inr _) (inl _) b       p q D        = refl
  dense-two {n = suc n} (inr y) (inr z) (inr a) (inr b) p q (D , _)  = dense-two y z a b p q D
  dense-two {n = suc n} (inr _) (inl _) _       _       () q D
  dense-two {n = suc n} (inl _) z       (inr _) (inl _) p () D
  dense-two {n = suc n} (inr _) (inr _) (inr _) (inl _) p () D

  dense-three : (w x : Three n) → Rising w → Rising x → (T : Tri (List Nat) n) → look x (at-three f (a w) (b w) (c w) T) ≡ if-so (same-three w x) (f (look x T)) (look x T)
  dense-three {n = suc n} (three-of (inl _) y z)             (three-of (inl _) a b)             (_ , p) (_ , q) (T , D) = dense-two y z a b p q D
  dense-three {n = suc n} (three-of (inl _) y z)             (three-of (inr _) (inr _) (inr _)) p       q       T       = refl
  dense-three {n = suc n} (three-of (inr _) (inr _) (inr _)) (three-of (inl _) _ _)             p       q       T       = refl
  dense-three {n = suc n} (three-of (inr x) (inr y) (inr z)) (three-of (inr a) (inr b) (inr c)) p       q       (T , _) = dense-three (three-of x y z) (three-of a b c) p q T
  dense-three {n = suc n} (three-of (inr _) (inl _) _)       _                                  (() , _) _      _
  dense-three {n = suc n} (three-of (inr _) (inr _) (inl _)) _                                  (_ , ()) _      _
  dense-three {n = suc n} (three-of (inl _) _ _)             (three-of (inr _) (inl _) _)       _       (() , _) _
  dense-three {n = suc n} (three-of (inl _) _ _)             (three-of (inr _) (inr _) (inl _)) _       (_ , ()) _
  dense-three {n = suc n} (three-of (inr _) (inr _) (inr _)) (three-of (inr _) (inl _) _)       _       (() , _) _
  dense-three {n = suc n} (three-of (inr _) (inr _) (inr _)) (three-of (inr _) (inr _) (inl _)) _       (_ , ()) _

  each-one : (x : Var n) (xs : Family (List Nat) n) → at (each f xs) x ≡ f (at xs x)
  each-one {n = suc n} (inl _) xs       = refl
  each-one {n = suc n} (inr x) (xs , _) = each-one x xs

  each-two : (a b : Var n) → Before a b → (D : Duo (List Nat) n) → look-two a b (duo-each f D) ≡ f (look-two a b D)
  each-two {n = suc n} (inl _) b       p (D , xs) = each-one b xs
  each-two {n = suc n} (inr a) (inr b) p (D , _)  = each-two a b p D
  each-two {n = suc n} (inr _) (inl _) () D

  each-three : (x : Three n) → Rising x → (T : Tri (List Nat) n) → look x (tri-each f T) ≡ f (look x T)
  each-three {n = suc n} (three-of (inl _) b c)             (_ , p) (T , D) = each-two b c p D
  each-three {n = suc n} (three-of (inr a) (inr b) (inr c)) p       (T , _) = each-three (three-of a b c) p T
  each-three {n = suc n} (three-of (inr _) (inl _) _)       (() , _) _
  each-three {n = suc n} (three-of (inr _) (inr _) (inl _)) (_ , ()) _

-- CA35G's table at the start
private
  none-one : (n : Nat) {A : Set} (xs : Family A n) (x : Var n) → at (each {Y = List Nat} (λ _ → []) xs) x ≡ []
  none-one (suc n) xs       (inl _) = refl
  none-one (suc n) (xs , _) (inr x) = none-one n xs x

  none-two : (n : Nat) (a b : Var n) → Before a b → look-two a b (duo-all n []) ≡ []
  none-two (suc n) (inl _) b       p = none-one (suc n) (everyone (suc n)) b
  none-two (suc n) (inr a) (inr b) p = none-two n a b p
  none-two (suc n) (inr _) (inl _) ()

  none-three : (n : Nat) (x : Three n) → Rising x → look x (tri-all n []) ≡ []
  none-three (suc n) (three-of (inl _) b c)             (_ , p) = none-two (suc n) b c p
  none-three (suc n) (three-of (inr a) (inr b) (inr c)) p       = none-three n (three-of a b c) p
  none-three (suc n) (three-of (inr _) (inl _) _)       (() , _)
  none-three (suc n) (three-of (inr _) (inr _) (inl _)) (_ , ())

-- An empty chain
private
  end-one : (x : Var n) → found-one x end ≡ []
  end-one {n = suc n} x = refl

  end-two : (a b : Var n) → found-two a b end ≡ []
  end-two {n = suc n} a b = refl

  end-three : (a b c : Var n) → found-three a b c end ≡ []
  end-three {n = suc n} a b c = refl

module _ (f : List Nat → List Nat) where
  private
    -- At a place where nothing was
    from-end : {us vs : List Nat} (d : Bool) → vs ≡ [] → us ≡ if-so d (f vs) vs → us ≡ if-so d (f []) []
    from-end d refl e = e

  chain-one : (y x : Var n) (xs : Ones) → found-one x (put-one f y xs) ≡ if-so (same y x) (f (found-one x xs)) (found-one x xs)
  chain-one {n = suc n} (inl _) (inl _) end         = refl
  chain-one {n = suc n} (inl _) (inl _) (past _)    = refl
  chain-one {n = suc n} (inl _) (inl _) (here _ _)  = refl
  chain-one {n = suc n} (inl _) (inr x) end         = end-one x
  chain-one {n = suc n} (inl _) (inr x) (past _)    = refl
  chain-one {n = suc n} (inl _) (inr x) (here _ _)  = refl
  chain-one {n = suc n} (inr _) (inl _) end         = refl
  chain-one {n = suc n} (inr _) (inl _) (past _)    = refl
  chain-one {n = suc n} (inr _) (inl _) (here _ _)  = refl
  chain-one {n = suc n} (inr y) (inr x) end         = from-end (same y x) (end-one x) (chain-one y x end)
  chain-one {n = suc n} (inr y) (inr x) (past xs)   = chain-one y x xs
  chain-one {n = suc n} (inr y) (inr x) (here _ xs) = chain-one y x xs

  chain-two : (y z a b : Var n) → Before y z → Before a b → (D : Twos) → found-two a b (put-two f y z D) ≡ if-so (same y a && same z b) (f (found-two a b D)) (found-two a b D)
  chain-two {n = suc n} (inl _) z       (inl _) b       p q end         = from-end (same z b) (end-one b) (chain-one z b end)
  chain-two {n = suc n} (inl _) z       (inl _) b       p q (past _)    = from-end (same z b) (end-one b) (chain-one z b end)
  chain-two {n = suc n} (inl _) z       (inl _) b       p q (here xs _) = chain-one z b xs
  chain-two {n = suc n} (inl _) z       (inr a) (inr b) p q end         = end-two a b
  chain-two {n = suc n} (inl _) z       (inr _) (inr _) p q (past _)    = refl
  chain-two {n = suc n} (inl _) z       (inr _) (inr _) p q (here _ _)  = refl
  chain-two {n = suc n} (inr _) (inr _) (inl _) b       p q end         = refl
  chain-two {n = suc n} (inr _) (inr _) (inl _) b       p q (past _)    = refl
  chain-two {n = suc n} (inr _) (inr _) (inl _) b       p q (here _ _)  = refl
  chain-two {n = suc n} (inr y) (inr z) (inr a) (inr b) p q end         = from-end (same y a && same z b) (end-two a b) (chain-two y z a b p q end)
  chain-two {n = suc n} (inr y) (inr z) (inr a) (inr b) p q (past D)    = chain-two y z a b p q D
  chain-two {n = suc n} (inr y) (inr z) (inr a) (inr b) p q (here _ D)  = chain-two y z a b p q D
  chain-two {n = suc n} (inr _) (inl _) _       _       () q D
  chain-two {n = suc n} (inl _) z       (inr _) (inl _) p () D
  chain-two {n = suc n} (inr _) (inr _) (inr _) (inl _) p () D

  chain-three : (w x : Three n) → Rising w → Rising x → (T : Threes) → found x (put f w T) ≡ if-so (same-three w x) (f (found x T)) (found x T)
  chain-three {n = suc n} (three-of (inl _) y z)             (three-of (inl _) a b)             (_ , p) (_ , q) end        = from-end (same y a && same z b) (end-two a b) (chain-two y z a b p q end)
  chain-three {n = suc n} (three-of (inl _) y z)             (three-of (inl _) a b)             (_ , p) (_ , q) (past _)   = from-end (same y a && same z b) (end-two a b) (chain-two y z a b p q end)
  chain-three {n = suc n} (three-of (inl _) y z)             (three-of (inl _) a b)             (_ , p) (_ , q) (here D _) = chain-two y z a b p q D
  chain-three {n = suc n} (three-of (inl _) y z)             (three-of (inr a) (inr b) (inr c)) p       q       end        = end-three a b c
  chain-three {n = suc n} (three-of (inl _) y z)             (three-of (inr _) (inr _) (inr _)) p       q       (past _)   = refl
  chain-three {n = suc n} (three-of (inl _) y z)             (three-of (inr _) (inr _) (inr _)) p       q       (here _ _) = refl
  chain-three {n = suc n} (three-of (inr _) (inr _) (inr _)) (three-of (inl _) _ _)             p       q       end        = refl
  chain-three {n = suc n} (three-of (inr _) (inr _) (inr _)) (three-of (inl _) _ _)             p       q       (past _)   = refl
  chain-three {n = suc n} (three-of (inr _) (inr _) (inr _)) (three-of (inl _) _ _)             p       q       (here _ _) = refl
  chain-three {n = suc n} (three-of (inr x) (inr y) (inr z)) (three-of (inr a) (inr b) (inr c)) p       q       end        =
    from-end (same-three (three-of x y z) (three-of a b c)) (end-three a b c) (chain-three (three-of x y z) (three-of a b c) p q end)
  chain-three {n = suc n} (three-of (inr x) (inr y) (inr z)) (three-of (inr a) (inr b) (inr c)) p       q       (past T)   = chain-three (three-of x y z) (three-of a b c) p q T
  chain-three {n = suc n} (three-of (inr x) (inr y) (inr z)) (three-of (inr a) (inr b) (inr c)) p       q       (here _ T) = chain-three (three-of x y z) (three-of a b c) p q T
  chain-three {n = suc n} (three-of (inr _) (inl _) _)       _                                  (() , _) _      _
  chain-three {n = suc n} (three-of (inr _) (inr _) (inl _)) _                                  (_ , ()) _      _
  chain-three {n = suc n} (three-of (inl _) _ _)             (three-of (inr _) (inl _) _)       _       (() , _) _
  chain-three {n = suc n} (three-of (inl _) _ _)             (three-of (inr _) (inr _) (inl _)) _       (_ , ()) _
  chain-three {n = suc n} (three-of (inr _) (inr _) (inr _)) (three-of (inr _) (inl _) _)       _       (() , _) _
  chain-three {n = suc n} (three-of (inr _) (inr _) (inr _)) (three-of (inr _) (inr _) (inl _)) _       (_ , ()) _

------------------------------------------------------------------------
-- 3. THE SAME USES. CA35G puts a 0 in front of all uses for each forest that comes before. Here a use is noted at the number of its
-- forest. So the uses are those of CA35G behind as many zeros as forests come before.

shifted : Nat → List Nat → List Nat
shifted zero    us = us
shifted (suc k) us = skipped (shifted k us)

private
  shifted-none : (k : Nat) → shifted k [] ≡ []
  shifted-none zero    = refl
  shifted-none (suc k) = cong skipped (shifted-none k)

  one-further : (k : Nat) (us : List Nat) → shifted (suc k) us ≡ shifted k (skipped us)
  one-further zero    us = refl
  one-further (suc k) us = cong skipped (one-further k us)

  -- A 0 can go in front of a list that isn't empty, or after a use was noted.
  bump-skipped : (k : Nat) (us : List Nat) → bump (suc k) (skipped us) ≡ skipped (bump k us)
  bump-skipped zero    []       = refl
  bump-skipped (suc k) []       = refl
  bump-skipped zero    (_ ∷ us) = refl
  bump-skipped (suc k) (_ ∷ us) = refl

  bump-shifted : (k : Nat) (us : List Nat) → bump k (shifted k us) ≡ shifted k (once-more us)
  bump-shifted zero    us = refl
  bump-shifted (suc k) us = trans (bump-skipped k (shifted k us)) (cong skipped (bump-shifted k us))

  if-both : {x y u v : List Nat} (d : Bool) → x ≡ u → y ≡ v → if-so d x y ≡ if-so d u v
  if-both true  p q = p
  if-both false p q = q

  shifted-if : (k : Nat) (d : Bool) (us vs : List Nat) → if-so d (shifted k us) (shifted k vs) ≡ shifted k (if-so d us vs)
  shifted-if k true  us vs = refl
  shifted-if k false us vs = refl

module _ (t : Table (List Nat) n) where

  -- The chains have what the table has, for each triple that is kept.
  Agrees : Nat → Tri (List Nat) n → Threes → Set
  Agrees k T S = (x : Three n) → Rising x → worth t x ≡ true → found x S ≡ shifted k (look x T)

  private
    -- One that is free is another one than each that is kept.
    others : (w x : Three n) → worth t w ≡ false → worth t x ≡ true → same-three w x ≡ false
    others w x p q = by (same-three w x) refl
      where
      by : (d : Bool) → same-three w x ≡ d → d ≡ false
      by false e = refl
      by true  e = different (trans (sym q) (trans (cong (worth t) (sym (same-three-means w x e))) p))

    if-false : {x y : List Nat} (d : Bool) → d ≡ false → if-so d x y ≡ y
    if-false .false refl = refl

    -- CA35G's change at one place, and the same here if the triple is kept
    after-one : (k l : Nat) (f g : List Nat → List Nat) → ((us : List Nat) → g (shifted k us) ≡ shifted k (f us)) → (T : Tri (List Nat) n) (S : Threes) → Agrees k T S
              → (w : Three n) → Rising w → Agrees k (at-three f (a w) (b w) (c w) T) (put g w S)
    after-one k l f g h T S A w r x q e = trans (chain-three g w x r q S) (trans (if-both (same-three w x) (trans (cong g (A x q e)) (h (look x T))) (A x q e))
      (trans (shifted-if k (same-three w x) (f (look x T)) (look x T)) (cong (shifted k) (sym (dense-three f w x r q T)))))

    without-one : (k : Nat) (f : List Nat → List Nat) (T : Tri (List Nat) n) (S : Threes) → Agrees k T S → (w : Three n) → Rising w → worth t w ≡ false → Agrees k (at-three f (a w) (b w) (c w) T) S
    without-one k f T S A w r p x q e = trans (A x q e) (cong (shifted k) (sym (trans (dense-three f w x r q T) (if-false (same-three w x) (others w x p e)))))

    noted : (k : Nat) (ws : List (Three n)) (T : Tri (List Nat) n) (S : Threes) → Agrees k T S → Agrees k (mark-all ws T) (note k (wanted t ws) S)
    noted k []       T S A = A
    noted k (w ∷ ws) T S A with worth t (sorted w) in e
    ... | true  = after-one k k once-more (bump k) (bump-shifted k) (mark-all ws T) (note k (wanted t ws) S) (noted k ws T S A) (sorted w) (in-order-now w)
    ... | false = without-one k once-more (mark-all ws T) (note k (wanted t ws) S) (noted k ws T S A) (sorted w) (in-order-now w) e

  marks-agree : (k : Nat) (Ps : List (Plan 0 n)) → Agrees k (marks Ps) (notes k (map (λ P → wanted t (asked-by P)) Ps))
  marks-agree k []       x@(three-of a b c) r e = trans (end-three a b c) (sym (trans (cong (shifted k) (none-three _ x r)) (shifted-none k)))
  marks-agree k (P ∷ Ps) = noted k (asked-by P) (tri-each skipped (marks Ps)) (notes (suc k) (map (λ P → wanted t (asked-by P)) Ps)) λ x r e →
    trans (marks-agree (suc k) Ps x r e) (trans (one-further k (look x (marks Ps))) (cong (shifted k) (sym (each-three skipped x r (marks Ps)))))

------------------------------------------------------------------------
-- 4. THE SAME LIST

-- An item stays if its triple can have a mass.
stays : Table (List Nat) n → Item n → Bool
stays t i = worth t (who i)

keep-item : Bool → Item n → List (Item n) → List (Item n)
keep-item true  i is = i ∷ is
keep-item false i is = is

kept-only : Table (List Nat) n → List (Item n) → List (Item n)
kept-only t []       = []
kept-only t (i ∷ is) = keep-item (stays t i) i (kept-only t is)

private
  among : Three n → List (Three n) → Bool
  among x []       = false
  among x (w ∷ ws) = if-so (same-three (sorted w) x) true (among x ws)

  -- CA35G's table has nothing but what is still to come.
  Awaited : List (Three n) → Tri (List Nat) n → Set
  Awaited ws T = (x : Three _) → Rising x → among x ws ≡ false → look x T ≡ []

  none-filled : (is : List (Item n)) → Every (λ i → uses i ≡ []) is → filled is ≡ []
  none-filled []                     _        = refl
  none-filled (item w [] ∷ is)       (_ , es) = none-filled is es
  none-filled (item w (_ ∷ _) ∷ is) (() , _)

  if-same : {us : List Nat} (d : Bool) → us ≡ [] → if-so d [] us ≡ []
  if-same true  e = refl
  if-same false e = e

  among-++ : (x : Three n) (ws vs : List (Three n)) → among x (ws ++ vs) ≡ false → (among x ws ≡ false) × (among x vs ≡ false)
  among-++ x []       vs e = refl , e
  among-++ x (w ∷ ws) vs e = by (same-three (sorted w) x) e
    where
    by : (d : Bool) → if-so d true (among x (ws ++ vs)) ≡ false → (if-so d true (among x ws) ≡ false) × (among x vs ≡ false)
    by true  ()
    by false e = among-++ x ws vs e

  marked-only : (ws : List (Three n)) (T : Tri (List Nat) n) (x : Three n) → Rising x → among x ws ≡ false → look x (mark-all ws T) ≡ look x T
  marked-only []       T x r e = refl
  marked-only (w ∷ ws) T x r e = trans (dense-three once-more (sorted w) x (in-order-now w) r (mark-all ws T)) (by (same-three (sorted w) x) e)
    where
    by : (d : Bool) → if-so d true (among x ws) ≡ false → if-so d (once-more (look x (mark-all ws T))) (look x (mark-all ws T)) ≡ look x T
    by true  ()
    by false e = marked-only ws T x r e

  all-awaited : (Ps : List (Plan 0 n)) → Awaited (all-asked Ps) (marks Ps)
  all-awaited []       x r e = none-three _ x r
  all-awaited (P ∷ Ps) x r e = let p , q = among-++ x (asked-by P) (all-asked Ps) e in
    trans (marked-only (asked-by P) (tri-each skipped (marks Ps)) x r p) (trans (each-three skipped x r (marks Ps)) (cong skipped (all-awaited Ps x r q)))

  wanted-++ : (t : Table (List Nat) n) (ws vs : List (Three n)) → wanted t (ws ++ vs) ≡ wanted t ws ++ wanted t vs
  wanted-++ t []       vs = refl
  wanted-++ t (w ∷ ws) vs with worth t (sorted w)
  ... | true  = cong (sorted w ∷_) (wanted-++ t ws vs)
  ... | false = wanted-++ t ws vs

  all-wanted : (t : Table (List Nat) n) (Ps : List (Plan 0 n)) → wanted t (all-asked Ps) ≡ one-list (map (λ P → wanted t (asked-by P)) Ps)
  all-wanted t []       = refl
  all-wanted t (P ∷ Ps) = trans (wanted-++ t (asked-by P) (all-asked Ps)) (cong (wanted t (asked-by P) ++_) (all-wanted t Ps))

module _ (t : Table (List Nat) n) where
  private
    -- Both are read off side by side.
    side-by-side : (ws : List (Three n)) (T : Tri (List Nat) n) (S : Threes) → Agrees t 0 T S → Awaited ws T → gather (wanted t ws) S ≡ kept-only t (collected ws T)
    side-by-side []       T S A W = sym (cong (kept-only t) (none-filled (three-items three-of T) (every-three (λ i → uses i ≡ []) three-of T λ a b c p q → W (three-of a b c) (p , q) refl)))
    side-by-side (w ∷ ws) T S A W = by (look (sorted w) T) refl
      where
      x = sorted w
      r = in-order-now w
      T′ = clear x T

      cleared : Awaited ws T′
      cleared y s e = trans (dense-three (λ _ → []) x y r s T) (by-same (same-three x y) refl)
        where
        by-same : (d : Bool) → same-three x y ≡ d → if-so d [] (look y T) ≡ []
        by-same true  g = refl
        by-same false g = W y s (trans (cong (λ d → if-so d true (among y ws)) g) e)

      -- Nothing there: it has come before.
      gone : look x T ≡ [] → Awaited ws T
      gone h y s e = by-same (same-three x y) refl
        where
        by-same : (d : Bool) → same-three x y ≡ d → look y T ≡ []
        by-same true  g = trans (cong (λ z → look z T) (sym (same-three-means x y g))) h
        by-same false g = W y s (trans (cong (λ d → if-so d true (among y ws)) g) e)

      by : (us : List Nat) → look x T ≡ us → gather (wanted t (w ∷ ws)) S ≡ kept-only t (next x us ws T)
      by us h with worth t x in e
      by []       h | false = side-by-side ws T S A (gone h)
      by []       h | true  = trans (cong (λ us → gather-if x us (wanted t ws) S) (trans (A x r e) h)) (side-by-side ws T S A (gone h))
      by (u ∷ us) h | false = trans (side-by-side ws T′ S (λ y s q → trans (A y s q) (sym (trans (dense-three (λ _ → []) x y r s T) (unlike (same-three x y) (another y q))))) cleared)
                                (cong (λ d → keep-item d (item x (u ∷ us)) (kept-only t (collected ws T′))) (sym e))
        where
        another : (y : Three n) → worth t y ≡ true → same-three x y ≡ false
        another y q = go (same-three x y) refl
          where
          go : (d : Bool) → same-three x y ≡ d → d ≡ false
          go false _ = refl
          go true  g = different (trans (sym q) (trans (cong (worth t) (sym (same-three-means x y g))) e))
        unlike : {p q : List Nat} (d : Bool) → d ≡ false → if-so d p q ≡ q
        unlike .false refl = refl
      by (u ∷ us) h | true  = trans (cong (λ us → gather-if x us (wanted t ws) S) (trans (A x r e) h)) (trans (cong (item x (u ∷ us) ∷_)
          (side-by-side ws T′ (put (λ _ → []) x S) (λ y s q → trans (chain-three (λ _ → []) x y r s S) (trans (alike (same-three x y) (A y s q)) (sym (dense-three (λ _ → []) x y r s T)))) cleared))
          (cong (λ d → keep-item d (item x (u ∷ us)) (kept-only t (collected ws T′))) (sym e)))
        where
        alike : {p q : List Nat} (d : Bool) → p ≡ q → if-so d [] p ≡ if-so d [] q
        alike d refl = refl

  SAME-LIST : (Ps : List (Plan 0 n)) → sparse t Ps ≡ kept-only t (agenda Ps)
  SAME-LIST Ps = trans (cong (λ ws → gather ws (notes 0 (map (λ P → wanted t (asked-by P)) Ps))) (sym (all-wanted t Ps)))
    (side-by-side (all-asked Ps) (marks Ps) (notes 0 (map (λ P → wanted t (asked-by P)) Ps)) (marks-agree t 0 Ps) (all-awaited Ps))

  -- So no triple is there twice, and each one can have a mass.
  private
    every-kept : {P : Item n → Set} (is : List (Item n)) → Every P is → Every P (kept-only t is)
    every-kept []       _        = tt
    every-kept (i ∷ is) (p , ps) = by (stays t i)
      where
      by : (d : Bool) → Every _ (keep-item d i (kept-only t is))
      by true  = p , every-kept is ps
      by false = every-kept is ps

    once-kept : (is : List (Item n)) → Once is → Once (kept-only t is)
    once-kept []       _        = tt
    once-kept (i ∷ is) (h , hs) = by (stays t i)
      where
      by : (d : Bool) → Once (keep-item d i (kept-only t is))
      by true  = every-kept is h , once-kept is hs
      by false = once-kept is hs

    all-stay : (is : List (Item n)) → Every (λ i → stays t i ≡ true) (kept-only t is)
    all-stay []       = tt
    all-stay (i ∷ is) = by (stays t i) refl
      where
      by : (d : Bool) → stays t i ≡ d → Every (λ i → stays t i ≡ true) (keep-item d i (kept-only t is))
      by true  e = e , all-stay is
      by false e = all-stay is

  NO-REPEAT : (Ps : List (Plan 0 n)) → Proper (sparse t Ps)
  NO-REPEAT Ps = subst Proper (sym (SAME-LIST Ps)) (once-kept (agenda Ps) (fst (ONLY-ONCE Ps)) , every-kept (agenda Ps) (snd (ONLY-ONCE Ps)))

  NONE-FREE : (Ps : List (Plan 0 n)) → Every (λ i → worth t (who i) ≡ true) (sparse t Ps)
  NONE-FREE Ps = subst (Every (λ i → worth t (who i) ≡ true)) (sym (SAME-LIST Ps)) (all-stay (agenda Ps))
