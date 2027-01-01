{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38M, three is needed for every first limit from 2 on. With the first limit F the replies are: F + 1
-- without an answer, one answer, one without, and F answers. Such a search is over here, or not before the third
-- transition from here.
--
-- F + 1 transitions without an answer can go down to a subtree with limit 0, which has all F others behind it, and
-- there one more choice can wait. Only so are there enough subtrees for all the answers.
module CA38M.Tight where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import Agda.Builtin.Nat using (_<_)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans ; +-zero ; +-suc)
open import CA35M.Last using (silent)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs
open import CA38M.Kind
open import CA38M.Shorter using (one-waits)

answers : Nat → Trace
answers zero    = []
answers (suc n) = true ∷ answers n

-- For the first limit f + 2, behind a first transition without an answer
three-away : (f : Nat) → Trace
three-away f = silent (suc f) ++ (false ∷ true ∷ false ∷ answers (suc (suc f)))

private
  -- j, j + 1 and so on, d of them
  ups : (j d : Nat) → List Nat
  ups j zero    = []
  ups j (suc d) = j ∷ ups (suc j) d

  ups-length : (j d : Nat) → length (ups j d) ≡ d
  ups-length j zero    = refl
  ups-length j (suc d) = cong suc (ups-length (suc j) d)

  ------------------------------------------------------------------------
  -- Both ends are there

  takes : (b : Bool) (n : Nat) (ns : List Nat) (w : Nat) → places ns w ∈ moves (places (n ∷ ns) w) b
  takes true  n       ns w = inl refl
  takes false zero    ns w = inl refl
  takes false (suc n) ns w = inl refl

  down : (n i : Nat) → Run (places (n ∷ ups n i) 0) (silent n) (places (0 ∷ ups 0 (n + i)) 0)
  down zero    i = refl
  down (suc n) i = places (n ∷ n ∷ ups (suc n) i) 0 , (inr (inr (inl refl)) , subst (λ k → Run (places (n ∷ ups n (suc i)) 0) (silent n) (places (0 ∷ ups 0 k) 0)) (+-suc n i) (down n (suc i)))

  all-answers : (ns : List Nat) (w : Nat) → Run (places ns w) (answers (length ns)) (places [] w)
  all-answers []       w = refl
  all-answers (n ∷ ns) w = places ns w , (inl refl , all-answers ns w)

  -- From the lowest subtree: it fails or waits, and after the answer the next one is opened once more.
  behind : (f w : Nat) → Run (places (ups 0 (suc (suc f))) w) (true ∷ false ∷ answers (suc (suc f))) (places [] w)
  behind f w = places (ups 1 (suc f)) w , (inl refl , (places (0 ∷ 0 ∷ ups 2 f) w , (inr (inr (inl refl)) ,
    subst (λ k → Run (places (0 ∷ 0 ∷ ups 2 f) w) (answers (suc (suc k))) (places [] w)) (ups-length 2 f) (all-answers (0 ∷ 0 ∷ ups 2 f) w))))

  there : (f w : Nat) → places (ups 0 (suc (suc f))) w ∈ moves (places (0 ∷ ups 0 (suc (suc f))) 0) false → Run (places (suc f ∷ suc f ∷ []) 0) (three-away f) (places [] w)
  there f w m = run-++ (silent (suc f)) (false ∷ true ∷ false ∷ answers (suc (suc f))) {places (suc f ∷ suc f ∷ []) 0} {places (0 ∷ ups 0 (suc (suc f))) 0} {places [] w} (subst (λ k → Run (places (suc f ∷ suc f ∷ []) 0) (silent (suc f)) (places (0 ∷ ups 0 k) 0)) (trans (+-suc (suc f) 0) (cong suc (+-zero (suc f)))) (down (suc f) 1))
    (places (ups 0 (suc (suc f))) w , (m , behind f w))

  ------------------------------------------------------------------------
  -- And nothing else

  module _ (F : Nat) where

    -- How many there can be behind a subtree, by its limit
    Few : List Nat → Set
    Few []       = ⊤
    Few (n ∷ ns) = (suc (n + length ns) ≤ F) × Few ns

    -- One more behind the one at the front
    Few-front : List Nat → Set
    Few-front []       = ⊤
    Few-front (n ∷ ns) = (n + length ns ≤ F) × Few ns

    less : (a b : Nat) → suc a ≤ b → a ≤ b
    less a (suc b) p = ≤-suc a b p

    at-front : (ns : List Nat) → Few ns → Few-front ns
    at-front []       f       = tt
    at-front (n ∷ ns) (p , f) = less (n + length ns) F p , f

    opens : (n : Nat) (ns : List Nat) → Few-front (suc n ∷ ns) → Few-front (n ∷ n ∷ ns)
    opens n ns (p , f) = subst (_≤ F) (sym (+-suc n (length ns))) p , (p , f)

    behind-it : (d n : Nat) → d ≤ n + d
    behind-it d zero    = ≤-refl d
    behind-it d (suc n) = ≤-suc d (n + d) (behind-it d n)

    Above : Nat → List Nat → Set
    Above k []       = ⊤
    Above k (n ∷ ns) = (k ≤ n) × Above k ns

    above-less : (k : Nat) (ns : List Nat) → Above (suc k) ns → Above k ns
    above-less k []       a       = tt
    above-less k (n ∷ ns) (p , a) = less k n p , above-less k ns a

    ups-above : (j k d : Nat) → k ≤ j → Above k (ups j d)
    ups-above j k zero    p = tt
    ups-above j k (suc d) p = p , ups-above (suc j) k d (≤-suc k j p)

    ups-few : (j d : Nat) → j + d ≤ F → Few (ups j d)
    ups-few j zero    p = tt
    ups-few j (suc d) p = subst (λ l → suc (j + l) ≤ F) (sym (ups-length (suc j) d)) (subst (_≤ F) (+-suc j d) p) , ups-few (suc j) d (subst (_≤ F) (+-suc j d) p)

    -- n more transitions would be needed to come down to limit 0. Only who opened a subtree each time is that far.
    Going : Nat → Places → Set
    Going n (places ns w) = (w ≡ 0) × (Few-front ns × ((Σ Nat λ i → (ns ≡ n ∷ ups n i) × (n + i ≡ F)) ⊎ Above (suc n) ns))

    going-on : (n : Nat) (P Q : Places) → Going (suc n) P → Q ∈ moves P false → Going n Q
    going-on n (places ns (suc w)) Q (() , _) m
    going-on n (places [] zero)    Q g ()
    going-on n (places (zero ∷ ns) zero) Q (_ , (_ , inl (i , (() , _)))) m
    going-on n (places (zero ∷ ns) zero) Q (_ , (_ , inr (() , _))) m
    going-on n (places (suc m ∷ ns) zero) Q (_ , ((p , f) , a)) (inl refl) = refl , (at-front ns f , inr (rest a))
      where
      tail : List Nat → List Nat
      tail []       = []
      tail (_ ∷ ns) = ns
      rest : _ → Above (suc n) ns
      rest (inl (i , (e , _))) = subst (Above (suc n)) (sym (cong tail e)) (ups-above (suc n) (suc n) i (≤-refl n))
      rest (inr (_ , a))       = above-less (suc n) ns a
    going-on n (places (suc m ∷ ns) zero) Q (_ , ((p , f) , a)) (inr (inl refl)) = refl , ((p , f) , inr (still a))
      where
      still : _ → Above (suc n) (suc m ∷ ns)
      still (inl (i , (e , _))) = subst (Above (suc n)) (sym e) (≤-refl n , ups-above (suc n) (suc n) i (≤-refl n))
      still (inr a)             = above-less (suc n) (suc m ∷ ns) a
    going-on n (places (suc m ∷ ns) zero) Q (_ , ((p , f) , a)) (inr (inr (inl refl))) = refl , (opens m ns (p , f) , lower a)
      where
      open-it : List Nat → List Nat
      open-it (suc n ∷ ns) = n ∷ n ∷ ns
      open-it ns           = ns
      lower : _ → (Σ Nat λ i → (m ∷ m ∷ ns ≡ n ∷ ups n i) × (n + i ≡ F)) ⊎ Above (suc n) (m ∷ m ∷ ns)
      lower (inl (i , (e , s))) = inl (suc i , (cong open-it e , trans (+-suc n i) s))
      lower (inr (q , a))       = inr (q , (q , above-less (suc n) ns a))
    going-on n (places (suc m ∷ ns) zero) Q (_ , ((p , f) , a)) (inr (inr (inr ())))

    went : (n : Nat) (P Q : Places) → Going n P → Run P (silent n) Q → Going 0 Q
    went zero    P .P g refl           = g
    went (suc n) P Q  g (P′ , (m , r)) = went n P′ Q (going-on n P P′ g m) r

    -- After the transition in which a choice can wait
    Waited : Places → Set
    Waited (places ns w) = ((w ≡ 0) × Few-front ns) ⊎ ((w ≡ 1) × (ns ≡ ups 0 F))

    one-more : (P Q : Places) → Going 0 P → Q ∈ moves P false → Waited Q
    one-more (places ns (suc w)) Q (() , _) m
    one-more (places [] zero)    Q g ()
    one-more (places (zero ∷ ns) zero)  Q (_ , ((p , f) , a)) (inl refl)       = inl (refl , at-front ns f)
    one-more (places (zero ∷ ns) zero)  Q (_ , (f , a))       (inr (inl refl)) = inl (refl , f)
    one-more (places (zero ∷ ns) zero)  Q (_ , (f , inl (i , (e , s)))) (inr (inr (inl refl))) = inr (refl , trans (cong tail e) (cong (ups 0) s))
      where
      tail : List Nat → List Nat
      tail []       = []
      tail (_ ∷ ns) = ns
    one-more (places (zero ∷ ns) zero)  Q (_ , (f , inr (() , _))) (inr (inr (inl refl)))
    one-more (places (zero ∷ ns) zero)  Q g (inr (inr (inr ())))
    one-more (places (suc m ∷ ns) zero) Q (_ , ((p , f) , a)) (inl refl)             = inl (refl , at-front ns f)
    one-more (places (suc m ∷ ns) zero) Q (_ , (f , a))       (inr (inl refl))       = inl (refl , f)
    one-more (places (suc m ∷ ns) zero) Q (_ , (f , a))       (inr (inr (inl refl))) = inl (refl , opens m ns f)
    one-more (places (suc m ∷ ns) zero) Q g (inr (inr (inr ())))

    -- After one answer and one transition without
    At-most : Places → Set
    At-most (places ns w) = (length ns ≤ F) × (w ≤ 1)

  -- With two or more behind the first one, no new round begins there.
  two-more : (f : Nat) (P P′ Q : Places) → Waited (suc (suc f)) P → P′ ∈ moves P true → Q ∈ moves P′ false → At-most (suc (suc f)) Q
  two-more f (places [] zero)    P′ Q g () n
  two-more f (places [] (suc w)) P′ Q g () n
  two-more f (places (_ ∷ ns) w) P′ Q g (inr ()) n
  two-more f (places (_ ∷ []) zero)            P′ Q g (inl refl) ()
  two-more f (places (_ ∷ zero ∷ ns) zero)     P′ Q (inl (_ , (_ , (p , _)))) (inl refl) (inl refl) = less (suc (suc f)) (length ns) (suc (suc f)) p , tt
  two-more f (places (_ ∷ zero ∷ ns) zero)     P′ Q (inl (_ , (_ , (p , _)))) (inl refl) (inr (inl refl)) = p , tt
  two-more f (places (_ ∷ zero ∷ ns) zero)     P′ Q (inl (_ , (_ , (p , _)))) (inl refl) (inr (inr (inl refl))) = less (suc (suc f)) (length ns) (suc (suc f)) p , tt
  two-more f (places (_ ∷ zero ∷ ns) zero)     P′ Q g (inl refl) (inr (inr (inr ())))
  two-more f (places (_ ∷ suc m ∷ ns) zero)    P′ Q (inl (_ , (_ , (p , _)))) (inl refl) n = by n
    where
    l = length ns
    two : suc (suc l) ≤ suc (suc f)
    two = ≤-trans (suc (suc l)) (suc (suc (m + l))) (suc (suc f)) (behind-it (suc (suc f)) l m) p
    by : _ → At-most (suc (suc f)) Q
    by (inl refl)             = less (suc (suc f)) l (suc (suc f)) (less (suc (suc f)) (suc l) (suc (suc f)) two) , tt
    by (inr (inl refl))       = less (suc (suc f)) (suc l) (suc (suc f)) two , tt
    by (inr (inr (inl refl))) = two , tt
    by (inr (inr (inr ())))
  two-more f (places (_ ∷ ns) zero)            P′ Q (inr (() , _)) m n
  two-more f (places (_ ∷ ns) (suc w))         P′ Q (inl (() , _)) m n
  two-more f (places (k ∷ ns) (suc w))         P′ Q (inr (e , i)) (inl refl) n = by (subst (λ ns → Q ∈ moves (places ns (suc w)) false) (cong tail i) n)
    where
    tail : List Nat → List Nat
    tail []       = []
    tail (_ ∷ ns) = ns
    one : suc w ≤ 1
    one = subst (_≤ 1) (sym e) tt
    l≤ : length (ups 2 f) ≤ f
    l≤ = subst (_≤ f) (sym (ups-length 2 f)) (≤-refl f)
    up : length (ups 2 f) ≤ suc f
    up = ≤-suc (length (ups 2 f)) f l≤
    by : Q ∈ moves (places (ups 1 (suc f)) (suc w)) false → At-most (suc (suc f)) Q
    by (inl refl)             = ≤-suc (length (ups 2 f)) (suc f) up , one
    by (inr (inl refl))       = up , one
    by (inr (inr (inl refl))) = l≤ , one
    by (inr (inr (inr ())))

  -- So many answers take all.
  only-answers : (k : Nat) (ns : List Nat) (w : Nat) (Q : Places) → length ns ≤ k → Run (places ns w) (answers k) Q → Q ≡ places [] w
  only-answers zero    []       w Q p refl = refl
  only-answers (suc k) []       zero    Q p (_ , (() , r))
  only-answers (suc k) []       (suc w) Q p (_ , (() , r))
  only-answers (suc k) (n ∷ ns) w Q p (_ , (inl refl , r)) = only-answers k ns w Q p r
  only-answers (suc k) (n ∷ ns) w Q p (_ , (inr () , r))

  cut-run : (bs cs : Trace) (P Q : Places) → Run P (bs ++ cs) Q → Σ Places λ R → Run P bs R × Run R cs Q
  cut-run []       cs P Q r             = P , (refl , r)
  cut-run (b ∷ bs) cs P Q (P′ , (m , r)) = by (cut-run bs cs P′ Q r)
    where
    by : _ → _
    by (R , (p , q)) = R , ((P′ , (m , p)) , q)

  Three : Places → Set
  Three Q = (at-least Q ≡ 0) ⊎ (at-least Q ≡ 3)

  only-three : (f : Nat) (P Q : Places) → Going (suc (suc f)) (suc f) P → Run P (three-away f) Q → Three Q
  only-three f P Q g r = by (cut-run (silent (suc f)) _ P Q r)
    where
    F = suc (suc f)
    last : (w : Nat) → w ≤ 1 → Q ≡ places [] w → Three Q
    last zero       p e = inl (cong at-least e)
    last (suc zero) p e = inr (cong at-least e)
    last (suc (suc w)) () e
    by : _ → Three Q
    by (P₁ , (r₁ , (P₂ , (m₂ , (P₃ , (m₃ , (P₄ , (m₄ , r₄)))))))) = on P₄ r₄ (two-more f P₂ P₃ P₄ (one-more F P₁ P₂ (went F (suc f) P P₁ g r₁) m₂) m₃ m₄)
      where
      on : (P : Places) → Run P (answers F) Q → At-most F P → Three Q
      on (places ns w) r (p , q) = last w q (only-answers F ns w Q p r)

------------------------------------------------------------------------

tight : (f : Nat) → kind-of (suc (suc f)) false (three-away f) ≡ both 3
tight f = by (possible F false (three-away f)) refl
  where
  F = suc (suc f)
  Ps = reached F false (three-away f)
  start : places (suc f ∷ suc f ∷ []) 0 ∈ first-moves F false
  start = inr (inl refl)

  reaches : (w : Nat) → places (ups 0 F) w ∈ moves (places (0 ∷ ups 0 F) 0) false → places [] w ∈ Ps
  reaches w m = reached-if F false (three-away f) (places (suc f ∷ suc f ∷ []) 0) (places [] w) start (there f w m)
  is-here : is-left (summed Ps) 0 ≡ true
  is-here = left-if 0 Ps none-left (reaches 0 (inl refl)) tt
  is-three : is-left (summed Ps) 3 ≡ true
  is-three = left-if 3 Ps one-waits (reaches 1 (inr (inr (inl refl)))) tt

  only : (Q : Places) → Q ∈ Ps → Three Q
  only Q i = on (only-reached F false (three-away f) Q i)
    where
    on : _ → Three Q
    on (P , (inl refl , r))       = only-three f P Q (refl , (tt , inr tt)) r
    on (P , (inr (inl refl) , r)) = only-three f P Q (refl , ((subst (_≤ F) (trans (cong suc (sym (+-zero (suc f)))) (sym (+-suc (suc f) 0))) (≤-refl F) , (subst (λ k → suc k ≤ F) (sym (+-zero (suc f))) (≤-refl F) , tt)) , inl (1 , (refl , trans (+-suc (suc f) 0) (cong suc (+-zero (suc f))))))) r
    on (P , (inr (inr ()) , r))

  not-two : is-left (summed Ps) 2 ≡ true → ⊥
  not-two e = on (only-left 2 Ps e)
    where
    on : _ → ⊥
    on (Q , (i , c)) = no (only Q i)
      where
      no : Three Q → ⊥
      no (inl z) = subst (λ k → Closes k 2) z c
      no (inr z) = subst (λ k → Closes k 2) z c

  exactly : (m : Nat) → ((m < 3) ≡ true → ⊥) → (m < 4) ≡ true → m ≡ 3
  exactly zero                      n e = ⊥-elim (n refl)
  exactly (suc zero)                n e = ⊥-elim (n refl)
  exactly (suc (suc zero))          n e = ⊥-elim (n refl)
  exactly (suc (suc (suc zero)))    n e = refl
  exactly (suc (suc (suc (suc m)))) n ()

  by : (E : Ends-left) → possible F false (three-away f) ≡ E → of-ends E ≡ both 3
  by (ends h nothing)  e = ⊥-elim (no (trans (sym is-three) (cong (λ E → is-left E 3) e)))
    where
    no : true ≡ false → ⊥
    no ()
  by (ends false (just m)) e = ⊥-elim (no (trans (sym is-here) (cong (λ E → is-left E 0) e)))
    where
    no : true ≡ false → ⊥
    no ()
  by (ends true (just m)) e = cong both (exactly m (λ i → not-two (trans (cong (λ E → is-left E 2) e) i)) (trans (sym (cong (λ E → is-left E 3) e)) is-three))
