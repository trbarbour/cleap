{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C: can at most two new answers, to any of the three draws, say "without the rows where this
-- draw is v"? CA36C's answer comes first. Then all lists of at most two answers at the depths below x's
-- bound are tried. A refusal holds for all such lists at any depth.
module CA37C.Decide where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime hiding (exact; run; sound)
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA33Q.Names using (as-bool; left-of)
open import CA35B.Rows using (nums; Of)
open import CA35C.Asked
open import CA35C.Chain using (tree-at)
open import CA36C.Client using (excluded; says-it)
open import CA36C.Kept
open import CA36C.Presets using (Expresses; Separates) renaming (decide to decide-one)
open import CA37C.Rows

------------------------------------------------------------------------
-- 1. The lists that are tried

AtMost : Nat → Answers → Set
AtMost n       []      = ⊤
AtMost zero    (_ ∷ _) = ⊥
AtMost (suc n) (_ ∷ q) = AtMost n q

at-depth : Nat → List (Depth × Answer)
at-depth k = ((first , k) , says-no) ∷ ((first , k) , says-yes) ∷ ((second , k) , says-no) ∷ ((second , k) , says-yes) ∷ ((third , k) , says-no) ∷ ((third , k) , says-yes) ∷ []

-- All answers at the depths below b
singles : Nat → List (Depth × Answer)
singles zero    = []
singles (suc k) = singles k ++ at-depth k

candidates : Nat → List Answers
candidates b = [] ∷ (each (singles b) (λ p → (p ∷ []) ∷ []) ++ each (singles b) (λ p → each (singles b) λ r → (p ∷ r ∷ []) ∷ []))

private
  ∈-each⁺ : {A B : Set} {v : B} {x : A} (xs : List A) (f : A → List B) → x ∈ xs → v ∈ f x → v ∈ each xs f
  ∈-each⁺ (x ∷ xs) f (inl refl) i = ∈-++⁺ (f x) (inl i)
  ∈-each⁺ (x ∷ xs) f (inr j)    i = ∈-++⁺ (f x) (inr (∈-each⁺ xs f j i))

  is-single : (b : Nat) (w : Which) (k : Nat) (a : Answer) → suc k ≤ b → ((w , k) , a) ∈ singles b
  is-single (suc b) w k a h = by (≤-or k b h)
    where
    ≤-or : (k n : Nat) → k ≤ n → (suc k ≤ n) ⊎ (k ≡ n)
    ≤-or zero    zero    h = inr refl
    ≤-or zero    (suc n) h = inl tt
    ≤-or (suc k) zero    h = ⊥-elim h
    ≤-or (suc k) (suc n) h = on (≤-or k n h)
      where
      on : (suc k ≤ n) ⊎ (k ≡ n) → (suc (suc k) ≤ suc n) ⊎ (suc k ≡ suc n)
      on (inl p) = inl p
      on (inr e) = inr (cong suc e)
    last-of : (w : Which) (a : Answer) → ((w , k) , a) ∈ at-depth k
    last-of first  says-no  = inl refl
    last-of first  says-yes = inr (inl refl)
    last-of second says-no  = inr (inr (inl refl))
    last-of second says-yes = inr (inr (inr (inl refl)))
    last-of third  says-no  = inr (inr (inr (inr (inl refl))))
    last-of third  says-yes = inr (inr (inr (inr (inr (inl refl)))))
    by : (suc k ≤ b) ⊎ (k ≡ b) → ((w , k) , a) ∈ singles (suc b)
    by (inl p) = ∈-++⁺ (singles b) (inl (is-single b w k a p))
    by (inr e) = ∈-++⁺ (singles b) (inr (subst (λ j → ((w , k) , a) ∈ at-depth j) e (last-of w a)))

  Shallow : Nat → Answers → Set
  Shallow b []                  = ⊤
  Shallow b (((_ , k) , _) ∷ q) = (suc k ≤ b) × Shallow b q

  is-candidate : (b : Nat) (q : Answers) → AtMost 2 q → Shallow b q → q ∈ candidates b
  is-candidate b []                                      _ _             = inl refl
  is-candidate b (((w , k) , a) ∷ [])                    _ (h , _)       = inr (∈-++⁺ (each (singles b) λ p → (p ∷ []) ∷ []) (inl (∈-each⁺ (singles b) _ (is-single b w k a h) (inl refl))))
  is-candidate b (((w , k) , a) ∷ ((w′ , k′) , a′) ∷ []) _ (h , h′ , _)  = inr (∈-++⁺ (each (singles b) λ p → (p ∷ []) ∷ []) (inr
    (∈-each⁺ (singles b) _ (is-single b w k a h) (∈-each⁺ (singles b) _ (is-single b w′ k′ a′ h′) (inl refl)))))
  is-candidate b (_ ∷ _ ∷ _ ∷ _) ()

------------------------------------------------------------------------
-- 2. An answer at the depth b or below is never asked for: no draw goes up to more than b.

within : (k b : Nat) → (suc k ≤ b) ⊎ (b ≤ k)
within k       zero    = inr tt
within zero    (suc b) = inl tt
within (suc k) (suc b) = within k b

private
  if-shallow : {P Q : Set} → Depth × Answer → P ⊎ Q → Answers → Answers
  if-shallow p (inl _) q = p ∷ q
  if-shallow p (inr _) q = q

tidy : Nat → Answers → Answers
tidy b []                  = []
tidy b (((w , k) , a) ∷ q) = if-shallow ((w , k) , a) (within k b) (tidy b q)

private
  tidy-shallow : (b : Nat) (q : Answers) → Shallow b (tidy b q)
  tidy-shallow b []                  = tt
  tidy-shallow b (((w , k) , a) ∷ q) with within k b
  ... | inl h = h , tidy-shallow b q
  ... | inr _ = tidy-shallow b q

  one-more : (n : Nat) (q : Answers) → AtMost n q → AtMost (suc n) q
  one-more n       []      _ = tt
  one-more (suc n) (_ ∷ q) h = one-more n q h

  tidy-short : (b n : Nat) (q : Answers) → AtMost n q → AtMost n (tidy b q)
  tidy-short b n       []                  _ = tt
  tidy-short b (suc n) (((w , k) , a) ∷ q) h with within k b
  ... | inl _ = tidy-short b n q h
  ... | inr _ = one-more n (tidy b q) (tidy-short b n q h)

  same-answers : (b : Nat) (l q : Answers) (w : Which) (j : Nat) → suc j ≤ b → answer-to (tidy b q ++ l) w j ≡ answer-to (q ++ l) w j
  same-answers b l []                  w j h = refl
  same-answers b l (((w′ , k) , a) ∷ q) w j h with within k b
  ... | inl _ = cong (if-both (same-draw w w′) (j ≟ k) (just (as-bool a))) (same-answers b l q w j h)
  ... | inr p = trans (same-answers b l q w j h) (other (same-draw w w′) (j ≟ k) (λ e → too-far k j (≤-trans (suc j) b k h p) e))
    where
    other : {P Q : Set} {x y : Maybe Bool} (p : Dec P) (q : Dec Q) → (Q → ⊥) → y ≡ if-both p q x y
    other (yes _) (yes e) n = ⊥-elim (n e)
    other (yes _) (no _)  n = refl
    other (no _)  _       n = refl

  same-left : (b : Nat) (l q : Answers) (w : Which) (m : Nat) → m ≤ b → left-by (tidy b q ++ l) w m ≡ left-by (q ++ l) w m
  same-left b l q w m h = left≡ _ _ m λ v v< → same-answers b l q w (m - suc v) (≤-trans (suc (m - suc v)) m b (below-it m v v<) h)

  each-low : {B : Set} (n : Nat) (d : Draw) (f g : Nat → List B) → Offers (_≤ n) d → ((u : Nat) → u ≤ n → f u ≡ g u) → each (nums d) f ≡ each (nums d) g
  each-low n (fixed u) f g p       h = cong (_++ []) (h u p)
  each-low n (ask u d) f g (p , r) h = join≡ (h u p) (each-low n d f g r h)
    where
    join≡ : {A : Set} {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → (xs ++ ys) ≡ (xs′ ++ ys′)
    join≡ refl refl = refl

tidy-rows : (b : Nat) (l q : Answers) → rows (tidy b q ++ l) b ≡ rows (q ++ l) b
tidy-rows b l q = trans (cong (λ d → each (nums d) λ x → each (numbers l′ second x) λ y → each (numbers l′ third y) λ z → (x , y , z) ∷ []) (same-left b l q first b (≤-self b)))
  (each-low b (left-by (q ++ l) first b) _ _ (offered _ b b (≤-self b)) λ x x≤ →
    trans (cong (λ d → each (nums d) λ y → each (numbers l′ third y) λ z → (x , y , z) ∷ []) (same-left b l q second x x≤))
    (each-low x (left-by (q ++ l) second x) _ _ (offered _ x x (≤-self x)) λ y y≤ →
      cong (λ d → each (nums d) λ z → (x , y , z) ∷ []) (same-left b l q third y (≤-trans y x b y≤ x≤))))
  where
  l′ = tidy b q ++ l

------------------------------------------------------------------------
-- 3. Trying them

private
  pair≡ : {A B : Set} → Discrete A → Discrete B → Discrete (A × B)
  pair≡ p q (a , b) (a′ , b′) = by (p a a′) (q b b′)
    where
    by : Dec (a ≡ a′) → Dec (b ≡ b′) → Dec (_≡_ {A = _ × _} (a , b) (a′ , b′))
    by (yes e) (yes d) = yes (trans (cong (_, b) e) (cong (a′ ,_) d))
    by (no n)  _       = no λ e → n (cong fst e)
    by (yes _) (no n)  = no λ e → n (cong snd e)

  list≡ : {A : Set} → Discrete A → Discrete (List A)
  list≡ p []       []       = yes refl
  list≡ p []       (_ ∷ _)  = no λ ()
  list≡ p (_ ∷ _)  []       = no λ ()
  list≡ {A} p (x ∷ xs) (y ∷ ys) = by (p x y) (list≡ p xs ys)
    where
    head : List A → A
    head []      = x
    head (x ∷ _) = x
    tail : List A → List A
    tail []       = []
    tail (_ ∷ xs) = xs
    by : Dec (x ≡ y) → Dec (xs ≡ ys) → Dec (_≡_ {A = List A} (x ∷ xs) (y ∷ ys))
    by (yes e) (yes d) = yes (trans (cong (_∷ xs) e) (cong (y ∷_) d))
    by (no n)  _       = no λ e → n (cong head e)
    by (yes _) (no n)  = no λ e → n (cong tail e)

  same-rows : Discrete (List Row)
  same-rows = list≡ (pair≡ _≟_ (pair≡ _≟_ _≟_))

  try : (l : Answers) (b : Nat) (w : Which) (v : Nat) (qs : List Answers) → Σ Answers (Does l b w v) ⊎ ((q : Answers) → q ∈ qs → Does l b w v q → ⊥)
  try l b w v []       = inr λ _ ()
  try l b w v (q ∷ qs) = by (same-rows (rows (q ++ l) b) (without l b w v))
    where
    by : Dec (Does l b w v q) → _ ⊎ _
    by (yes e) = inl (q , e)
    by (no n)  = on (try l b w v qs)
      where
      on : Σ Answers (Does l b w v) ⊎ ((r : Answers) → r ∈ qs → Does l b w v r → ⊥) → Σ Answers (Does l b w v) ⊎ ((r : Answers) → r ∈ (q ∷ qs) → Does l b w v r → ⊥)
      on (inl f) = inl f
      on (inr k) = inr λ { r (inl e) d → n (subst (Does l b w v) (sym e) d) ; r (inr i) d → k r i d }

-- No list of at most two answers says it, whatever draws and depths it is about.
Not-by-two : Answers → Nat → Which → Nat → Set
Not-by-two l b w v = (q : Answers) → AtMost 2 q → Does l b w v q → ⊥

data Choice (l : Answers) (b : Nat) (w : Which) (v : Nat) : Set where
  by-one  : (p : Nat × Answer) → Expresses l w v b p → Choice l b w v     -- CA36C's: the draw loses v in every branch
  by-rows : (q : Answers) → Does l b w v q → Choice l b w v               -- the rows are right, and a branch may be gone
  neither : Not-by-two l b w v → Choice l b w v

decide : (l : Answers) (b : Nat) (w : Which) (v : Nat) → Choice l b w v
decide l b w v = by (decide-one l b w v)
  where
  all-tried : ((q : Answers) → q ∈ candidates b → Does l b w v q → ⊥) → Not-by-two l b w v
  all-tried n q h d = n (tidy b q) (is-candidate b (tidy b q) (tidy-short b 2 q h) (tidy-shallow b q)) (trans (tidy-rows b l q) d)
  by : Σ (Nat × Answer) (Expresses l w v b) ⊎ ((p : Nat × Answer) → Separates l w v b p) → Choice l b w v
  by (inl (p , e)) = by-one p e
  by (inr _)       = on (try l b w v (candidates b))
    where
    on : Σ Answers (Does l b w v) ⊎ ((q : Answers) → q ∈ candidates b → Does l b w v q → ⊥) → Choice l b w v
    on (inl (q , d)) = by-rows q d
    on (inr n)       = neither (all-tried n)

------------------------------------------------------------------------
-- 4. For a user

new-answers : {l : Answers} {b : Nat} {w : Which} {v : Nat} → Choice l b w v → Maybe Answers
new-answers {w = w} (by-one (k , a) _) = just (((w , k) , a) ∷ [])
new-answers         (by-rows q _)      = just q
new-answers         (neither _)        = nothing

ask-without : (s : Supply) (l : Answers) (w : Which) (v b t fuel : Nat) → Maybe (Outcome (Nat × Nat))
ask-without s l w v b t fuel = by (new-answers (decide l b w v))
  where
  by : Maybe Answers → Maybe (Outcome (Nat × Nat))
  by nothing  = nothing
  by (just q) = just (search fuel (names s b t (q ++ l)) (tree-at s b t))

-- An outcome has the wanted rows: all of them if it ended, some of them in order if it was cut.
Honest : (l : Answers) (w : Which) (v b t : Nat) → Maybe (Outcome (Nat × Nat)) → Set
Honest l w v b t (just o) = Of (seen t (without l b w v)) o
Honest l w v b t nothing  = Not-by-two l b w v

ask-right : (s : Supply) (l : Answers) (w : Which) (v b t fuel : Nat) → Honest l w v b t (ask-without s l w v b t fuel)
ask-right s l w v b t fuel with decide l b w v
... | by-one (k , a) e = subst (λ rs → Of (seen t rs) _) (one-before l v k a b w e) (searched-rows (((w , k) , a) ∷ l) b t fuel s)
... | by-rows q d      = subst (λ rs → Of (seen t rs) _) d (searched-rows (q ++ l) b t fuel s)
... | neither n        = n

-- What CA36C could say is said as before, with the outcome of its loops at every fuel.
as-before : (s : Supply) (l : Answers) (w : Which) (v b t fuel : Nat) → Σ (Nat × Answer) (Expresses l w v b) → ask-without s l w v b t fuel ≡ just (excluded l w v b t fuel)
as-before s l w v b t fuel (p , e) with decide-one l b w v
... | inl ((k , a) , h) = cong just (says-it l w v b k a h s t fuel)
... | inr n             = ⊥-elim (CA36C.Presets.not-both l b w e (n p))
