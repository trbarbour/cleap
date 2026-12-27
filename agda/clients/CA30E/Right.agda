{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E: what is known about a plan that was grown.
--
-- * Its weights are those of its edges, and each edge between two members is still in one of
--   the two lists, with its weight or an estimate that isn't too low.
-- * If the test `heaviest` says yes, no plan at all has a heavier forest, whatever its order.
-- * No edge is lost: what the plan's edges weigh, together with the edges left over, is what
--   was in the list. So a given forest that is put into order keeps its weight.
module CA30E.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (reflexive ; +-comm ; +-zero ; +-assoc ; +-cancel ; arrange ; # ; _⊕_)
open import CA13H.Language using (Var ; _⇔_)
open import CA29D.Forest using (Family ; Forest ; at)
open import CA30E.Fewest
open import CA30E.Grow
open import CA30E.Orders
open import CA30E.Plan

private variable
  m n : Nat

------------------------------------------------------------------------
-- 1. The weights that a plan's edges have

weight-to : (Var n → Var n → Nat) → Maybe (Var m) → Family (Var n) m → Var n → Nat
weight-to V nothing  ps x = 0
weight-to V (just i) ps x = V (at ps i) x

prices : (Var n → Var n → Nat) → Forest m → Family (Var n) m → Family Nat m
prices {m = zero}  V _       _        = tt
prices {m = suc m} V (F , o) (ps , x) = prices V F ps , weight-to V o ps x

-- The weight of a plan's forest
weight-of : (Var n → Var n → Nat) → Plan 0 n → Nat
weight-of {n} V P = parts (prices V (forest-of P) (in-order P (everyone n)))

parts-spent : (V : Var n → Var n → Nat) (F : Forest m) (ps : Family (Var n) m) → parts (prices V F ps) ≡ spent F (prices V F ps)
parts-spent {m = zero}  V _             _        = refl
parts-spent {m = suc m} V (F , nothing) (ps , x) = trans (+-zero (parts (prices V F ps))) (parts-spent V F ps)
parts-spent {m = suc m} V (F , just i)  (ps , x) = cong (_+ V (at ps i) x) (parts-spent V F ps)

------------------------------------------------------------------------
-- 2. The greatest weight

module _ (V : Var n → Var n → Nat) (symmetric : (a b : Var n) → V a b ≡ V b a) where

  -- Two members are joined by edges that weigh at least as much as the one between them.
  Heaviest : Plan 0 n → Set
  Heaviest P = (a b : Var n) (t : Nat) → (t < V a b) ≡ true → root (heavier t F ws) (position P a) ≡ root (heavier t F ws) (position P b)
    where
    F = forest-of P
    ws = prices V F (in-order P (everyone n))

  private
    keeps : {B : Set} (c : Var n → B) (t : Nat) → ((a b : Var n) → (t < V a b) ≡ true → c a ≡ c b) → (F : Forest m) (ps : Family (Var n) m) → Kept (λ i → c (at ps i)) (heavier t F (prices V F ps))
    keeps {m = zero}  c t h _       _        = tt
    keeps {m = suc m} c t h (F , o) (ps , x) = keeps c t h F ps , λ i → by o i
      where
      sure : (d : Bool) (k i : Var m) → maybe-if d (just k) ≡ just i → (d ≡ true) × (k ≡ i)
      sure true  k i e = refl , just-same e
      sure false k i ()
      never : (d : Bool) (i : Var m) → maybe-if d nothing ≡ just i → ⊥
      never true  i ()
      never false i ()
      by : (o : Maybe (Var m)) (i : Var m) → maybe-if (t < weight-to V o ps x) o ≡ just i → c x ≡ c (at ps i)
      by nothing  i e = ⊥-elim (never (t < 0) i e)
      by (just k) i e = let d , q = sure (t < V (at ps k) x) k i e in trans (sym (h (at ps k) x d)) (cong (λ i → c (at ps i)) q)

  -- Compared with every other plan, whatever its order and its forest are
  none-heavier : (P : Plan 0 n) → Heaviest P → (Q : Plan 0 n) → weight-of V Q ≤ weight-of V P
  none-heavier P h Q = subst (_≤ weight-of V P) (sym (parts-spent V G (in-order Q (everyone n)))) (subst (spent G vs ≤_) (sym (parts-spent V F (in-order P (everyone n))))
      (lighter F G ws vs λ t → no-more-links (heavier t F ws) (heavier t G vs) (λ i → position Q (name P i)) (λ k → position P (name Q k))
        (λ i → trans (cong (position P) (name-position Q (name P i))) (position-name P i))
        (keeps (λ a → root (heavier t F ws) (position P a)) t (λ a b → h a b t) G (in-order Q (everyone n)))))
    where
    F = forest-of P
    G = forest-of Q
    ws = prices V F (in-order P (everyone n))
    vs = prices V G (in-order Q (everyone n))

------------------------------------------------------------------------
-- 3. The lists

private
  variable
    k : Nat

  In : List (Edge n) → List (Edge n) → Edge n → Set
  In ts es f = (f ∈ ts) ⊎ (f ∈ es)

  Same-ends : Edge n → Edge n → Set
  Same-ends f g = (one f ≡ one g) × (other f ≡ other g)

  -- es is e and fs, in some order
  Splits : Edge n → List (Edge n) → List (Edge n) → Set
  Splits e fs es = (f : Edge _) → f ∈ es ⇔ ((e ≡ f) ⊎ (f ∈ fs))

total : (Var n → Var n → Nat) → List (Edge n) → Nat
total V []       = 0
total V (e ∷ es) = V (one e) (other e) + total V es

private
  swapped : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swapped a b c = arrange (a ∷ b ∷ c ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl

  insert-splits : (e : Edge n) (fs : List (Edge n)) → Splits e fs (insert e fs)
  insert-splits e []       g = (λ m → m) , λ m → m
  insert-splits e (f ∷ fs) g with weight e < weight f
  ... | false = (λ m → m) , λ m → m
  ... | true  = (λ { (inl p) → inr (inl p) ; (inr m) → over (fst (insert-splits e fs g) m) }) , λ { (inl p) → inr (snd (insert-splits e fs g) (inl p)) ; (inr (inl p)) → inl p ; (inr (inr m)) → inr (snd (insert-splits e fs g) (inr m)) }
    where
    over : (e ≡ g) ⊎ (g ∈ fs) → (e ≡ g) ⊎ ((f ≡ g) ⊎ (g ∈ fs))
    over (inl p) = inl p
    over (inr m) = inr (inr m)

  insert-total : (V : Var n → Var n → Nat) (e : Edge n) (fs : List (Edge n)) → total V (insert e fs) ≡ V (one e) (other e) + total V fs
  insert-total V e []       = refl
  insert-total V e (f ∷ fs) with weight e < weight f
  ... | false = refl
  ... | true  = trans (cong (V (one f) (other f) +_) (insert-total V e fs)) (swapped (V (one f) (other f)) (V (one e) (other e)) (total V fs))

  Leads : Place m k → Place m k → Var m → Var k → Set
  Leads l l′ i r = ((l ≡ inl i) × (l′ ≡ inr r)) ⊎ ((l ≡ inr r) × (l′ ≡ inl i))

  Across-right : Place m k → Place m k → Maybe (Across m k) → Set
  Across-right l l′ nothing        = ⊤
  Across-right l l′ (just (i , r)) = Leads l l′ i r

  across-right : (l l′ : Place m k) → Across-right l l′ (across l l′)
  across-right (inl i) (inr r) = inl (refl , refl)
  across-right (inr r) (inl i) = inr (refl , refl)
  across-right (inl _) (inl _) = tt
  across-right (inr _) (inr _) = tt

  Next-right : Family (Place m k) n → List (Edge n) → Maybe (Found m k n) → Set
  Next-right places es nothing                      = ⊤
  Next-right places es (just (found (i , r) e fs)) = Leads (at places (one e)) (at places (other e)) i r × (Splits e fs es
    × ((V : Var _ → Var _ → Nat) → total V es ≡ V (one e) (other e) + total V fs))

  next-right : (places : Family (Place m k) n) (es : List (Edge n)) → Next-right places es (next places es)
  next-right places []       = tt
  next-right places (e ∷ es) with across (at places (one e)) (at places (other e)) | across-right (at places (one e)) (at places (other e))
  ... | just x  | a = a , (λ f → (λ m → m) , λ m → m) , λ V → refl
  ... | nothing | _ with next places es | next-right places es
  ...   | nothing             | _         = tt
  ...   | just (found x f fs) | a , s , t = a , (λ g → (λ { (inl p) → inr (inl p) ; (inr m) → over g (fst (s g) m) }) , λ { (inl p) → inr (snd (s g) (inl p)) ; (inr (inl p)) → inl p ; (inr (inr m)) → inr (snd (s g) (inr m)) })
                                          , λ V → trans (cong (V (one e) (other e) +_) (t V)) (swapped (V (one e) (other e)) (V (one f) (other f)) (total V fs))
    where
    over : (g : Edge _) → (f ≡ g) ⊎ (g ∈ fs) → (f ≡ g) ⊎ ((e ≡ g) ⊎ (g ∈ fs))
    over g (inl p) = inl p
    over g (inr m) = inr (inr m)

  -- Each member is where the list of places says.
  Located : Family (Place m k) n → Family (Var n) m → Family (Var n) k → Set
  Located {n = n} places ps rs = (a : Var n) → member ps rs (at places a) ≡ a

  located : (places : Family (Place m (suc k)) n) (ps : Family (Var n) m) (rs : Family (Var n) (suc k)) (r : Var (suc k)) → Located places ps rs → Located {m = suc m} (each (moved k r) places) (ps , at rs r) (without rs r)
  located {k = k} places ps rs r h a = trans (cong (member {m = suc _} (ps , at rs r) (without rs r)) (at-each (moved k r) places a))
    (trans (member-was k ps rs r (moved k r (at places a))) (trans (cong (member ps rs) (was-moved k r (at places a))) (h a)))

  led : (V : Var n → Var n → Nat) → ((a b : Var n) → V a b ≡ V b a) → (places : Family (Place m k) n) (ps : Family (Var n) m) (rs : Family (Var n) k) → Located places ps rs
      → (a b : Var n) (i : Var m) (r : Var k) → Leads (at places a) (at places b) i r → V a b ≡ V (at ps i) (at rs r)
  led V s places ps rs h a b i r (inl (p , q)) = trans (cong (λ x → V x b) (trans (sym (h a)) (cong (member ps rs) p))) (cong (V (at ps i)) (trans (sym (h b)) (cong (member ps rs) q)))
  led V s places ps rs h a b i r (inr (p , q)) = trans (s a b) (trans (cong (λ x → V x a) (trans (sym (h b)) (cong (member ps rs) q))) (cong (V (at ps i)) (trans (sym (h a)) (cong (member ps rs) p))))

  first-located : (n : Nat) → Located {m = 0} (each inr (everyone n)) tt (everyone n)
  first-located n a = trans (cong (member {m = 0} tt (everyone n)) (at-each inr (everyone n) a)) (trans (at-everyone n (at (everyone n) a)) (at-everyone n a))

------------------------------------------------------------------------
-- 4. No edge is lost, whatever was weighed.

module _ (weigh : Var n → Var n → Nat) (V : Var n → Var n → Nat) (symmetric : (a b : Var n) → V a b ≡ V b a) where

  private
    Kept-weight : (k : Nat) → Nat → Nat → Forest m → Family (Var n) m → Family (Var n) k → Grown m k n → Set
    Kept-weight k before all F ps rs (grown P ws ts es) =
      (parts (prices V (forest k P F) (ordered k P ps rs)) + before ≡ parts (prices V F ps) + total V ts) × (total V ts + total V es ≡ all)

    grow-kept  : (allowed m k : Nat) (places : Family (Place m k) n) (ws : Family Nat m) (ts es : List (Edge n)) (F : Forest m) (ps : Family (Var n) m) (rs : Family (Var n) k)
               → Located places ps rs → Kept-weight k (total V ts) (total V ts + total V es) F ps rs (grow weigh allowed m k places ws ts es)
    step-kept  : (allowed m k : Nat) (places : Family (Place m (suc k)) n) (ws : Family Nat m) (ts es : List (Edge n)) (F : Forest m) (ps : Family (Var n) m) (rs : Family (Var n) (suc k))
               → Located places ps rs → (x : Maybe (Found m (suc k) n)) → Next-right places es x → Kept-weight (suc k) (total V ts) (total V ts + total V es) F ps rs (step weigh allowed m k places ws ts es x)
    alone-kept : (allowed m k : Nat) (places : Family (Place m (suc k)) n) (ws : Family Nat m) (ts es : List (Edge n)) (F : Forest m) (ps : Family (Var n) m) (rs : Family (Var n) (suc k))
               → Located places ps rs → Kept-weight (suc k) (total V ts) (total V ts + total V es) F ps rs (alone weigh allowed m k places ws ts es)

    grow-kept allowed m zero    places ws ts es F ps rs h = refl , refl
    grow-kept allowed m (suc k) places ws ts es F ps rs h = step-kept allowed m k places ws ts es F ps rs h (next places es) (next-right places es)

    alone-kept allowed m k places ws ts es F ps rs h =
      let p , q = grow-kept allowed (suc m) k (each (moved k (inl tt)) places) (ws , 0) ts es (F , nothing) (ps , at rs (inl tt)) (without rs (inl tt)) (located places ps rs (inl tt) h)
      in trans p (cong (_+ total V (taken (alone weigh allowed m k places ws ts es))) (+-zero (parts (prices V F ps)))) , q

    step-kept allowed       m k places ws ts es F ps rs h nothing                                _ = alone-kept allowed m k places ws ts es F ps rs h
    step-kept allowed       m k places ws ts es F ps rs h (just (found x (edge a b _ zero) fs))  _ = alone-kept allowed m k places ws ts es F ps rs h
    step-kept allowed       m k places ws ts es F ps rs h (just (found (i , r) (edge a b true (suc w)) fs)) (l , _ , t) =
      +-cancel (V a b) (trans (swapped (V a b) (parts (prices V (forest k (plan G) (F , just i)) (ordered {m = suc m} k (plan G) (ps , at rs r) (without rs r)))) (total V ts))
        (trans p (trans (cong (λ v → (parts (prices V F ps) + v) + total V (taken G)) (sym (led V symmetric places ps rs h a b i r l)))
          (arrange (parts (prices V F ps) ∷ V a b ∷ total V (taken G) ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) (# 1 ⊕ (# 0 ⊕ # 2)) refl)))) ,
      trans q (trans (+-assoc (V a b) (total V ts) (total V fs)) (trans (swapped (V a b) (total V ts) (total V fs)) (cong (total V ts +_) (sym (t V)))))
      where
      G = grow weigh allowed (suc m) k (each (moved k r) places) (ws , suc w) (edge a b true (suc w) ∷ ts) fs
      IH = grow-kept allowed (suc m) k (each (moved k r) places) (ws , suc w) (edge a b true (suc w) ∷ ts) fs (F , just i) (ps , at rs r) (without rs r) (located places ps rs r h)
      p = fst IH
      q = snd IH
    step-kept zero          m k places ws ts es F ps rs h (just (found x (edge a b false (suc w)) fs)) _ = alone-kept zero m k places ws ts es F ps rs h
    step-kept (suc allowed) m k places ws ts es F ps rs h (just (found x (edge a b false (suc w)) fs)) (l , _ , t) = fst IH , trans (snd IH) (cong (total V ts +_) (trans (insert-total V e fs) (sym (t V))))
      where
      e = measured weigh (edge a b false (suc w))
      IH = grow-kept allowed m (suc k) places ws ts (insert e fs) F ps rs h

  -- The edges of the plan, and those left over, weigh what those in the list weighed.
  weight-kept : (allowed : Nat) (es : List (Edge n)) → weight-of V (plan (start weigh allowed es)) + total V (left (start weigh allowed es)) ≡ total V es
  weight-kept allowed es = trans (cong (_+ total V (left G)) (trans (sym (+-zero _)) (fst K))) (snd K)
    where
    G = start weigh allowed es
    K = grow-kept allowed 0 n (each inr (everyone n)) tt [] es tt tt (everyone n) (first-located n)

-- A forest that is given as edges, in any order and direction, keeps its weight.
total-of : (Var n → Var n → Nat) → List (Var n × Var n) → Nat
total-of V []             = 0
total-of V ((a , b) ∷ es) = V a b + total-of V es

oriented-weight : (es : List (Var n × Var n)) (P : Plan 0 n) → oriented es ≡ just P → (V : Var n → Var n → Nat) → ((a b : Var n) → V a b ≡ V b a) → weight-of V P ≡ total-of V es
oriented-weight {n} es P e V s = by (start (λ _ _ → 0) 0 (as-edges es)) (weight-kept (λ _ _ → 0) V s 0 (as-edges es)) e
  where
  same-total : (es : List (Var n × Var n)) → total V (as-edges es) ≡ total-of V es
  same-total []             = refl
  same-total ((a , b) ∷ es) = cong (V a b +_) (same-total es)
  by : (G : Grown 0 n n) → weight-of V (plan G) + total V (left G) ≡ total V (as-edges es) → whole G ≡ just P → weight-of V P ≡ total-of V es
  by (grown Q _ _ [])      k q = trans (cong (weight-of V) (sym (just-same q))) (trans (sym (+-zero (weight-of V Q))) (trans k (same-total es)))
  by (grown Q _ _ (_ ∷ _)) k ()

------------------------------------------------------------------------
-- 5. What is said of the weights is right.

module _ (weigh : Var n → Var n → Nat) (symmetric : (a b : Var n) → weigh a b ≡ weigh b a) where

  Fair : Edge n → Set
  Fair e = (weigh (one e) (other e) ≤ weight e) × (weighed e ≡ true → weight e ≡ weigh (one e) (other e))

  Between : Var n → Var n → Edge n → Set
  Between a b e = ((one e ≡ a) × (other e ≡ b)) ⊎ ((one e ≡ b) × (other e ≡ a))

  -- Every edge is fair, and each two members have one.
  Sound : List (Edge n) → List (Edge n) → Set
  Sound ts es = ((e : Edge n) → In ts es e → Fair e) × ((a b : Var n) → (a ≡ b) ⊎ Σ (Edge n) λ e → In ts es e × Between a b e)

  private
    Answer : (k : Nat) → Forest m → Family (Var n) m → Family (Var n) k → Grown m k n → Set
    Answer k F ps rs (grown P ws ts es) = (ws ≡ prices weigh (forest k P F) (ordered k P ps rs)) × Sound ts es

    pair : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → _≡_ {A = A × B} (a , b) (a′ , b′)
    pair refl refl = refl

    grow-right  : (allowed m k : Nat) (places : Family (Place m k) n) (ws : Family Nat m) (ts es : List (Edge n)) (F : Forest m) (ps : Family (Var n) m) (rs : Family (Var n) k)
                → Located places ps rs → ws ≡ prices weigh F ps → Sound ts es → Answer k F ps rs (grow weigh allowed m k places ws ts es)
    step-right  : (allowed m k : Nat) (places : Family (Place m (suc k)) n) (ws : Family Nat m) (ts es : List (Edge n)) (F : Forest m) (ps : Family (Var n) m) (rs : Family (Var n) (suc k))
                → Located places ps rs → ws ≡ prices weigh F ps → Sound ts es → (x : Maybe (Found m (suc k) n)) → Next-right places es x → Answer (suc k) F ps rs (step weigh allowed m k places ws ts es x)
    alone-right : (allowed m k : Nat) (places : Family (Place m (suc k)) n) (ws : Family Nat m) (ts es : List (Edge n)) (F : Forest m) (ps : Family (Var n) m) (rs : Family (Var n) (suc k))
                → Located places ps rs → ws ≡ prices weigh F ps → Sound ts es → Answer (suc k) F ps rs (alone weigh allowed m k places ws ts es)

    grow-right allowed m zero    places ws ts es F ps rs h p s = p , s
    grow-right allowed m (suc k) places ws ts es F ps rs h p s = step-right allowed m k places ws ts es F ps rs h p s (next places es) (next-right places es)

    alone-right allowed m k places ws ts es F ps rs h p s =
      grow-right allowed (suc m) k (each (moved k (inl tt)) places) (ws , 0) ts es (F , nothing) (ps , at rs (inl tt)) (without rs (inl tt)) (located places ps rs (inl tt) h) (pair p refl) s

    step-right allowed       m k places ws ts es F ps rs h p s nothing                               _ = alone-right allowed m k places ws ts es F ps rs h p s
    step-right allowed       m k places ws ts es F ps rs h p s (just (found x (edge a b _ zero) fs)) _ = alone-right allowed m k places ws ts es F ps rs h p s
    step-right allowed       m k places ws ts es F ps rs h p (f , c) (just (found (i , r) (edge a b true (suc w)) fs)) (l , j , _) =
      grow-right allowed (suc m) k (each (moved k r) places) (ws , suc w) (e ∷ ts) fs (F , just i) (ps , at rs r) (without rs r) (located places ps rs r h)
        (pair p (trans (snd (f e (inr (snd (j e) (inl refl)))) refl) (led weigh symmetric places ps rs h a b i r l)))
        ((λ g m → f g (back g m)) , λ a b → on a b (c a b))
      where
      e = edge a b true (suc w)
      back : (g : Edge n) → In (e ∷ ts) fs g → In ts es g
      back g (inl (inl q)) = inr (snd (j g) (inl q))
      back g (inl (inr m)) = inl m
      back g (inr m)       = inr (snd (j g) (inr m))
      forth : (g : Edge n) → (e ≡ g) ⊎ (g ∈ fs) → In (e ∷ ts) fs g
      forth g (inl q) = inl (inl q)
      forth g (inr m) = inr m
      on : (a b : Var n) → (a ≡ b) ⊎ Σ (Edge n) (λ g → In ts es g × Between a b g) → (a ≡ b) ⊎ Σ (Edge n) (λ g → In (e ∷ ts) fs g × Between a b g)
      on a b (inl q)               = inl q
      on a b (inr (g , inl m , w)) = inr (g , inl (inr m) , w)
      on a b (inr (g , inr m , w)) = inr (g , forth g (fst (j g) m) , w)
    step-right zero          m k places ws ts es F ps rs h p s (just (found x (edge a b false (suc w)) fs)) _ = alone-right zero m k places ws ts es F ps rs h p s
    step-right (suc allowed) m k places ws ts es F ps rs h p (f , c) (just (found x (edge a b false (suc w)) fs)) (l , j , _) =
      grow-right allowed m (suc k) places ws ts (insert e′ fs) F ps rs h p (fair , λ a b → on a b (c a b))
      where
      e = edge a b false (suc w)
      e′ = measured weigh e
      fair : (g : Edge n) → In ts (insert e′ fs) g → Fair g
      fair g (inl m) = f g (inl m)
      fair g (inr m) = by (fst (insert-splits e′ fs g) m)
        where
        by : (e′ ≡ g) ⊎ (g ∈ fs) → Fair g
        by (inl q) = subst Fair q (≤-refl (weigh a b) , λ _ → refl)
        by (inr m) = f g (inr (snd (j g) (inr m)))
      on : (a b : Var n) → (a ≡ b) ⊎ Σ (Edge n) (λ g → In ts es g × Between a b g) → (a ≡ b) ⊎ Σ (Edge n) (λ g → In ts (insert e′ fs) g × Between a b g)
      on a b (inl q)               = inl q
      on a b (inr (g , inl m , w)) = inr (g , inl m , w)
      on a′ b′ (inr (g , inr m , w)) = by (fst (j g) m)
        where
        by : (e ≡ g) ⊎ (g ∈ fs) → (a′ ≡ b′) ⊎ Σ (Edge n) (λ g → In ts (insert e′ fs) g × Between a′ b′ g)
        by (inl q) = inr (e′ , inr (snd (insert-splits e′ fs e′) (inl refl)) , subst (Between a′ b′) (sym q) w)
        by (inr m) = inr (g , inr (snd (insert-splits e′ fs g) (inr m)) , w)

  -- The weights that are kept with the plan are those of its edges.
  weights-right : (allowed : Nat) (es : List (Edge n)) → Sound [] es → Answer n tt tt (everyone n) (start weigh allowed es)
  weights-right allowed es s = grow-right allowed 0 n (each inr (everyone n)) tt [] es tt tt (everyone n) (first-located n) refl s

  ----------------------------------------------------------------------
  -- 6. The test

  private
    both-true : (d e : Bool) → (d && e) ≡ true → (d ≡ true) × (e ≡ true)
    both-true true e h = refl , h

    same-to : {m : Nat} (i j : Var m) → same i j ≡ true → i ≡ j
    same-to {suc m} (inl _) (inl _) h = refl
    same-to {suc m} (inl _) (inr _) ()
    same-to {suc m} (inr _) (inl _) ()
    same-to {suc m} (inr i) (inr j) h = cong inr (same-to i j h)

    all-to : (F : Forest m) (ws : Family Nat m) (ps : Family (Var m) n) (es : List (Edge n)) → all-joined F ws ps es ≡ true → (e : Edge n) → e ∈ es → joined F ws ps e ≡ true
    all-to F ws ps []       h f ()
    all-to F ws ps (e ∷ es) h f (inl q) = subst (λ f → joined F ws ps f ≡ true) q (fst (both-true (joined F ws ps e) _ h))
    all-to F ws ps (e ∷ es) h f (inr m) = all-to F ws ps es (snd (both-true (joined F ws ps e) _ h)) f m

    below-it : (t v w : Nat) → (t < v) ≡ true → v ≤ suc w → t ≤ w
    below-it t       zero    w       () l
    below-it zero    (suc v) w       h  l = tt
    below-it (suc t) (suc v) zero    h  l = ⊥-elim (none t v h l)
      where
      none : (t v : Nat) → (t < v) ≡ true → v ≤ 0 → ⊥
      none t zero    () l
      none t (suc v) h  ()
    below-it (suc t) (suc v) (suc w) h  l = below-it t v w h l

    none-below : (t v : Nat) → (t < v) ≡ true → v ≤ 0 → ⊥
    none-below t zero    () l
    none-below t (suc v) h  ()

    joins : (F : Forest m) (ws : Family Nat m) (ps : Family (Var m) n) (e : Edge n) → Fair e → joined F ws ps e ≡ true → (t : Nat) → (t < weigh (one e) (other e)) ≡ true
          → root (heavier t F ws) (at ps (one e)) ≡ root (heavier t F ws) (at ps (other e))
    joins F ws ps (edge a b _ zero)    (l , _) j t h = ⊥-elim (none-below t (weigh a b) h l)
    joins F ws ps (edge a b _ (suc w)) (l , _) j t h = joined-lower t w (below-it t (weigh a b) w h l) F ws (at ps a) (at ps b) (same-to _ _ j)

  heaviest-right : (allowed : Nat) (es : List (Edge n)) → Sound [] es → heaviest (start weigh allowed es) ≡ true → Heaviest weigh symmetric (plan (start weigh allowed es))
  heaviest-right allowed es s yes a b t h = subst (λ ws → root (heavier t F ws) (position P a) ≡ root (heavier t F ws) (position P b)) (fst R) (by (snd (snd R) a b))
    where
    G = start weigh allowed es
    R = weights-right allowed es s
    P = plan G
    F = forest-of P
    ws = weights G
    ps = each (position P) (everyone n)
    tests = both-true (all-joined F ws ps (taken G)) _ yes
    tested : (e : Edge n) → In (taken G) (left G) e → joined F ws ps e ≡ true
    tested e (inl m) = all-to F ws ps (taken G) (fst tests) e m
    tested e (inr m) = all-to F ws ps (left G) (snd tests) e m
    at-root : Var n → Var (0 ⊹ n)
    at-root a = root (heavier t F ws) (position P a)
    Joined : Var n → Var n → Set
    Joined a b = at-root a ≡ at-root b
    where-is : (a : Var n) → at ps a ≡ position P a
    where-is a = trans (at-each (position P) (everyone n) a) (cong (position P) (at-everyone n a))
    joins-ends : (e : Edge n) → In (taken G) (left G) e → (t < weigh (one e) (other e)) ≡ true → Joined (one e) (other e)
    joins-ends e m h = trans (cong (root (heavier t F ws)) (sym (where-is (one e)))) (trans (joins F ws ps e (fst (snd R) e m) (tested e m) t h) (cong (root (heavier t F ws)) (where-is (other e))))
    by : (a ≡ b) ⊎ Σ (Edge n) (λ e → In (taken G) (left G) e × Between a b e) → Joined a b
    by (inl q) = cong (λ a → root (heavier t F ws) (position P a)) q
    by (inr (e , m , inl (q , r))) = trans (cong at-root (sym q)) (trans (joins-ends e m (trans (cong (t <_) (trans (cong (λ a → weigh a (other e)) q) (cong (weigh a) r))) h)) (cong at-root r))
    by (inr (e , m , inr (q , r))) = trans (cong at-root (sym r)) (trans (sym (joins-ends e m (trans (cong (t <_) (trans (symmetric (one e) (other e)) (trans (cong (λ a → weigh a (one e)) r) (cong (weigh a) q)))) h))) (cong at-root q))

  -- With the test, no other plan has a heavier forest.
  greatest : (allowed : Nat) (es : List (Edge n)) → Sound [] es → heaviest (start weigh allowed es) ≡ true → (Q : Plan 0 n) → weight-of weigh Q ≤ parts (weights (start weigh allowed es))
  greatest allowed es s yes Q = subst (λ ws → weight-of weigh Q ≤ parts ws) (sym (fst (weights-right allowed es s))) (none-heavier weigh symmetric (plan (start weigh allowed es)) (heaviest-right allowed es s yes) Q)

  ----------------------------------------------------------------------
  -- 7. The edges at the start

  module _ (estimate : Var n → Var n → Nat) (enough : (a b : Var n) → weigh a b ≤ estimate a b) where

    private
      new : Var n → Var n → Edge n
      new a b = edge a b false (estimate a b)

      new-fair : (a b : Var n) → Fair (new a b)
      new-fair a b = enough a b , λ ()

      row : (a : Var n) (bs : List (Var n)) (es : List (Edge n)) → ((e : Edge n) → e ∈ es → Fair e)
          → ((e : Edge n) → e ∈ from-one estimate a bs es → Fair e) × (((e : Edge n) → e ∈ es → e ∈ from-one estimate a bs es) × ((b : Var n) → b ∈ bs → new a b ∈ from-one estimate a bs es))
      row a []       es f = f , (λ e m → m) , λ b ()
      row a (b ∷ bs) es f = let g , o , w = row a bs es f
                                s = insert-splits (new a b) (from-one estimate a bs es)
                            in (λ e m → by e g (fst (s e) m)) , (λ e m → snd (s e) (inr (o e m))) , λ { c (inl q) → snd (s (new a c)) (inl (cong (new a) q)) ; c (inr m) → snd (s (new a c)) (inr (w c m)) }
        where
        by : (e : Edge n) → ((e : Edge n) → e ∈ from-one estimate a bs es → Fair e) → (new a b ≡ e) ⊎ (e ∈ from-one estimate a bs es) → Fair e
        by e g (inl q) = subst Fair q (new-fair a b)
        by e g (inr m) = g e m

      all-between : (as : List (Var n)) → ((e : Edge n) → e ∈ between estimate as → Fair e)
                  × ((a b : Var n) → a ∈ as → b ∈ as → (a ≡ b) ⊎ Σ (Edge n) λ e → (e ∈ between estimate as) × Between a b e)
      all-between []       = (λ e ()) , λ a b ()
      all-between (c ∷ as) = fst R , on
        where
        IH = all-between as
        R = row c as (between estimate as) (fst IH)
        on : (a b : Var n) → a ∈ (c ∷ as) → b ∈ (c ∷ as) → (a ≡ b) ⊎ Σ (Edge n) λ e → (e ∈ between estimate (c ∷ as)) × Between a b e
        on a b (inl p) (inl q) = inl (trans (sym p) q)
        on a b (inl p) (inr m) = inr (new c b , snd (snd R) b m , inl (p , refl))
        on a b (inr l) (inl q) = inr (new c a , snd (snd R) a l , inr (q , refl))
        on a b (inr l) (inr m) = longer (snd IH a b l m)
          where
          longer : (a ≡ b) ⊎ Σ (Edge n) (λ e → (e ∈ between estimate as) × Between a b e) → (a ≡ b) ⊎ Σ (Edge n) (λ e → (e ∈ between estimate (c ∷ as)) × Between a b e)
          longer (inl q)           = inl q
          longer (inr (e , m , w)) = inr (e , fst (snd R) e m , w)

    all-sound : Sound [] (between estimate (named n))
    all-sound = (λ { e (inr m) → fst (all-between (named n)) e m }) , λ a b → by a b (snd (all-between (named n)) a b (in-named a) (in-named b))
      where
      in-named : {n : Nat} (a : Var n) → a ∈ named n
      in-named {suc n} (inl _) = inl refl
      in-named {suc n} (inr a) = inr (ups (named n) (in-named a))
        where
        ups : (as : List (Var n)) → a ∈ as → inr a ∈ up as
        ups (x ∷ as) (inl q) = inl (cong inr q)
        ups (x ∷ as) (inr m) = inr (ups as m)
      by : (a b : Var n) → (a ≡ b) ⊎ Σ (Edge n) (λ e → (e ∈ between estimate (named n)) × Between a b e) → (a ≡ b) ⊎ Σ (Edge n) (λ e → In [] (between estimate (named n)) e × Between a b e)
      by a b (inl q)           = inl q
      by a b (inr (e , m , w)) = inr (e , inr m , w)
