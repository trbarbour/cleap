{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35E, the theorems. An accepted certificate means that no row satisfies the conditions, so the
-- block shows no tuple and its number is 0. For CA27F's joint block: no tuple is shown by both blocks,
-- whose hidden names are kept apart. The finder's store is CA13H's, so it finds a certificate exactly
-- if there is no row; and otherwise it gives a tuple that the block shows.
module CA35E.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13H.Language using (Val ; Var ; look ; Atom ; _is_ ; _≐_ ; _≢_ ; Sat ; Problem ; All)
open import CA13H.Store as Store using (Form ; Store ; xor ; not ; negated ; top ; lower ; sides ; solve ; start ; model ; model-in ; In ; solve-exact ; Exact ; sides-mean ; val)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (classes ; as-row)
open import CA24K.Exact using (Attainable)
open import CA27F.Union using (Block ; block ; joint ; tuples ; in-both ; power-of)
open import CA27F.Exact using (Shows ; joint-exact)
open import CA35E.Cycle

private variable
  A : Set
  w : Nat

------------------------------------------------------------------------
-- 0. Booleans, comparisons

private
  false≢true : {X : Set} → false ≡ true → X
  false≢true ()

  xor-false : (p : Bool) → xor p false ≡ p
  xor-false true  = refl
  xor-false false = refl

  xor-assoc : (p q r : Bool) → xor (xor p q) r ≡ xor p (xor q r)
  xor-assoc false q     r = refl
  xor-assoc true  false r = refl
  xor-assoc true  true  true  = refl
  xor-assoc true  true  false = refl

  xor-comm : (p q : Bool) → xor p q ≡ xor q p
  xor-comm true  true  = refl
  xor-comm true  false = refl
  xor-comm false true  = refl
  xor-comm false false = refl

  xor-twice : (p : Bool) → xor p p ≡ false
  xor-twice true  = refl
  xor-twice false = refl

  xor-back : (p q : Bool) → xor p (xor p q) ≡ q
  xor-back p q = trans (sym (xor-assoc p p q)) (cong (λ r → xor r q) (xor-twice p))

same-var-is : (w : Nat) (x y : Var w) → same-var w x y ≡ true → x ≡ y
same-var-is (suc w) (inl tt) (inl tt) e = refl
same-var-is (suc w) (inl _)  (inr _)  ()
same-var-is (suc w) (inr _)  (inl _)  ()
same-var-is (suc w) (inr x)  (inr y)  e = cong inr (same-var-is w x y e)

same-point-is : (w : Nat) (u v : Point w) → same-point w u v ≡ true → u ≡ v
same-point-is w nothing  nothing  e = refl
same-point-is w nothing  (just _) ()
same-point-is w (just _) nothing  ()
same-point-is w (just x) (just y) e = cong just (same-var-is w x y e)

point-itself : (w : Nat) (u : Point w) → same-point w u u ≡ true
point-itself w nothing  = refl
point-itself w (just x) = by w x
  where
  by : (w : Nat) (x : Var w) → same-var w x x ≡ true
  by (suc w) (inl _) = refl
  by (suc w) (inr x) = by w x

same-nat-is : (m n : Nat) → same-nat m n ≡ true → m ≡ n
same-nat-is zero    zero    e = refl
same-nat-is zero    (suc _) ()
same-nat-is (suc _) zero    ()
same-nat-is (suc m) (suc n) e = cong suc (same-nat-is m n e)

------------------------------------------------------------------------
-- 1. Walks as relations. `Step` doesn't choose a direction, so it can be turned round.

data Step {w : Nat} (ds : Problem w) (n : Nat) (u v : Point w) (p : Bool) : Set where
  forth : (c : Atom w) → at ds n ≡ just c → u ≡ from c → v ≡ to c   → p ≡ differ c → Step ds n u v p
  hence : (c : Atom w) → at ds n ≡ just c → u ≡ to c   → v ≡ from c → p ≡ differ c → Step ds n u v p

Walk : Problem w → Point w → List Nat → Point w → Bool → Set
Walk ds u []       v p = (u ≡ v) × (p ≡ false)
Walk ds u (n ∷ ns) v p = Σ (Point _) λ m → Σ Bool λ q → Σ Bool λ r → Step ds n u m q × (Walk ds m ns v r × (p ≡ xor q r))

private
  just-same : {a b : A} → just a ≡ just b → a ≡ b
  just-same {A = A} {a} = cong or-a
    where
    or-a : Maybe A → A
    or-a nothing  = a
    or-a (just b) = b

  turned : {ds : Problem w} {n : Nat} {u v : Point w} {p : Bool} → Step ds n u v p → Step ds n v u p
  turned (forth c a e f d) = hence c a f e d
  turned (hence c a e f d) = forth c a f e d

  -- There and back is nowhere.
  returned : {ds : Problem w} {n : Nat} {u v v′ : Point w} {p q : Bool} → Step ds n u v p → Step ds n v v′ q → (u ≡ v′) × (p ≡ q)
  returned (forth c a e f d) (forth c′ a′ e′ f′ d′) with just-same (trans (sym a) a′)
  ... | refl = trans e (trans (sym e′) (trans f (sym f′))) , trans d (sym d′)
  returned (forth c a e f d) (hence c′ a′ e′ f′ d′) with just-same (trans (sym a) a′)
  ... | refl = trans e (sym f′) , trans d (sym d′)
  returned (hence c a e f d) (forth c′ a′ e′ f′ d′) with just-same (trans (sym a) a′)
  ... | refl = trans e (sym f′) , trans d (sym d′)
  returned (hence c a e f d) (hence c′ a′ e′ f′ d′) with just-same (trans (sym a) a′)
  ... | refl = trans e (trans (sym e′) (trans f (sym f′))) , trans d (sym d′)

  one-step : {ds : Problem w} {n : Nat} {u v : Point w} {p : Bool} → Step ds n u v p → Walk ds u (n ∷ []) v p
  one-step {p = p} s = _ , p , false , s , (refl , refl) , sym (xor-false p)

  -- `xs` backwards and then `ys`
  onto-walk : {ds : Problem w} (xs ys : List Nat) {u v z : Point w} {p q : Bool} → Walk ds u xs v p → Walk ds u ys z q → Walk ds v (onto xs ys) z (xor p q)
  onto-walk []       ys (refl , refl) h = h
  onto-walk {ds = ds} (x ∷ xs) ys {v = v} {z = z} {q = q} (m , a , b , s , t , refl) h =
    subst (Walk ds v (onto xs (x ∷ ys)) z) (trans (sym (xor-assoc b a q)) (cong (λ r → xor r q) (xor-comm b a))) (onto-walk xs (x ∷ ys) t (_ , a , q , turned s , h , refl))

  back-walk : {ds : Problem w} (xs : List Nat) {u v : Point w} {p : Bool} → Walk ds u xs v p → Walk ds v (back xs) u p
  back-walk {ds = ds} xs {u = u} {v = v} {p = p} h = subst (Walk ds v (back xs) u) (xor-false p) (onto-walk xs [] h (refl , refl))

  seam-walk : {ds : Problem w} (xs ys : List Nat) {u v z : Point w} {p q : Bool} → Walk ds u xs v p → Walk ds u ys z q → Walk ds v (seam xs ys) z (xor p q)
  seam-walk []       ys       (refl , refl) h = h
  seam-walk (x ∷ xs) []       g h = onto-walk (x ∷ xs) [] g h
  seam-walk {ds = ds} (x ∷ xs) (y ∷ ys) {v = v} {z = z} g h = by (same-nat x y) refl g h
    where
    by : (b : Bool) → same-nat x y ≡ b → {u : Point _} {p q : Bool} → Walk ds u (x ∷ xs) v p → Walk ds u (y ∷ ys) z q → Walk ds v (seam-when b x xs y ys) z (xor p q)
    by false e g h = onto-walk (x ∷ xs) (y ∷ ys) g h
    by true  e (m , a , b , s , t , refl) (m′ , a′ , b′ , s′ , t′ , refl) with same-nat-is x y e
    ... | refl with returned (turned s) s′
    ... | refl , refl = subst (Walk ds v (seam xs ys) z) (trans (cong (xor b) (sym (xor-back a b′))) (trans (sym (xor-assoc b a (xor a b′))) (cong (λ r → xor r (xor a b′)) (xor-comm b a)))) (seam-walk xs ys t t′)

  then-walk : {ds : Problem w} (xs ys : List Nat) {u v z : Point w} {p q : Bool} → Walk ds u xs v p → Walk ds v ys z q → Walk ds u (xs then ys) z (xor p q)
  then-walk xs ys g h = seam-walk (back xs) ys (back-walk xs g) h

------------------------------------------------------------------------
-- 2. The checker takes exactly these walks.

private
  Along : Point w → Atom w → Point w → Bool → Set
  Along u c v p = ((u ≡ from c) × (v ≡ to c) × (p ≡ differ c)) ⊎ ((u ≡ to c) × (v ≡ from c) × (p ≡ differ c))

  along-is : (u : Point w) (c : Atom w) (v : Point w) (p : Bool) → along u c ≡ just (v , p) → Along u c v p
  along-is {w} u c v p = by (same-point w u (from c)) refl (same-point w u (to c)) refl
    where
    by : (a : Bool) → same-point w u (from c) ≡ a → (b : Bool) → same-point w u (to c) ≡ b → along u c ≡ just (v , p) → Along u c v p
    by true  e _     f h rewrite e = inl (same-point-is w u (from c) e , cong fst (sym (just-same h)) , cong snd (sym (just-same h)))
    by false e true  f h rewrite e | f = inr (same-point-is w u (to c) f , cong fst (sym (just-same h)) , cong snd (sym (just-same h)))
    by false e false f h rewrite e | f = nope h
      where
      nope : nothing ≡ just (v , p) → Along u c v p
      nope ()

  along-from : (c : Atom w) → along (from c) c ≡ just (to c , differ c)
  along-from {w} c rewrite point-itself w (from c) = refl

  along-to : (c : Atom w) → along (to c) c ≡ just (from c , differ c)
  along-to {w} c = by (same-point w (to c) (from c)) refl
    where
    by : (a : Bool) → same-point w (to c) (from c) ≡ a → along (to c) c ≡ just (from c , differ c)
    by true  e rewrite e = cong (λ u → just (u , differ c)) (same-point-is w (to c) (from c) e)
    by false e rewrite e | point-itself w (to c) = refl

  step-is : (ds : Problem w) (n : Nat) {u v : Point w} {p : Bool} → Step ds n u v p → step u (at ds n) ≡ just (v , p)
  step-is ds n (forth c a refl refl refl) rewrite a = along-from c
  step-is ds n (hence c a refl refl refl) rewrite a = along-to c

  is-step : (ds : Problem w) (n : Nat) {u v : Point w} {p : Bool} → step u (at ds n) ≡ just (v , p) → Step ds n u v p
  is-step ds n {u} {v} {p} = by (at ds n) refl
    where
    by : (c : Maybe (Atom _)) → at ds n ≡ c → step u c ≡ just (v , p) → Step ds n u v p
    by nothing  a ()
    by (just c) a h = [ (λ (e , f , d) → forth c a e f d) , (λ (e , f , d) → hence c a e f d) ]′ (along-is u c v p h)
      where
      [_,_]′ : {X Y Z : Set} → (X → Z) → (Y → Z) → X ⊎ Y → Z
      [ f , g ]′ (inl x) = f x
      [ f , g ]′ (inr y) = g y

walk-complete : (ds : Problem w) (u : Point w) (p : Bool) (ns : List Nat) {v : Point w} {q : Bool} → Walk ds u ns v q → walk ds u p ns ≡ just (v , xor p q)
walk-complete ds u p []       (refl , refl) = cong (λ r → just (u , r)) (sym (xor-false p))
walk-complete ds u p (n ∷ ns) {v} (m , a , b , s , t , refl) =
  trans (cong (λ x → walk-from ds p x ns) (step-is ds n s)) (trans (walk-complete ds m (xor p a) ns t) (cong (λ r → just (v , r)) (xor-assoc p a b)))

-- What a row says about the ends of a walk
bit : (w : Nat) → Val w → Point w → Bool
bit w θ nothing  = false
bit w θ (just x) = look w θ x

private
  at-all : (θ : Val w) (ds : Problem w) (n : Nat) (c : Atom w) → All w θ ds → at ds n ≡ just c → Sat w θ c
  at-all θ []       n       c a       ()
  at-all θ (d ∷ ds) zero    c (a , _) e = subst (Sat _ θ) (just-same e) a
  at-all θ (d ∷ ds) (suc n) c (_ , a) e = at-all θ ds n c a e

  val-bit : (θ : Val w) (f : Form w) → val w θ f ≡ xor (fst f) (bit w θ (snd f))
  val-bit θ (p , nothing) = sym (xor-false p)
  val-bit θ (p , just x)  = refl

  moved-over : (p q a b : Bool) → xor p a ≡ xor q b → b ≡ xor (xor p q) a
  moved-over p q a b e = trans (sym (xor-back q b)) (trans (cong (xor q) (sym e)) (trans (sym (xor-assoc q p a)) (cong (λ r → xor r a) (xor-comm q p))))

  ends-bits : (θ : Val w) (c : Atom w) → Sat w θ c → bit w θ (to c) ≡ xor (differ c) (bit w θ (from c))
  ends-bits {w} θ c s = moved-over (fst (fst (sides c))) (fst (snd (sides c))) _ _ (trans (sym (val-bit θ (fst (sides c)))) (trans (snd (sides-mean w θ c) s) (val-bit θ (snd (sides c)))))

  step-bits : (θ : Val w) (ds : Problem w) → All w θ ds → (n : Nat) {u v : Point w} {p : Bool} → Step ds n u v p → bit w θ v ≡ xor p (bit w θ u)
  step-bits θ ds a n (forth c e refl refl refl) = ends-bits θ c (at-all θ ds n c a e)
  step-bits θ ds a n (hence c e refl refl refl) = trans (sym (xor-back (differ c) _)) (cong (xor (differ c)) (sym (ends-bits θ c (at-all θ ds n c a e))))

walk-bits : (θ : Val w) (ds : Problem w) → All w θ ds → (u : Point w) (p : Bool) (ns : List Nat) (v : Point w) (q : Bool)
          → walk ds u p ns ≡ just (v , q) → xor q (bit w θ v) ≡ xor p (bit w θ u)
walk-bits {w} θ ds a u p []       v q e = cong (λ (x , r) → xor r (bit w θ x)) (sym (just-same e))
walk-bits {w} θ ds a u p (n ∷ ns) v q e = by (step u (at ds n)) refl e
  where
  by : (s : Maybe (Point w × Bool)) → step u (at ds n) ≡ s → walk-from ds p s ns ≡ just (v , q) → xor q (bit w θ v) ≡ xor p (bit w θ u)
  by nothing        s ()
  by (just (m , r)) s h = trans (walk-bits θ ds a m (xor p r) ns v q h)
    (trans (xor-assoc p r _) (cong (xor p) (trans (cong (xor r) (step-bits θ ds a n (is-step ds n s))) (xor-back r _))))

------------------------------------------------------------------------
-- 3. An accepted certificate: no row satisfies the conditions.

private
  closed-odd : (θ : Val w) (ds : Problem w) → All w θ ds → (ns : List Nat) (u : Point w) → closes ds ns u ≡ true → ⊥
  closed-odd {w} θ ds a ns u = by (walk ds u false ns) refl
    where
    not-self : (b : Bool) → xor true b ≡ b → ⊥
    not-self true  ()
    not-self false ()
    by : (r : Maybe (Point w × Bool)) → walk ds u false ns ≡ r → back-with-other-bit u r ≡ true → ⊥
    by nothing            e ()
    by (just (v , false)) e ()
    by (just (v , true))  e h with same-point-is w v u h
    ... | refl = not-self _ (walk-bits θ ds a u false ns v true e)

  either : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
  either true  b e = inl refl
  either false b e = inr e

check-sound : (ds : Problem w) (ns : Certificate) → check ds ns ≡ true → (θ : Val w) → All w θ ds → ⊥
check-sound ds []       () θ a
check-sound ds (n ∷ ns) e  θ a = by (at ds n) refl e
  where
  by : (c : Maybe (Atom _)) → at ds n ≡ c → check ds (n ∷ ns) ≡ true → ⊥
  by nothing  p h rewrite p = false≢true h
  by (just c) p h rewrite p = two (either (closes ds (n ∷ ns) (from c)) (closes ds (n ∷ ns) (to c)) h)
    where
    two : (closes ds (n ∷ ns) (from c) ≡ true) ⊎ (closes ds (n ∷ ns) (to c) ≡ true) → ⊥
    two (inl x) = closed-odd θ ds a (n ∷ ns) (from c) x
    two (inr x) = closed-odd θ ds a (n ∷ ns) (to c) x

-- Every closed walk with an odd number of differences is accepted.
check-complete : (ds : Problem w) (ns : List Nat) (u : Point w) → Walk ds u ns u true → check ds ns ≡ true
check-complete ds []       u (_ , ())
check-complete {w} ds (n ∷ ns) u h@(m , a , b , s , _) = by s
  where
  closed : closes ds (n ∷ ns) u ≡ true
  closed = trans (cong (back-with-other-bit u) (walk-complete ds u false (n ∷ ns) h)) (point-itself w u)
  or-right : (a : Bool) → a || true ≡ true
  or-right true  = refl
  or-right false = refl
  by : Step ds n u m a → check ds (n ∷ ns) ≡ true
  by (forth c e f _ _) rewrite e | sym f | closed = refl
  by (hence c e f _ _) rewrite e | sym f | closed = or-right _

------------------------------------------------------------------------
-- 4. The finder. Its store is CA13H's, and each of its walks leads from a defined name to its form.

forget : {n : Nat} → Found n → Maybe (Store n)
forget (cycle _)   = nothing
forget (store σ _) = just σ

private
  same-under : {n : Nat} (d : Maybe (Form n)) (v : List Nat) (r : Found n) (s : Maybe (Store n)) → forget r ≡ s → forget (under d v r) ≡ Store.with-newest d s
  same-under d v (cycle _)   s refl = refl
  same-under d v (store _ _) s refl = refl

  same-meet     : (n : Nat) (σ : Store n) (γ : Ways n) (f g : Form n) (ns : List Nat) → forget (meet n σ γ f g ns) ≡ Store.meet n σ f g
  same-meet-top : (n : Nat) (σ : Store n) (γ : Ways n) (d : Maybe (Form n)) (v : List Nat) (f g : Bool ⊎ Form n) (ns : List Nat) → forget (meet-top n σ γ d v f g ns) ≡ Store.meet-top n σ d f g
  same-meet zero    σ γ (true  , nothing) (true  , nothing) ns = refl
  same-meet zero    σ γ (false , nothing) (false , nothing) ns = refl
  same-meet zero    σ γ (true  , nothing) (false , nothing) ns = refl
  same-meet zero    σ γ (false , nothing) (true  , nothing) ns = refl
  same-meet (suc n) (σ , d) (γ , v) f g ns = same-meet-top n σ γ d v (top n f) (top n g) ns
  same-meet-top n σ γ (just h) v f g ns = same-under (just h) v (meet n σ γ (lower n h f) (lower n h g) (starting v f (ending v g ns))) _ (same-meet n σ γ (lower n h f) (lower n h g) _)
  same-meet-top n σ γ nothing  v (inr f)     (inr g)     ns = same-under nothing v (meet n σ γ f g ns) _ (same-meet n σ γ f g ns)
  same-meet-top n σ γ nothing  v (inl p)     (inr g)     ns = refl
  same-meet-top n σ γ nothing  v (inr f)     (inl q)     ns = refl
  same-meet-top n σ γ nothing  v (inl true)  (inl true)  ns = refl
  same-meet-top n σ γ nothing  v (inl false) (inl false) ns = refl
  same-meet-top n σ γ nothing  v (inl true)  (inl false) ns = refl
  same-meet-top n σ γ nothing  v (inl false) (inl true)  ns = refl

  same-all  : (n k : Nat) (σ : Store n) (γ : Ways n) (cs : Problem n) → forget (tell-all n k σ γ cs) ≡ Store.tell-all n σ cs
  same-rest : (n k : Nat) (r : Found n) (s : Maybe (Store n)) (cs : Problem n) → forget r ≡ s → forget (tell-rest n k r cs) ≡ Store.tell-rest n s cs
  same-all n k σ γ []       = refl
  same-all n k σ γ (c ∷ cs) = same-rest n (suc k) (meet n σ γ (fst (sides c)) (snd (sides c)) (k ∷ [])) _ cs (same-meet n σ γ (fst (sides c)) (snd (sides c)) (k ∷ []))
  same-rest n k (cycle _)   s cs refl = refl
  same-rest n k (store σ γ) s cs refl = same-all n k σ γ cs

same-store : (n : Nat) (ds : Problem n) → forget (seek n ds) ≡ solve n ds
same-store n ds = same-all n 0 (start n) (no-ways n) ds

-- Names of a smaller context, as points of the whole one
private
  as-point : {n w : Nat} → (Var n → Var w) → Point n → Point w
  as-point e nothing  = nothing
  as-point e (just x) = just (e x)

  itself : (u : Point w) → as-point (λ x → x) u ≡ u
  itself nothing  = refl
  itself (just x) = refl

  module _ {w : Nat} (ds : Problem w) where

    Reason : {n : Nat} → (Var (suc n) → Var w) → Maybe (Form n) → List Nat → Set
    Reason e nothing        v = ⊤
    Reason e (just (p , x)) v = Walk ds (just (e (inl tt))) v (as-point (λ y → e (inr y)) x) p

    Kept : (n : Nat) → (Var n → Var w) → Store n → Ways n → Set
    Kept zero    e σ       γ       = ⊤
    Kept (suc n) e (σ , d) (γ , v) = Kept n (λ y → e (inr y)) σ γ × Reason e d v

    Fine : (n : Nat) → (Var n → Var w) → Found n → Set
    Fine n e (cycle ns)  = Σ (Point w) λ u → Walk ds u ns u true
    Fine n e (store σ γ) = Kept n e σ γ

    -- The point and the sign of a form that `top` has looked at
    place : {n : Nat} → (Var (suc n) → Var w) → Bool ⊎ Form n → Point w
    place e (inl _) = just (e (inl tt))
    place e (inr f) = as-point (λ y → e (inr y)) (snd f)

    sign : {n : Nat} → Bool ⊎ Form n → Bool
    sign (inl p) = p
    sign (inr f) = fst f

    top-place : (n : Nat) (e : Var (suc n) → Var w) (f : Form (suc n)) → as-point e (snd f) ≡ place e (top n f)
    top-place n e (p , nothing)       = refl
    top-place n e (p , just (inl tt)) = refl
    top-place n e (p , just (inr x))  = refl

    top-sign : (n : Nat) (f : Form (suc n)) → fst f ≡ sign (top n f)
    top-sign n (p , nothing)      = refl
    top-sign n (p , just (inl _)) = refl
    top-sign n (p , just (inr x)) = refl

    module _ {n : Nat} (e : Var (suc n) → Var w) (h : Form n) (v : List Nat) (k : Reason e (just h) v) where

      starting-walk : (f : Bool ⊎ Form n) (ns : List Nat) (z : Point w) (r : Bool) → Walk ds (place e f) ns z (xor (sign f) r)
                    → Walk ds (as-point (λ y → e (inr y)) (snd (lower n h f))) (starting v f ns) z (xor (fst (lower n h f)) r)
      starting-walk (inr f) ns z r a = a
      starting-walk (inl p) ns z r a = subst (Walk ds _ (back v then ns) z) (trans (sym (xor-assoc (fst h) p r)) (cong (λ q → xor q r) (xor-comm (fst h) p))) (then-walk (back v) ns (back-walk v k) a)

      ending-walk : (g : Bool ⊎ Form n) (ns : List Nat) (z : Point w) (r : Bool) → Walk ds z ns (place e g) (xor r (sign g))
                  → Walk ds z (ending v g ns) (as-point (λ y → e (inr y)) (snd (lower n h g))) (xor r (fst (lower n h g)))
      ending-walk (inr g) ns z r a = a
      ending-walk (inl q) ns z r a = subst (Walk ds z (ns then v) _) (xor-assoc r q (fst h)) (then-walk ns v a k)

    fine-under : {n : Nat} (e : Var (suc n) → Var w) (d : Maybe (Form n)) (v : List Nat) (r : Found n) → Reason e d v → Fine n (λ y → e (inr y)) r → Fine (suc n) e (under d v r)
    fine-under e d v (cycle _)   k a = a
    fine-under e d v (store _ _) k a = a , k

    fine-meet     : (n : Nat) (e : Var n → Var w) (σ : Store n) (γ : Ways n) (f g : Form n) (ns : List Nat) → Kept n e σ γ
                  → Walk ds (as-point e (snd f)) ns (as-point e (snd g)) (xor (fst f) (fst g)) → Fine n e (meet n σ γ f g ns)
    fine-meet-top : (n : Nat) (e : Var (suc n) → Var w) (σ : Store n) (γ : Ways n) (d : Maybe (Form n)) (v : List Nat) (f g : Bool ⊎ Form n) (ns : List Nat) → Kept (suc n) e (σ , d) (γ , v)
                  → Walk ds (place e f) ns (place e g) (xor (sign f) (sign g)) → Fine (suc n) e (meet-top n σ γ d v f g ns)
    fine-meet zero    e σ γ (true  , nothing) (true  , nothing) ns k a = tt
    fine-meet zero    e σ γ (false , nothing) (false , nothing) ns k a = tt
    fine-meet zero    e σ γ (true  , nothing) (false , nothing) ns k a = nothing , a
    fine-meet zero    e σ γ (false , nothing) (true  , nothing) ns k a = nothing , a
    fine-meet (suc n) e (σ , d) (γ , v) f g ns k a = fine-meet-top n e σ γ d v (top n f) (top n g) ns k
      (subst (Walk ds (place e (top n f)) ns (place e (top n g))) (trans (cong (λ p → xor p (fst g)) (top-sign n f)) (cong (xor (sign (top n f))) (top-sign n g)))
        (subst (λ u → Walk ds u ns (place e (top n g)) _) (top-place n e f) (subst (λ u → Walk ds (as-point e (snd f)) ns u _) (top-place n e g) a)))
    fine-meet-top n e σ γ (just h) v f g ns (k , l) a = fine-under e (just h) v (meet n σ γ (lower n h f) (lower n h g) (starting v f (ending v g ns))) l
      (fine-meet n (λ y → e (inr y)) σ γ (lower n h f) (lower n h g) _ k (starting-walk e h v l f (ending v g ns) _ (fst (lower n h g)) (ending-walk e h v l g ns _ (sign f) a)))
    fine-meet-top n e σ γ nothing v (inr f)     (inr g)     ns (k , _) a = fine-under e nothing v (meet n σ γ f g ns) tt (fine-meet n (λ y → e (inr y)) σ γ f g ns k a)
    fine-meet-top n e σ γ nothing v (inl p)     (inr g)     ns (k , _) a = k , a
    fine-meet-top n e σ γ nothing v (inr f)     (inl q)     ns (k , _) a = k , subst (Walk ds _ (back ns) _) (xor-comm (fst f) q) (back-walk ns a)
    fine-meet-top n e σ γ nothing v (inl true)  (inl true)  ns (k , _) a = k , tt
    fine-meet-top n e σ γ nothing v (inl false) (inl false) ns (k , _) a = k , tt
    fine-meet-top n e σ γ nothing v (inl true)  (inl false) ns k a = _ , a
    fine-meet-top n e σ γ nothing v (inl false) (inl true)  ns k a = _ , a

    kept-start : (n : Nat) (e : Var n → Var w) → Kept n e (start n) (no-ways n)
    kept-start zero    e = tt
    kept-start (suc n) e = kept-start n (λ y → e (inr y)) , tt

    -- The conditions that are read are found in `ds` at the same places.
    Among : Nat → Problem w → Set
    Among k cs = (i : Nat) (c : Atom w) → at cs i ≡ just c → at ds (i + k) ≡ just c

    plus-suc : (i k : Nat) → i + suc k ≡ suc (i + k)
    plus-suc zero    k = refl
    plus-suc (suc i) k = cong suc (plus-suc i k)

    fine-all  : (k : Nat) (σ : Store w) (γ : Ways w) (cs : Problem w) → Among k cs → Kept w (λ x → x) σ γ → Fine w (λ x → x) (tell-all w k σ γ cs)
    fine-rest : (k : Nat) (r : Found w) (cs : Problem w) → Among k cs → Fine w (λ x → x) r → Fine w (λ x → x) (tell-rest w k r cs)
    fine-all k σ γ []       m a = a
    fine-all k σ γ (c ∷ cs) m a = fine-rest (suc k) (meet w σ γ (fst (sides c)) (snd (sides c)) (k ∷ [])) cs
      (λ i d h → trans (cong (at ds) (plus-suc i k)) (m (suc i) d h))
      (fine-meet w (λ x → x) σ γ (fst (sides c)) (snd (sides c)) (k ∷ []) a (one-step (forth c (m 0 c refl) (itself _) (itself _) refl)))
    fine-rest k (cycle ns)  cs m a = a
    fine-rest k (store σ γ) cs m a = fine-all k σ γ cs m a

    fine-seek : (cs : Problem w) → Among 0 cs → Fine w (λ x → x) (seek w cs)
    fine-seek cs m = fine-all 0 (start w) (no-ways w) cs m (kept-start w (λ x → x))

    -- The shorter walk is taken only if it is accepted.
    shorter-right : (ns : List Nat) → check ds ns ≡ true → check ds (shorter ds ns) ≡ true
    shorter-right ns h = by (check ds (less-ends ns)) refl
      where
      by : (b : Bool) → check ds (less-ends ns) ≡ b → check ds (shorter ds ns) ≡ true
      by true  e rewrite e = e
      by false e rewrite e = h

  zero-right : (i : Nat) → i + 0 ≡ i
  zero-right zero    = refl
  zero-right (suc i) = cong suc (zero-right i)

  all-of : (ds : Problem w) → Among ds 0 ds
  all-of ds i c e = trans (cong (at ds) (zero-right i)) e

  first-ones : (k : Nat) (ds : Problem w) → Among ds 0 (first k ds)
  first-ones k ds i c e = trans (cong (at ds) (zero-right i)) (by k ds i e)
    where
    by : (k : Nat) (ds : Problem _) (i : Nat) → at (first k ds) i ≡ just c → at ds i ≡ just c
    by zero    ds       i       ()
    by (suc k) []       i       ()
    by (suc k) (d ∷ ds) zero    e = e
    by (suc k) (d ∷ ds) (suc i) e = by k ds i e

  seek-right : (ds cs : Problem w) → Among ds 0 cs → (ns : List Nat) → seek w cs ≡ cycle ns → check ds (shorter ds ns) ≡ true
  seek-right {w} ds cs m ns e = let u , a = subst (Fine ds w (λ x → x)) e (fine-seek ds cs m) in shorter-right ds ns (check-complete ds ns u a)

------------------------------------------------------------------------
-- 5. Blocks

module _ {j : Nat} (b : Block j) where
  private
    n  = Block.names b
    s  = Block.selected b
    ds = Block.says b

    power-not-0 : (c : Nat) → power-of c ≡ 0 → ⊥
    power-not-0 zero    ()
    power-not-0 (suc c) e = power-not-0 c (left-0 (power-of c) e)
      where
      left-0 : (m : Nat) → m + m ≡ 0 → m ≡ 0
      left-0 zero    _ = refl
      left-0 (suc m) ()

  refuted : (ns : Certificate) → refutes b ns ≡ true → (v : Val j) → Shows b v → ⊥
  refuted ns e v (θ , a , _) = check-sound ds ns e θ a

  -- The number that CA27F computes is 0.
  refuted-count : (ns : Certificate) → refutes b ns ≡ true → tuples b ≡ 0
  refuted-count ns e rewrite snd (Store.contradiction n ds) (check-sound ds ns e) = refl

  -- What the search says is right, and one of the two always comes.
  empty-right : (ns : Certificate) → decide b ≡ empty ns → refutes b ns ≡ true
  empty-right ns = by (seek n ds) refl
    where
    just-ns : {ms : Certificate} → empty {j} ms ≡ empty ns → ms ≡ ns
    just-ns = cong λ { (empty ms) → ms ; (shows _) → ns }
    by : (r : Found n) → seek n ds ≡ r → decide b ≡ empty ns → refutes b ns ≡ true
    by (cycle ms)  e h rewrite e = subst (λ xs → check ds xs ≡ true) (just-ns h) (seek-right ds ds (all-of ds) ms e)
    by (store σ _) e h rewrite e = nope h
      where
      nope : shows (picked n j s (model n σ)) ≡ empty ns → refutes b ns ≡ true
      nope ()

  shows-right : (v : Val j) → decide b ≡ shows v → Shows b v
  shows-right v = by (seek n ds) refl
    where
    just-v : {u : Val j} → shows {j} u ≡ shows v → u ≡ v
    just-v = cong λ { (empty _) → v ; (shows u) → u }
    by : (r : Found n) → seek n ds ≡ r → decide b ≡ shows v → Shows b v
    by (cycle ms)  e h rewrite e = nope h
      where
      nope : empty (shorter ds ms) ≡ shows v → Shows b v
      nope ()
    by (store σ γ) e h rewrite e = model n σ
      , fst (subst (λ r → Exact n r (λ ρ → All n ρ ds)) (trans (sym (same-store n ds)) (cong forget e)) (solve-exact n ds) (model n σ)) (model-in n σ)
      , just-v h

  -- An empty block always has a certificate, and the search finds one.
  always-found : tuples b ≡ 0 → Σ Certificate λ ns → decide b ≡ empty ns
  always-found z = by (seek n ds) refl
    where
    by : (r : Found n) → seek n ds ≡ r → Σ Certificate λ ns → decide b ≡ empty ns
    by (cycle ms)  e rewrite e = _ , refl
    by (store σ γ) e = ⊥-elim (some (trans (sym (same-store n ds)) (cong forget e)) z)
      where
      some : solve n ds ≡ just σ → tuples b ≡ 0 → ⊥
      some h rewrite h = power-not-0 (classes n j σ (as-row n j s))

  -- With a limit: a certificate is right. `nothing` has no theorem.
  try-right : (k : Nat) (ns : Certificate) → try k b ≡ just ns → refutes b ns ≡ true
  try-right k ns = by (seek n (first k ds)) refl
    where
    by : (r : Found n) → seek n (first k ds) ≡ r → try k b ≡ just ns → refutes b ns ≡ true
    by (cycle ms)  e h rewrite e = subst (λ xs → check ds xs ≡ true) (just-same h) (seek-right ds (first k ds) (first-ones k ds) ms e)
    by (store σ _) e h rewrite e = nope h
      where
      nope : nothing ≡ just ns → refutes b ns ≡ true
      nope ()

-- Two blocks, by CA27F's joint block. Their names are kept apart there.
module _ {j : Nat} (a b : Block j) where

  nothing-shared : (ns : Certificate) → refutes (joint a b) ns ≡ true → (v : Val j) → Shows a v → Shows b v → ⊥
  nothing-shared ns e v l r = refuted (joint a b) ns e v (snd (joint-exact a b v) (l , r))

  none-in-both : (ns : Certificate) → refutes (joint a b) ns ≡ true → in-both a b ≡ 0
  none-in-both = refuted-count (joint a b)

  shared-tuple : (v : Val j) → decide (joint a b) ≡ shows v → Shows a v × Shows b v
  shared-tuple v e = fst (joint-exact a b v) (shows-right (joint a b) v e)
