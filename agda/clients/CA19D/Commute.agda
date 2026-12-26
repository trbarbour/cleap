{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19D: hiding the local bits commutes with the caller's conditions. This is an
-- equation between answers and not only between their rows. Then the local unknowns can
-- always be removed, and what is left is the old answer, told what the alternative needs
-- of the visible bits. This holds for every answer and every alternative.
module CA19D.Commute where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import CA13H.Language using (Var; Val; Atom; _is_; _≐_; _≢_; Problem)
open import CA13H.Store
open import CA15D.Rows using (Row; map)
open import CA15D.Answer hiding (one)
open import CA15D.Exact using (pair≡)
open import CA18C.Regions using (itself; restrict; restrict-rest)
open import CA19D.Spec
open import CA19D.Hide

------------------------------------------------------------------------
-- Forms put into forms

cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
cong₂ f refl refl = refl

private
  xor-xor : (p q r : Bool) → xor (xor p q) r ≡ xor p (xor q r)
  xor-xor false q     r     = refl
  xor-xor true  false r     = refl
  xor-xor true  true  true  = refl
  xor-xor true  true  false = refl

  negated-twice : {n : Nat} (p q : Bool) (f : Form n) → negated (xor p q) f ≡ negated p (negated q f)
  negated-twice p q (r , x) = cong (_, x) (xor-xor p q r)

  put-negated : {n j : Nat} (r : Row n j) (p : Bool) (f : Form j) → put r (negated p f) ≡ negated p (put r f)
  put-negated r p (q , nothing) = refl
  put-negated r p (q , just x)  = negated-twice p q (at r x)

  at-put-all : {n j : Nat} (k : Nat) (r : Row n j) (s : Row j k) (x : Var k) → at (put-all k r s) x ≡ put r (at s x)
  at-put-all (suc k) r (s , f) (inl _) = refl
  at-put-all (suc k) r (s , f) (inr x) = at-put-all k r s x

  older-negated : {n : Nat} (p : Bool) (f : Form n) → negated p (older f) ≡ older (negated p f)
  older-negated p (q , nothing) = refl
  older-negated p (q , just x)  = refl

  at-older : {n : Nat} (k : Nat) (r : Row n k) (x : Var k) → at (older-all k r) x ≡ older (at r x)
  at-older (suc k) (r , f) (inl _) = refl
  at-older (suc k) (r , f) (inr x) = at-older k r x

put-put : {n j k : Nat} (r : Row n j) (s : Row j k) (f : Form k) → put (put-all k r s) f ≡ put r (put s f)
put-put r s (p , nothing) = refl
put-put r s (p , just x)  = trans (cong (negated p) (at-put-all _ r s x)) (sym (put-negated r p (at s x)))

put-all-put-all : {n i j : Nat} (k : Nat) (r : Row n i) (s : Row i j) (t : Row j k) → put-all k (put-all j r s) t ≡ put-all k r (put-all k s t)
put-all-put-all zero    r s t       = refl
put-all-put-all (suc k) r s (t , f) = pair≡ (put-all-put-all k r s t) (put-put r s f)

put-older : {n k : Nat} (r : Row n k) (f : Form k) → put (older-all k r) f ≡ older (put r f)
put-older r (p , nothing) = refl
put-older r (p , just x)  = trans (cong (negated p) (at-older _ r x)) (older-negated p (at r x))

at-itself : (n : Nat) (x : Var n) → at (itself n) x ≡ (false , just x)
at-itself (suc n) (inl _) = refl
at-itself (suc n) (inr x) = trans (at-older n (itself n) x) (cong older (at-itself n x))

private
  xor-false : (p : Bool) → xor p false ≡ p
  xor-false true  = refl
  xor-false false = refl

  -- A form of the older unknowns doesn't see the newest entry of a row.
  put-past : {n k : Nat} (r : Row n k) (g : Form n) (f : Form k) → put {k = suc k} (r , g) (older f) ≡ put r f
  put-past r g (p , nothing) = refl
  put-past r g (p , just x)  = refl

  put-all-past : {n j : Nat} (k : Nat) (r : Row n j) (g : Form n) (s : Row j k) → put-all k (r , g) (older-all k s) ≡ put-all k r s
  put-all-past zero    r g s       = refl
  put-all-past (suc k) r g (s , f) = pair≡ (put-all-past k r g s) (put-past r g f)

  put-all-older : {n j : Nat} (k : Nat) (r : Row n j) (s : Row j k) → put-all k (older-all j r) s ≡ older-all k (put-all k r s)
  put-all-older zero    r s       = refl
  put-all-older (suc k) r (s , f) = pair≡ (put-all-older k r s) (put-older r f)

  put-itself : (n : Nat) (f : Form n) → put (itself n) f ≡ f
  put-itself n (p , nothing) = refl
  put-itself n (p , just x)  = trans (cong (negated p) (at-itself n x)) (cong (_, just x) (xor-false p))

  put-all-itself : {n : Nat} (k : Nat) (s : Row n k) → put-all k (itself n) s ≡ s
  put-all-itself zero    s       = refl
  put-all-itself (suc k) (s , f) = pair≡ (put-all-itself k s) (put-itself _ f)

  itself-put : {n : Nat} (j : Nat) (r : Row n j) → put-all j r (itself j) ≡ r
  itself-put zero    r       = refl
  itself-put (suc j) (r , f) = pair≡ (trans (put-all-past j r f (itself j)) (itself-put j r)) refl

  under-raise : (m : Nat) {n j : Nat} (r : Row n j) → put-all j (under m r) (raise m (itself j)) ≡ raise m r
  under-raise zero    {j = j} r = itself-put j r
  under-raise (suc m) {j = j} r = trans (put-all-past j (older-all (m + j) (under m r)) _ (raise m (itself j)))
    (trans (put-all-older j (under m r) (raise m (itself j))) (cong (older-all j) (under-raise m r)))

  at-raise : (m : Nat) (j : Nat) (x : Var j) → at (raise m (itself j)) x ≡ (false , just (skip m x))
  at-raise zero    j x = at-itself j x
  at-raise (suc m) j x = trans (at-older j (raise m (itself j)) x) (cong older (at-raise m j x))

------------------------------------------------------------------------
-- 1. Conditions first and hiding then, or the other way round

map?-restrict : {i j : Nat} (h : Answer i → Answer j) (f : Atom j → Atom i) → ((c : Atom j) (a : Answer i) → map? h (refine (f c) a) ≡ refine c (h a))
              → (cs : Problem j) (a : Answer i) → map? h (restrict (map f cs) a) ≡ restrict cs (h a)
map?-restrict h f one []       a = refl
map?-restrict h f one (c ∷ cs) a = trans (by (refine (f c) a)) (cong (restrict-rest cs) (one c a))
  where
  by : (t : Maybe (Answer _)) → map? h (restrict-rest (map f cs) t) ≡ restrict-rest cs (map? h t)
  by nothing  = refl
  by (just b) = map?-restrict h f one cs b

hide-refine : (m : Nat) {j : Nat} (c : Atom j) (a : Answer (m + j)) → map? (hide m) (refine (rename (skip m) c) a) ≡ refine c (hide m a)
hide-refine m {j} c (answer n σ r) = trans (by (meet n σ (put r (fst (sides (rename (skip m) c)))) (put r (snd (sides (rename (skip m) c))))))
  (cong₂ (λ f g → with-row n R (meet n σ f g)) (left c) (right c))
  where
  R = put-all j r (raise m (itself j))
  by : (t : Maybe (Store n)) → map? (hide m) (with-row n r t) ≡ with-row n R t
  by nothing  = refl
  by (just τ) = refl
  one : (p : Bool) (x : Var j) → put r (p , just (skip m x)) ≡ put R (p , just x)
  one p x = trans (cong (put r) (sym (trans (cong (negated p) (at-raise m j x)) (cong (_, just (skip m x)) (xor-false p))))) (sym (put-put r (raise m (itself j)) (p , just x)))
  left : (c : Atom j) → put r (fst (sides (rename (skip m) c))) ≡ put R (fst (sides c))
  left (x is b) = one false x
  left (x ≐ y)  = one false x
  left (x ≢ y)  = one false x
  right : (c : Atom j) → put r (snd (sides (rename (skip m) c))) ≡ put R (snd (sides c))
  right (x is b) = refl
  right (x ≐ y)  = one false y
  right (x ≢ y)  = one true y

hide-restrict : (m : Nat) {j : Nat} (cs : Problem j) (a : Answer (m + j)) → map? (hide m) (restrict (lifted m cs) a) ≡ restrict cs (hide m a)
hide-restrict m = map?-restrict (hide m) (rename (skip m)) (hide-refine m)

------------------------------------------------------------------------
-- 2. An answer whose newest unknown is not visible

cover : {k : Nat} (b : Answer k) → Maybe (Form (private′ b)) → Answer k
cover {k} (answer n σ r) d = answer (suc n) (σ , d) (older-all k r)

private
  top-older : (n : Nat) (f : Form n) → top n (older f) ≡ inr f
  top-older n (p , nothing) = refl
  top-older n (p , just x)  = refl

  replaced-older : {n : Nat} (k : Nat) (h : Form n) (r : Row n k) → replaced k h (older-all k r) ≡ r
  replaced-older     zero    h r       = refl
  replaced-older {n} (suc k) h (r , f) = pair≡ (replaced-older k h r) (cong (lower n h) (top-older n f))

without-older : {n : Nat} (k : Nat) (r : Row n k) → without k (older-all k r) ≡ just r
without-older     zero    r       = refl
without-older {n} (suc k) (r , f) = cong₂ together (without-older k r) (top-older n f)

drop-cover : {k : Nat} (b : Answer k) (d : Maybe (Form (private′ b))) → drop (cover b d) ≡ b
drop-cover {k} (answer n σ r) (just h) = cong (answer n σ) (replaced-older k h r)
drop-cover {k} (answer n σ r) nothing with without k (older-all k r) | without-older k r
... | .(just r) | refl = refl

meet-older : (n : Nat) (σ : Store n) (d : Maybe (Form n)) (f g : Form n) → meet (suc n) (σ , d) (older f) (older g) ≡ with-newest d (meet n σ f g)
meet-older n σ nothing  f g = cong₂ (meet-top n σ nothing) (top-older n f) (top-older n g)
meet-older n σ (just h) f g = cong₂ (meet-top n σ (just h)) (top-older n f) (top-older n g)

------------------------------------------------------------------------
-- 3. An alternative on top of an answer, hidden

-- All that the alternative tells the old answer. Its local bits are gone.
told : {j : Nat} → Branch j → Answer j → Maybe (Answer j)
told {j} (branch m cs) (answer n σ r) = with-row n r (after (solve (m + j) cs) λ β → pour j (given-part m j β) r σ)

-- What the alternative leaves on top of a store τ of the old answer
topped : (m : Nat) {j n : Nat} → Store (m + j) → Row n j → Store n → Answer j
topped m {n = n} β r τ = answer (m + n) (graft m β r τ) (raise m r)

shape : {j : Nat} (b : Branch j) (n : Nat) (σ : Store n) (r : Row n j)
      → map? (hide (locals b)) (extended b (answer n σ r))
      ≡ after (solve (locals b + j) (says b)) λ β → map? (topped (locals b) β r) (pour j (given-part (locals b) j β) r σ)
shape {j} (branch m cs) n σ r = by (solve (m + j) cs)
  where
  row : put-all j (put-all (m + j) (under m r) (itself (m + j))) (raise m (itself j)) ≡ raise m r
  row = trans (put-all-put-all j (under m r) (itself (m + j)) (raise m (itself j))) (trans (cong (put-all j (under m r)) (put-all-itself j (raise m (itself j)))) (under-raise m r))
  up : (β : Store (m + j)) (t : Maybe (Store n)) → map? (hide m) (on-top n r (continue m β (itself (m + j))) t) ≡ map? (topped m β r) t
  up β nothing  = refl
  up β (just τ) = cong (λ s → just (answer (m + n) (graft m β r τ) s)) row
  by : (t : Maybe (Store (m + j))) → map? (hide m) (after (with-row″ m (itself (m + j)) t) (andThen (answer n σ r)))
     ≡ after t λ β → map? (topped m β r) (pour j (given-part m j β) r σ)
  by nothing  = refl
  by (just β) = up β (pour j (given-part m j β) r σ)

-- All local unknowns go, whatever the alternative says of them.
drops-topped : (m : Nat) {j n : Nat} (β : Store (m + j)) (r : Row n j) (τ : Store n) → drops m (topped m β r τ) ≡ answer n τ r
drops-topped zero    β       r τ = refl
drops-topped (suc m) (β , d) r τ = trans (cong (drops m) (drop-cover (topped m β r τ) (into (under m r) d))) (drops-topped m β r τ)

removal : {j : Nat} (b : Branch j) (a : Answer j) → map? (λ x → drops (locals b) (hide (locals b) x)) (extended b a) ≡ told b a
removal {j} b@(branch m cs) (answer n σ r) = trans (twice (extended b (answer n σ r))) (trans (cong (map? (drops m)) (shape b n σ r)) (by (solve (m + j) cs)))
  where
  twice : (t : Maybe (Answer (m + j))) → map? (λ x → drops m (hide m x)) t ≡ map? (drops m) (map? (hide m) t)
  twice nothing  = refl
  twice (just x) = refl
  up : (β : Store (m + j)) (t : Maybe (Store n)) → map? (drops m) (map? (topped m β r) t) ≡ with-row n r t
  up β nothing  = refl
  up β (just τ) = cong just (drops-topped m β r τ)
  by : (t : Maybe (Store (m + j))) → map? (drops m) (after t λ β → map? (topped m β r) (pour j (given-part m j β) r σ))
     ≡ with-row n r (after t λ β → pour j (given-part m j β) r σ)
  by nothing  = refl
  by (just β) = up β (pour j (given-part m j β) r σ)

-- So nothing is left of them: the answer has as many private unknowns as before.
as-before : {j : Nat} (b : Branch j) (a : Answer j) → map? private′ (told b a) ≡ map? (λ _ → private′ a) (told b a)
as-before {j} (branch m cs) (answer n σ r) = by (after (solve (m + j) cs) λ β → pour j (given-part m j β) r σ)
  where
  by : (t : Maybe (Store n)) → map? private′ (with-row n r t) ≡ map? (λ _ → n) (with-row n r t)
  by nothing  = refl
  by (just τ) = refl

------------------------------------------------------------------------
-- 4. Conditions can also come when the unknowns are gone

private
  -- A condition on the visible bits reaches the old store, and leaves what is on top of it.
  meet-topped : (m : Nat) {j n : Nat} (β : Store (m + j)) (r : Row n j) (τ : Store n) (f g : Form j)
              → meet (m + n) (graft m β r τ) (put (raise m r) f) (put (raise m r) g) ≡ map? (graft m β r) (meet n τ (put r f) (put r g))
  meet-topped zero    {n = n} β       r τ f g = same (meet n τ (put r f) (put r g))
    where
    same : (t : Maybe (Store n)) → t ≡ map? (λ τ → τ) t
    same nothing  = refl
    same (just τ) = refl
  meet-topped (suc m) {n = n} (β , d) r τ f g =
    trans (cong₂ (meet (suc (m + n)) (graft m β r τ , d′)) (put-older (raise m r) f) (put-older (raise m r) g))
      (trans (meet-older (m + n) (graft m β r τ) d′ (put (raise m r) f) (put (raise m r) g))
        (trans (cong (with-newest d′) (meet-topped m β r τ f g)) (by (meet n τ (put r f) (put r g)))))
    where
    d′ = into (under m r) d
    by : (t : Maybe (Store n)) → with-newest d′ (map? (graft m β r) t) ≡ map? (graft (suc m) (β , d) r) t
    by nothing  = refl
    by (just τ) = refl

-- Any conditions, from an answer of this form
drops-restrict : (m : Nat) {j n : Nat} (β : Store (m + j)) (r : Row n j) (τ : Store n) (cs : Problem j)
               → map? (drops m) (restrict cs (topped m β r τ)) ≡ restrict cs (answer n τ r)
drops-restrict m β r τ []       = cong just (drops-topped m β r τ)
drops-restrict m {j} {n} β r τ (c ∷ cs) = trans (cong (λ t → map? (drops m) (restrict-rest cs (with-row (m + n) (raise m r) t))) (meet-topped m β r τ (fst (sides c)) (snd (sides c))))
  (by (meet n τ (put r (fst (sides c))) (put r (snd (sides c)))))
  where
  by : (t : Maybe (Store n)) → map? (drops m) (restrict-rest cs (with-row (m + n) (raise m r) (map? (graft m β r) t))) ≡ restrict-rest cs (with-row n r t)
  by nothing   = refl
  by (just τ′) = drops-restrict m β r τ′ cs

-- Conditions before the local bits are hidden, or after their unknowns are removed
removal-restrict : {j : Nat} (b : Branch j) (a : Answer j) (cs : Problem j)
  → map? (λ x → drops (locals b) (hide (locals b) x)) (after (extended b a) (restrict (lifted (locals b) cs))) ≡ after (told b a) (restrict cs)
removal-restrict {j} b@(branch m cs′) (answer n σ r) cs = trans (turn (extended b (answer n σ r))) (trans (cong (λ t → map? (drops m) (after t (restrict cs))) (shape b n σ r)) (by (solve (m + j) cs′)))
  where
  turn : (t : Maybe (Answer (m + j))) → map? (λ x → drops m (hide m x)) (after t (restrict (lifted m cs))) ≡ map? (drops m) (after (map? (hide m) t) (restrict cs))
  turn nothing  = refl
  turn (just x) = trans (two (restrict (lifted m cs) x)) (cong (map? (drops m)) (hide-restrict m cs x))
    where
    two : (t : Maybe (Answer (m + j))) → map? (λ x → drops m (hide m x)) t ≡ map? (drops m) (map? (hide m) t)
    two nothing  = refl
    two (just x) = refl
  up : (β : Store (m + j)) (t : Maybe (Store n)) → map? (drops m) (after (map? (topped m β r) t) (restrict cs)) ≡ after (with-row n r t) (restrict cs)
  up β nothing  = refl
  up β (just τ) = drops-restrict m β r τ cs
  by : (t : Maybe (Store (m + j))) → map? (drops m) (after (after t λ β → map? (topped m β r) (pour j (given-part m j β) r σ)) (restrict cs))
     ≡ after (with-row n r (after t λ β → pour j (given-part m j β) r σ)) (restrict cs)
  by nothing  = refl
  by (just β) = up β (pour j (given-part m j β) r σ)
