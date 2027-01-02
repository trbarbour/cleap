{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38F, keys and books. A key is the same for the same members in any order (`same-key`), and it has those members (`in-place-has`). A book has
-- each key once (`collect-apart`), keeps for it the greatest number that came with it (`retained`), and has at most as many entries as certificates
-- that were looked at (`within`). A stream may be taken in two parts (`in-parts`).
module CA38F.Keys where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (choose ; _≤ᵇ_)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (everyone)
open import CA30E.Orders using (at-everyone)
open import CA30R.Ledger using (larger)
open import CA34H.Cliques using (names)
open import CA35D.Right using (All-in)
open import CA35E.Cycle using (same-var)
open import CA35E.Right using (same-var-is)
open import CA37F.Anchor using (one-of ; Found ; shares ; keep)
open import CA38F.Stream

private variable
  A B : Set
  n : Nat

no : true ≡ false → ⊥
no ()

choosing : (P : B → Set) (b : Bool) {x y : B} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
choosing P true  f g = f refl
choosing P false f g = g refl

larger-left : (a b : Nat) → a ≤ larger a b
larger-left a b = choosing (a ≤_) (a ≤ᵇ b) (is-below a b) (λ _ → ≤-refl a)
  where
  is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  is-below zero    b       _ = tt
  is-below (suc a) zero    ()
  is-below (suc a) (suc b) e = is-below a b e

larger-right : (a b : Nat) → b ≤ larger a b
larger-right a b = choosing (b ≤_) (a ≤ᵇ b) (λ _ → ≤-refl b) (is-above a b)
  where
  is-above : (a b : Nat) → (a ≤ᵇ b) ≡ false → b ≤ a
  is-above zero    b       ()
  is-above (suc a) zero    _ = tt
  is-above (suc a) (suc b) e = is-above a b e

same-itself : (w : Nat) (a : Var w) → same-var w a a ≡ true
same-itself (suc w) (inl _) = refl
same-itself (suc w) (inr a) = same-itself w a

------------------------------------------------------------------------
-- 1. Members in the order of their places

private
  is-in : (a : Var n) (bs : List (Var n)) → one-of a bs ≡ true → a ∈ bs
  is-in a []       ()
  is-in a (b ∷ bs) = choosing (λ c → c ≡ true → a ∈ (b ∷ bs)) (same-var _ a b) (λ e _ → inl (sym (same-var-is _ a b e))) (λ _ m → inr (is-in a bs m))

  found-in : (a : Var n) (bs : List (Var n)) → a ∈ bs → one-of a bs ≡ true
  found-in a (b ∷ bs) (inl e) = choosing (λ c → c ≡ true) (same-var _ a b) (λ _ → refl) (λ h → ⊥-elim (no (trans (sym (same-itself _ a)) (trans (cong (same-var _ a) (sym e)) h))))
  found-in a (b ∷ bs) (inr m) = choosing (λ c → c ≡ true) (same-var _ a b) (λ _ → refl) (λ _ → found-in a bs m)

  both-ways : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  both-ways true  b     f g = sym (f refl)
  both-ways false true  f g = g refl
  both-ways false false f g = refl

  has-only : (ps as : List (Var n)) (a : Var n) → a ∈ only-in ps as → a ∈ ps
  has-only ps (b ∷ as) a = choosing (λ q → a ∈ q → a ∈ ps) (one-of b ps) (λ { h (inl e) → subst (_∈ ps) e (is-in b ps h) ; h (inr m) → has-only ps as a m }) (λ _ → has-only ps as a)

  has-all : (ps as : List (Var n)) (a : Var n) → a ∈ ps → a ∈ as → a ∈ only-in ps as
  has-all ps (b ∷ as) a p (inl e) = choosing (a ∈_) (one-of b ps) {b ∷ only-in ps as} (λ _ → inl e) (λ h → ⊥-elim (no (trans (sym (found-in b ps (subst (_∈ ps) (sym e) p))) h)))
  has-all ps (b ∷ as) a p (inr m) = choosing (a ∈_) (one-of b ps) {b ∷ only-in ps as} (λ _ → inr (has-all ps as a p m)) (λ _ → has-all ps as a p m)

  named : (xs : Family B n) (i : Var n) → at xs i ∈ names xs
  named {n = suc n} (xs , x) (inl _) = inl refl
  named {n = suc n} (xs , x) (inr i) = inr (named xs i)

in-place-has : (ps : List (Var n)) (a : Var n) → a ∈ in-place ps ⇔ a ∈ ps
in-place-has {n} ps a = has-only ps (names (everyone n)) a , λ m → has-all ps (names (everyone n)) a m (subst (_∈ names (everyone n)) (at-everyone n a) (named (everyone n) a))

same-key : (ps qs : List (Var n)) → ((a : Var n) → a ∈ ps ⇔ a ∈ qs) → in-place ps ≡ in-place qs
same-key {n} ps qs h = go (names (everyone n))
  where
  go : (as : List (Var n)) → only-in ps as ≡ only-in qs as
  go []       = refl
  go (a ∷ as) = trans (cong (λ b → choose b (a ∷ only-in ps as) (only-in ps as)) (both-ways _ _ (λ e → found-in a qs (fst (h a) (is-in a ps e))) (λ e → found-in a ps (snd (h a) (is-in a qs e)))))
    (cong (λ bs → choose (one-of a qs) (a ∷ bs) bs) (go as))

-- So different keys are different sets of members.
one-key : (ps qs : List (Var n)) → in-place ps ≡ in-place qs → (a : Var n) → a ∈ ps → a ∈ qs
one-key ps qs e a m = fst (in-place-has qs a) (subst (a ∈_) e (snd (in-place-has ps a) m))

same-list-is : (as bs : List (Var n)) → same-list as bs ≡ true → as ≡ bs
same-list-is []       []       _ = refl
same-list-is []       (_ ∷ _)  ()
same-list-is (_ ∷ _)  []       ()
same-list-is (a ∷ as) (b ∷ bs) = choosing (λ c → c ≡ true → a ∷ as ≡ b ∷ bs) (same-var _ a b) (λ e h → joined (same-var-is _ a b e) (same-list-is as bs h)) (λ _ ())
  where
  joined : {a b : Var _} {as bs : List (Var _)} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
  joined refl refl = refl

same-list-itself : (as : List (Var n)) → same-list as as ≡ true
same-list-itself []       = refl
same-list-itself (a ∷ as) = trans (cong (λ c → choose c (same-list as as) false) (same-itself _ a)) (same-list-itself as)

------------------------------------------------------------------------
-- 2. Books

keys : Book n → List (List (Var n))
keys []            = []
keys ((k , _) ∷ b) = k ∷ keys b

Apart : List A → Set
Apart []       = ⊤
Apart (a ∷ as) = All-in (λ b → a ≡ b → ⊥) as × Apart as

private
  new-key : {P : List (Var n) → Set} (k : List (Var n)) (e : Nat) (b : Book n) → P k → All-in P (keys b) → All-in P (keys (note (k , e) b))
  new-key k e []            p _        = p , tt
  new-key {P = P} k e ((l , f) ∷ b) p (q , qs) = choosing (λ b → All-in P (keys b)) (same-list k l) {(l , larger f e) ∷ b} {(l , f) ∷ note (k , e) b} (λ _ → q , qs) (λ _ → q , new-key k e b p qs)

note-apart : (c : Certificate n) (b : Book n) → Apart (keys b) → Apart (keys (note c b))
note-apart c       []            _        = tt , tt
note-apart (k , e) ((l , f) ∷ b) (d , ds) = choosing (λ b → Apart (keys b)) (same-list k l) {(l , larger f e) ∷ b} {(l , f) ∷ note (k , e) b} (λ _ → d , ds)
  (λ h → new-key k e b (λ q → no (trans (sym (same-list-itself k)) (trans (cong (same-list k) (sym q)) h))) d , note-apart (k , e) b ds)

collect-apart : (fs : List (Found n)) (b : Book n) → Apart (keys b) → Apart (keys (collect fs b))
collect-apart []       b h = h
collect-apart (f ∷ fs) b h = collect-apart fs (note (certificate f) b) (note-apart (certificate f) b h)

-- What holds for each certificate, if it holds for the better of two with one key
module _ (P : Certificate n → Set) where

  better : (k : List (Var n)) (e f : Nat) → P (k , e) → P (k , f) → P (k , larger e f)
  better k e f p q = choosing (λ g → P (k , g)) (e ≤ᵇ f) (λ _ → q) (λ _ → p)

  note-keeps : (c : Certificate n) (b : Book n) → P c → All-in P b → All-in P (note c b)
  note-keeps c       []            p _        = p , tt
  note-keeps (k , e) ((l , f) ∷ b) p (q , qs) = choosing (All-in P) (same-list k l)
    (λ h → better l f e q (subst (λ k → P (k , e)) (same-list-is k l h) p) , qs) (λ _ → q , note-keeps (k , e) b p qs)

  collect-keeps : (fs : List (Found n)) (b : Book n) → All-in (λ f → P (certificate f)) fs → All-in P b → All-in P (collect fs b)
  collect-keeps []       b _        h = h
  collect-keeps (f ∷ fs) b (p , ps) h = collect-keeps fs (note (certificate f) b) ps (note-keeps (certificate f) b p h)

said-new : (k : List (Var n)) (e : Nat) (b : Book n) → e ≤ said k (note (k , e) b)
said-new k e []            = choosing (e ≤_) (same-list k k) {e} {0} (λ _ → ≤-refl e) (λ h → ⊥-elim (no (trans (sym (same-list-itself k)) h)))
said-new k e ((l , f) ∷ b) = choosing (λ b → e ≤ said k b) (same-list k l) {(l , larger f e) ∷ b} {(l , f) ∷ note (k , e) b}
  (λ h → subst (λ c → e ≤ choose c (larger f e) (said k b)) (sym h) (larger-right f e))
  (λ h → subst (λ c → e ≤ choose c f (said k (note (k , e) b))) (sym h) (said-new k e b))

said-more : (l : List (Var n)) (c : Certificate n) (b : Book n) → said l b ≤ said l (note c b)
said-more l c       []            = tt
said-more l (k , e) ((m , f) ∷ b) = choosing (λ b′ → said l ((m , f) ∷ b) ≤ said l b′) (same-list k m) {(m , larger f e) ∷ b} {(m , f) ∷ note (k , e) b}
  (λ _ → at-first (same-list l m) (≤-refl (said l b)) (larger-left f e)) (λ _ → at-first (same-list l m) (said-more l (k , e) b) (≤-refl f))
  where
  at-first : (c : Bool) {x y u v : Nat} → x ≤ y → u ≤ v → choose c u x ≤ choose c v y
  at-first true  p q = q
  at-first false p q = p

collect-more : (l : List (Var n)) (fs : List (Found n)) (b : Book n) → said l b ≤ said l (collect fs b)
collect-more l []       b = ≤-refl (said l b)
collect-more l (f ∷ fs) b = ≤-trans (said l b) (said l (note (certificate f) b)) (said l (collect fs (note (certificate f) b))) (said-more l (certificate f) b) (collect-more l fs (note (certificate f) b))

retained : (f : Found n) (fs : List (Found n)) (b : Book n) → f ∈ fs → shares f ≤ said (in-place (members f)) (collect fs b)
retained f (g ∷ fs) b (inl refl) = ≤-trans (shares f) (said k (note (certificate f) b)) (said k (collect fs (note (certificate f) b))) (said-new k (shares f) b) (collect-more k fs (note (certificate f) b))
  where k = in-place (members f)
retained f (g ∷ fs) b (inr m)    = retained f fs (note (certificate g) b) m

------------------------------------------------------------------------
-- 3. Parts of a stream

in-parts : (b : Nat) (fs : List (Found n)) (c : Book n) → collect (leave b fs) (collect (keep b fs) c) ≡ collect fs c
in-parts zero    fs       c = refl
in-parts (suc b) []       c = refl
in-parts (suc b) (f ∷ fs) c = in-parts b fs (note (certificate f) c)

private
  one-at-most : (c : Certificate n) (b : Book n) → size (note c b) ≤ suc (size b)
  one-at-most c       []            = tt
  one-at-most (k , e) ((l , f) ∷ b) = choosing (λ q → size q ≤ suc (suc (size b))) (same-list k l) {(l , larger f e) ∷ b} {(l , f) ∷ note (k , e) b} (λ _ → up (size b)) (λ _ → one-at-most (k , e) b)
    where
    up : (a : Nat) → a ≤ suc a
    up zero    = tt
    up (suc a) = up a

within : (b : Nat) (fs : List (Found n)) (c : Book n) → size (collect (keep b fs) c) ≤ b + size c
within zero    fs       c = ≤-refl (size c)
within (suc b) []       c = later (suc b) (size c)
  where
  later : (a d : Nat) → d ≤ a + d
  later zero    d = ≤-refl d
  later (suc a) d = ≤-trans d (a + d) (suc (a + d)) (later a d) (up (a + d))
    where
    up : (a : Nat) → a ≤ suc a
    up zero    = tt
    up (suc a) = up a
within (suc b) (f ∷ fs) c = ≤-trans (size (collect (keep b fs) (note (certificate f) c))) (b + size (note (certificate f) c)) (suc (b + size c)) (within b fs (note (certificate f) c))
  (subst (b + size (note (certificate f) c) ≤_) (next b (size c)) (shifted b (one-at-most (certificate f) c)))
  where
  next : (a d : Nat) → a + suc d ≡ suc (a + d)
  next zero    d = refl
  next (suc a) d = cong suc (next a d)
  shifted : (a : Nat) {d e : Nat} → d ≤ e → a + d ≤ a + e
  shifted zero    h = h
  shifted (suc a) h = shifted a h
