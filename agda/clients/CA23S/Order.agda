{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23S: CA21J's list of tuples as a function of its question alone. If each tuple of one
-- list is in the other, then the first list is the second with some tuples left out, in the
-- same order. The two may come from different searches, and with different other bits.
module CA23S.Order where

open import Kics.Base
open import Kics.Bag using (each ; to ; from ; ∈-each ; sym ; trans ; cong ; subst)
open import CA13H.Language using (Var ; Val ; Problem ; _is_)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA20E.Count using (Found)
open import CA21J.Tuples
open import CA23S.Lists

module _ {w : Nat} where

  decided : (Problem w → Bool) → (j : Nat) → Selection w j → Problem w → List (Val j)
  decided T zero    s       ds = only-if (T ds) (tt ∷ [])
  decided T (suc j) (s , x) ds = only-if (T ds) (each two-bits λ b → map (_, b) (decided T j s (x is b ∷ ds)))

  -- If the question says yes, there is a tuple.
  Live : (Problem w → Bool) → Set
  Live T = (j : Nat) (s : Selection w j) (ds : Problem w) → T ds ≡ true → Σ (Val j) λ v → v ∈ decided T j s ds

private
  in-map : {A B : Set} (g : A → B) (xs : List A) {y : B} → y ∈ map g xs → Σ A λ x → (x ∈ xs) × (g x ≡ y)
  in-map g (x ∷ xs) (inl e) = x , inl refl , e
  in-map g (x ∷ xs) (inr m) = let z , i , e = in-map g xs m in z , inr i , e

  to-map : {A B : Set} (g : A → B) (xs : List A) {x : A} → x ∈ xs → g x ∈ map g xs
  to-map g (x ∷ xs) (inl e) = inl (cong g e)
  to-map g (x ∷ xs) (inr m) = inr (to-map g xs m)

  if-true : {A : Set} (b : Bool) (xs : List A) {y : A} → y ∈ only-if b xs → (b ≡ true) × (y ∈ xs)
  if-true true  xs m = refl , m
  if-true false xs ()

  bit-in : (b : Bool) → b ∈ two-bits
  bit-in false = inl refl
  bit-in true  = inr (inl refl)

  yes-list : {A : Set} {b : Bool} (xs : List A) → b ≡ true → only-if b xs ≡ xs
  yes-list xs refl = refl

module _ {w : Nat} (T : Problem w → Bool) where

  private
    side : (j : Nat) → Selection w (suc j) → Problem w → Bool → List (Val (suc j))
    side j (s , x) ds b = map (_, b) (decided T j s (x is b ∷ ds))

  -- A tuple of a side is one of the whole, if the question says yes, and the other way.
  into : (j : Nat) (s : Selection w (suc j)) (ds : Problem w) → T ds ≡ true → (b : Bool) (u : Val j) → u ∈ decided T j (fst s) (snd s is b ∷ ds) → (u , b) ∈ decided T (suc j) s ds
  into j s ds t b u m = subst ((u , b) ∈_) (sym (yes-list _ t)) (from (∈-each two-bits (side j s ds)) (b , bit-in b , to-map (_, b) _ m))

  out-of : (j : Nat) (s : Selection w (suc j)) (ds : Problem w) (b : Bool) (u : Val j) → (u , b) ∈ decided T (suc j) s ds → u ∈ decided T j (fst s) (snd s is b ∷ ds)
  out-of j s ds b u m = let c , _ , i = to (∈-each two-bits (side j s ds)) (snd (if-true (T ds) _ m)) ; u′ , l , e = in-map (_, c) _ i in
    subst (λ c → u ∈ decided T j (fst s) (snd s is c ∷ ds)) (cong snd e) (subst (_∈ decided T j (fst s) (snd s is c ∷ ds)) (cong fst e) l)

  -- A tuple says that the question had the answer yes.
  asked-yes : (j : Nat) (s : Selection w j) (ds : Problem w) (v : Val j) → v ∈ decided T j s ds → T ds ≡ true
  asked-yes zero    s ds v m = fst (if-true (T ds) _ m)
  asked-yes (suc j) s ds v m = fst (if-true (T ds) _ m)

------------------------------------------------------------------------
-- The two questions can be over different other bits, but the names are the same.

part-of : {w : Nat} (T U : Problem w → Bool) → Live T → (j : Nat) (s : Selection w j) (ds : Problem w)
        → ((v : Val j) → v ∈ decided T j s ds → v ∈ decided U j s ds) → decided T j s ds ⊑ decided U j s ds
part-of T U live j s ds h = by (T ds) refl
  where
  below : (j : Nat) (s : Selection _ j) → ((v : Val j) → v ∈ decided T j s ds → v ∈ decided U j s ds) → T ds ≡ true → U ds ≡ true → decided T j s ds ⊑ decided U j s ds
  below zero    s       h t u = subst (λ xs → only-if (T ds) (tt ∷ []) ⊑ xs) (sym (yes-list (tt ∷ []) u)) (subst (_⊑ (tt ∷ [])) (sym (yes-list (tt ∷ []) t)) (keep end))
  below (suc j) (s , x) h t u = subst (λ xs → decided T (suc j) (s , x) ds ⊑ xs) (sym (yes-list _ u)) (subst (_⊑ each two-bits λ b → map (_, b) (decided U j s (x is b ∷ ds))) (sym (yes-list _ t))
    (⊑-++ (half false) (⊑-++ (half true) end)))
    where
    half : (b : Bool) → map (_, b) (decided T j s (x is b ∷ ds)) ⊑ map (_, b) (decided U j s (x is b ∷ ds))
    half b = ⊑-map (_, b) (part-of T U live j s (x is b ∷ ds) λ v m → out-of U j (s , x) ds b v (h (v , b) (into T j (s , x) ds t b v m)))
  by : (b : Bool) → T ds ≡ b → decided T j s ds ⊑ decided U j s ds
  by true  t = let v , m = live j s ds t in below j s h t (asked-yes U j s ds v (h v m))
  by false t = subst (_⊑ decided U j s ds) (sym (nothing-there j s t)) (none-of _)
    where
    no-list : {A : Set} {b : Bool} (xs : List A) → b ≡ false → only-if b xs ≡ []
    no-list xs refl = refl
    nothing-there : (j : Nat) (s : Selection _ j) → T ds ≡ false → decided T j s ds ≡ []
    nothing-there zero    s t = no-list _ t
    nothing-there (suc j) s t = no-list _ t

------------------------------------------------------------------------
-- All bit strings: the question that always says yes

strings : (w j : Nat) → Selection w j → Problem w → List (Val j)
strings w = decided λ _ → true

string-in : {w : Nat} (j : Nat) (s : Selection w j) (ds : Problem w) (v : Val j) → v ∈ strings w j s ds
string-in zero    s ds v       = inl refl
string-in (suc j) s ds (v , b) = into (λ _ → true) j s ds refl b v (string-in j (fst s) (snd s is b ∷ ds) v)

private
  size-map : {A B : Set} (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  size-++ : {A : Set} (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl

string-number : {w : Nat} (j : Nat) (s : Selection w j) (ds : Problem w) → size (strings w j s ds) ≡ twice^ j
string-number zero    s       ds = refl
string-number (suc j) (s , x) ds = trans (size-++ (side false) (side true ++ [])) (add (number false) (trans (size-++ (side true) []) (trans (zero-last _) (number true))))
  where
  side : Bool → List (Val (suc j))
  side b = map (_, b) (strings _ j s (x is b ∷ ds))
  number : (b : Bool) → size (side b) ≡ twice^ j
  number b = trans (size-map (_, b) (strings _ j s (x is b ∷ ds))) (string-number j s (x is b ∷ ds))
  zero-last : (a : Nat) → a + 0 ≡ a
  zero-last zero    = refl
  zero-last (suc a) = cong suc (zero-last a)

------------------------------------------------------------------------
-- CA21J's program is `decided`, also with more conditions behind the ones that are asked.

as-decided : (n k j : Nat) (s : Selection (k + n) j) (cs : Problem k) (ds es : Problem (k + n)) (zs : List (Found n k))
           → tuples n k j s cs (ds ++ es) zs ≡ decided (λ ds → any-left n k cs (ds ++ es) zs) j s ds
as-decided n k zero    s       cs ds es zs = refl
as-decided n k (suc j) (s , x) cs ds es zs = cong (only-if (any-left n k cs (ds ++ es) zs)) (two (one false) (cong (_++ []) (one true)))
  where
  one : (b : Bool) → map (_, b) (tuples n k j s cs (x is b ∷ (ds ++ es)) zs) ≡ map (_, b) (decided (λ ds → any-left n k cs (ds ++ es) zs) j s (x is b ∷ ds))
  one b = cong (map (_, b)) (as-decided n k j s cs (x is b ∷ ds) es zs)
  two : {A : Set} {a a′ b b′ : List A} → a ≡ a′ → b ≡ b′ → (a ++ b) ≡ (a′ ++ b′)
  two refl refl = refl
