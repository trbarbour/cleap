{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, what the text fixes. For every owner, limit on the length and text:
--
--   `own`, `only-own`   an owner's own text is admitted, and no other text is;
--   `one-text`          two places with one text have the same owner, first limit and number;
--   `one-changed`, `two-exchanged`   a text that differs from an admitted one in one symbol,
--                       or by two neighbours that changed places, isn't admitted. This holds
--                       for each owner and each way to name the first limit.
module Saved.HeaderRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Agda.Builtin.Nat using (_==_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol; read; write; same; same-text; same-itself; same-number; itself; written; read-back)
open import Saved.Check as Check using (run; closing; closed; closed-is-1)
open import Saved.Header

private
  parts : {f T f′ T′ : Nat} → admitted f T ≡ admitted f′ T′ → (f ≡ f′) × (T ≡ T′)
  parts e = cong first-of e , cong number-of e
    where
    first-of number-of : Admitted → Nat
    first-of (admitted f _) = f
    first-of (refused _)    = 0
    number-of (admitted _ T) = T
    number-of (refused _)    = 0

  ++-assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  after-is : (ms ns : List Nat) → after ms (ms ++ ns) ≡ ns
  after-is []       ns = refl
  after-is (m ∷ ms) ns = after-is ms ns

  +-0 : (n k : Nat) → n ≡ suc k + n → ⊥
  +-0 (suc n) k e = +-0 n k (trans (cong pred e) (shift k n))
    where
    pred : Nat → Nat
    pred zero    = zero
    pred (suc n) = n
    shift : (k n : Nat) → k + suc n ≡ suc (k + n)
    shift zero    n = refl
    shift (suc k) n = cong suc (shift k n)

  length-++ : (xs ys : List Nat) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

  head : List Nat → Nat
  head []      = 0
  head (x ∷ _) = x
  tail : List Nat → List Nat
  tail []       = []
  tail (_ ∷ xs) = xs

  -- Two lists with ends of one length.
  ends-apart : (xs ys zs ws : List Nat) → length zs ≡ length ws → xs ++ zs ≡ ys ++ ws → (xs ≡ ys) × (zs ≡ ws)
  ends-apart []       []       zs ws l e = refl , e
  ends-apart []       (y ∷ ys) zs ws l e = ⊥-elim (+-0 (length ws) (length ys) (trans (sym l) (trans (cong length e) (cong suc (length-++ ys ws)))))
  ends-apart (x ∷ xs) []       zs ws l e = ⊥-elim (+-0 (length zs) (length xs) (trans l (trans (cong length (sym e)) (cong suc (length-++ xs zs)))))
  ends-apart (x ∷ xs) (y ∷ ys) zs ws l e = let p , q = ends-apart xs ys zs ws l (cong tail e) in join (cong head e) p , q
    where
    join : x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    join p q = trans (cong (_∷ xs) p) (cong (y ∷_) q)

private
  check : Owner → (f T : Nat) → Nat
  check o f T = closing (run 0 (write (belongs-to o ++ f ∷ T ∷ [])))

-- The numbers of a text.
saved-read : (o : Owner) (f T : Nat) → read (save o f T) ≡ belongs-to o ++ (f ∷ T ∷ check o f T ∷ [])
saved-read o f T = trans (written (belongs-to o ++ f ∷ T ∷ []) (write (check o f T ∷ [])))
  (trans (cong ((belongs-to o ++ f ∷ T ∷ []) ++_) (read-back (check o f T ∷ []))) (++-assoc (belongs-to o) (f ∷ T ∷ []) (check o f T ∷ [])))

one-text : (o o′ : Owner) (f T f′ T′ : Nat) → save o f T ≡ save o′ f′ T′ → (o ≡ o′) × ((f ≡ f′) × (T ≡ T′))
one-text o o′ f T f′ T′ e = by (ends-apart (belongs-to o) (belongs-to o′) (f ∷ T ∷ check o f T ∷ []) (f′ ∷ T′ ∷ check o′ f′ T′ ∷ []) refl
    (trans (sym (saved-read o f T)) (trans (cong read e) (saved-read o′ f′ T′))))
  where
  by : (belongs-to o ≡ belongs-to o′) × ((f ∷ T ∷ check o f T ∷ []) ≡ (f′ ∷ T′ ∷ check o′ f′ T′ ∷ [])) → (o ≡ o′) × ((f ≡ f′) × (T ≡ T′))
  same-owner : program o ≡ program o′ → inputs o ≡ inputs o′ → o ≡ o′
  same-owner p i = trans (cong (λ n → owner n (inputs o)) p) (cong (owner (program o′)) i)
  by (a , b) = same-owner (cong (λ ns → head (tail (tail ns))) a) (cong (λ ns → tail (tail (tail ns))) a) , (cong head b , cong (λ ns → head (tail ns)) b)

private
  short : (limit : Nat) (w : First) (o : Owner) (text : List Symbol) → within limit text ≡ true → admit limit w o text ≡ compared w o text (read text) (after (belongs-to o) (read text))
  short limit w o text e with within limit text
  ... | true = refl

  its-place : (w : First) (o : Owner) (f T c : Nat) (text : List Symbol) (ns : List Nat) → same (save o f T) text ≡ true → compared w o text ns (f ∷ T ∷ c ∷ []) ≡ limited w f T
  its-place w o f T c text ns e with same (save o f T) text
  ... | true = refl

  its-first : (f T : Nat) → limited (exactly f) f T ≡ admitted f T
  its-first f T with f == f | itself f
  ... | true | _ = refl

-- A place's own text, if it isn't too long.
own : (limit : Nat) (w : First) (o : Owner) (f T : Nat) → within limit (save o f T) ≡ true → admit limit w o (save o f T) ≡ limited w f T
own limit w o f T s = trans (short limit w o text s)
  (trans (cong (compared w o text (read text)) (trans (cong (after (belongs-to o)) (saved-read o f T)) (after-is (belongs-to o) (f ∷ T ∷ check o f T ∷ []))))
    (its-place w o f T (check o f T) text (read text) (same-itself text)))
  where text = save o f T

own-exactly : (limit : Nat) (o : Owner) (f T : Nat) → within limit (save o f T) ≡ true → admit limit (exactly f) o (save o f T) ≡ admitted f T
own-exactly limit o f T s = trans (own limit (exactly f) o f T s) (its-first f T)

private
  limited-is : (w : First) (f T : Nat) {g U : Nat} → limited w f T ≡ admitted g U → (f ≡ g) × (T ≡ U)
  limited-is as-stored   f T e = parts e
  limited-is (exactly h) f T e with h == f
  limited-is (exactly h) f T e  | true  = parts e
  limited-is (exactly h) f T () | false

  from-compared : (w : First) (o : Owner) (text : List Symbol) (ns rest : List Nat) {f T : Nat} → compared w o text ns rest ≡ admitted f T → text ≡ save o f T
  from-compared w o text ns (f ∷ T ∷ c ∷ []) e with same (save o f T) text | same-text (save o f T) text
  from-compared w o text ns (f ∷ T ∷ c ∷ []) () | false | _
  from-compared w o text ns (f ∷ T ∷ c ∷ []) e  | true  | h = let p , r = limited-is w f T e in trans (sym (h refl)) (trans (cong (λ f → save o f T) p) (cong (save o _) r))
  from-compared w o text ns [] ()
  from-compared w o text ns (_ ∷ []) ()
  from-compared w o text ns (_ ∷ _ ∷ []) ()
  from-compared w o text ns (_ ∷ _ ∷ _ ∷ _ ∷ _) ()

only-own : (limit : Nat) (w : First) (o : Owner) (text : List Symbol) {f T : Nat} → admit limit w o text ≡ admitted f T → text ≡ save o f T
only-own limit w o text e with within limit text
only-own limit w o text e  | true  = from-compared w o text (read text) (after (belongs-to o) (read text)) e
only-own limit w o text () | false

-- The caller's own first limit, if it named one.
as-wanted : (limit g : Nat) (o : Owner) (text : List Symbol) {f T : Nat} → admit limit (exactly g) o text ≡ admitted f T → g ≡ f
as-wanted limit g o text e with within limit text
as-wanted limit g o text () | false
as-wanted limit g o text e  | true = by (after (belongs-to o) (read text)) e
  where
  by : (rest : List Nat) {f T : Nat} → compared (exactly g) o text (read text) rest ≡ admitted f T → g ≡ f
  by (f ∷ T ∷ c ∷ []) e with same (save o f T) text
  by (f ∷ T ∷ c ∷ []) () | false
  by (f ∷ T ∷ c ∷ []) e  | true with g == f | same-number g f
  by (f ∷ T ∷ c ∷ []) e  | true | true  | h = trans (h refl) (fst (parts e))
  by (f ∷ T ∷ c ∷ []) () | true | false | _
  by [] ()
  by (_ ∷ []) ()
  by (_ ∷ _ ∷ []) ()
  by (_ ∷ _ ∷ _ ∷ _ ∷ _) ()

----------------------------------------------------------------------
-- Damage

private
  gives-1 : (limit : Nat) (w : First) (o : Owner) (text : List Symbol) {f T : Nat} → admit limit w o text ≡ admitted f T → run 0 text ≡ 1
  gives-1 limit w o text {f} {T} e = trans (cong (run 0) (only-own limit w o text e)) (closed-is-1 (write (belongs-to o ++ f ∷ T ∷ [])))

one-changed : (limit limit′ : Nat) (w w′ : First) (o o′ : Owner) (cs ds : List Symbol) (c d : Symbol) {f T f′ T′ : Nat}
            → admit limit w o (cs ++ c ∷ ds) ≡ admitted f T → admit limit′ w′ o′ (cs ++ d ∷ ds) ≡ admitted f′ T′ → c ≡ d
one-changed limit limit′ w w′ o o′ cs ds c d e e′ = Check.one-changed cs ds c d (trans (gives-1 limit w o (cs ++ c ∷ ds) e) (sym (gives-1 limit′ w′ o′ (cs ++ d ∷ ds) e′)))

two-exchanged : (limit limit′ : Nat) (w w′ : First) (o o′ : Owner) (cs ds : List Symbol) (c d : Symbol) {f T f′ T′ : Nat}
              → admit limit w o (cs ++ c ∷ d ∷ ds) ≡ admitted f T → admit limit′ w′ o′ (cs ++ d ∷ c ∷ ds) ≡ admitted f′ T′ → c ≡ d
two-exchanged limit limit′ w w′ o o′ cs ds c d e e′ = Check.two-exchanged cs ds c d (trans (gives-1 limit w o (cs ++ c ∷ d ∷ ds) e) (sym (gives-1 limit′ w′ o′ (cs ++ d ∷ c ∷ ds) e′)))
