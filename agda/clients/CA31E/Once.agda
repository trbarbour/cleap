{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31E, theorem: with the test `unasked` no question is paid twice, however the solves are
-- divided, for any members and numbers. A pair is the same question in both orders, and a triple in
-- all six. A solved pair has equal numbers in its cells, and a solved triple is stored, and both
-- stay so.
module CA31E.Once where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose ; smaller)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (same)
open import CA30R.Ledger
open import CA30R.Right using (change-cell-keeps)
open import CA30R.Spend using (Question ; pair ; triple ; open-question ; module Solve)
open import CA31E.Resume
open import CA31E.Splits using (bill ; onward-ledger)

private variable
  n : Nat
  Y : Set

-- The same members, in any order
Alike : Question n → Question n → Set
Alike (pair a b)     (pair c d)     = (pair a b ≡ pair c d) ⊎ (pair a b ≡ pair d c)
Alike (pair _ _)     (triple _ _ _) = ⊥
Alike (triple _ _ _) (pair _ _)     = ⊥
Alike (triple a b c) q@(triple _ _ _) = (triple a b c ≡ q) ⊎ ((triple a c b ≡ q) ⊎ ((triple b a c ≡ q) ⊎ ((triple b c a ≡ q) ⊎ ((triple c a b ≡ q) ⊎ (triple c b a ≡ q)))))

-- None of these is like the question.
NoneLike : Question n → List (Question n) → Set
NoneLike q []       = ⊤
NoneLike q (p ∷ ps) = (Alike q p → ⊥) × NoneLike q ps

-- Each is unlike all the later ones, read from the last one that was paid to the first.
AllUnlike : List (Question n) → Set
AllUnlike []       = ⊤
AllUnlike (q ∷ qs) = NoneLike q qs × AllUnlike qs

-- The questions that were paid, the last one first
onto : List (Question n) → List (Question n) → List (Question n)
onto []       ps = ps
onto (q ∷ qs) ps = onto qs (q ∷ ps)

private
  same-self : (a : Var n) → same a a ≡ true
  same-self {suc n} (inl _) = refl
  same-self {suc n} (inr a) = same-self a

  not-less : (m : Nat) → (m < m) ≡ true → ⊥
  not-less zero    ()
  not-less (suc m) e = not-less m e

  or-first : (b c : Bool) → b ≡ true → (b or c) ≡ true
  or-first b c e = cong (λ b → choose b true c) e

  or-second : (b c : Bool) → c ≡ true → (b or c) ≡ true
  or-second true  c e = refl
  or-second false c e = e

  both-say : (b c : Bool) → (b and-not c) ≡ true → (b ≡ true) × (c ≡ true → ⊥)
  both-say true  true  ()
  both-say true  false e = refl , λ ()
  both-say false c     ()

  changed : (f : Y → Y) (xs : Family Y n) (i : Var n) → at (change f xs i) i ≡ f (at xs i)
  changed {n = suc n} f (xs , x) (inl _) = refl
  changed {n = suc n} f (xs , x) (inr i) = changed f xs i

  cell-changed : (f : Cell n → Cell n) (t : Ledger n) (a b : Var n) → look (change-cell f t a b) a b ≡ f (look t a b)
  cell-changed f t a b = trans (cong (λ row → at row b) (changed (λ row → change f row b) t a)) (changed f (at t a) b)

-- What the ledger says of a question that has its answer
Closed : Cell n → Set
Closed c = low c ≡ high c

Has : Ledger n → Question n → Set
Has t (pair a b)     = Closed (look t a b) × Closed (look t b a)
Has t (triple a b c) = is-third a (thirds (look t b c)) ≡ true

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where

  open Solve meet number xs ns using (solved)

  private
    -- Wherever something is written, a closed cell stays closed, and a stored triple stays.
    Kept : (Cell n → Cell n) → Set
    Kept f = ((c : Cell n) → Closed c → Closed (f c)) × ((c : Cell n) (a : Var n) → is-third a (thirds c) ≡ true → is-third a (thirds (f c)) ≡ true)

    still : (f : Cell n → Cell n) → Kept f → (t : Ledger n) (a b : Var n) (p : Question n) → Has t p → Has (change-cell f t a b) p
    still f (cl , th) t a b (pair c d)     (h , h′) = closed c d h , closed d c h′
      where
      closed : (c d : Var n) → Closed (look t c d) → Closed (look (change-cell f t a b) c d)
      closed c d = change-cell-keeps (λ i j x → Closed (look t i j) → Closed x) f t a b (λ _ _ e → e) (λ e → cl (look t a b) e) c d
    still f (cl , th) t a b (triple c d e) h = change-cell-keeps (λ i j x → is-third c (thirds (look t i j)) ≡ true → is-third c (thirds x) ≡ true) f t a b (λ _ _ e → e) (th (look t a b) c) d e h

    exact-kept : (v : Nat) → Kept (λ c → cell v v (thirds c))
    exact-kept v = (λ _ _ → refl) , (λ _ _ e → e)

    stored-kept : (a : Var n) (v : Nat) → Kept (λ p → cell (low p) (high p) ((a , v) ∷ thirds p))
    stored-kept a v = (λ _ e → e) , λ c b e → or-second (same b a) (is-third b (thirds c)) e

  has-still : (t : Ledger n) (q p : Question n) → Has t p → Has (solved t q) p
  has-still t (pair a b) p h = still (λ c → cell v v (thirds c)) (exact-kept v) (change-cell (λ c → cell v v (thirds c)) t a b) b a p (still (λ c → cell v v (thirds c)) (exact-kept v) t a b p h)
    where
    v = number (meet (at xs a) (at xs b))
  has-still t (triple a b c) p h = still (λ x → cell (low x) (high x) ((a , v) ∷ thirds x)) (stored-kept a v) t b c p h
    where
    v = number (meet (meet (at xs a) (at xs b)) (at xs c))

  has-now : (t : Ledger n) (q : Question n) → Has (solved t q) q
  has-now t (pair a b) = change-cell-keeps (λ i j x → Closed (look t₁ i j) → Closed x) f t₁ b a (λ _ _ e → e) (λ _ → refl) a b (subst Closed (sym (cell-changed f t a b)) refl)
                       , subst Closed (sym (cell-changed f t₁ b a)) refl
    where
    v = number (meet (at xs a) (at xs b))
    f : Cell n → Cell n
    f c = cell v v (thirds c)
    t₁ = change-cell f t a b
  has-now t (triple a b c) = subst (λ x → is-third a (thirds x) ≡ true) (sym (cell-changed (λ x → cell (low x) (high x) ((a , v) ∷ thirds x)) t b c)) (or-first (same a a) (is-third a (thirds (look t b c))) (same-self a))
    where
    v = number (meet (meet (at xs a) (at xs b)) (at xs c))

  -- A question like one that has its answer isn't asked.
  not-again : (t : Ledger n) (q p : Question n) → unasked ns t q ≡ true → Has t p → Alike q p → ⊥
  not-again t (pair a b) p@(pair c d) u (h , h′) = λ { (inl e) → open-no (fst (subst (Has t) (sym e) (h , h′))) ; (inr e) → open-no (fst (subst (Has t) (sym e) (h′ , h))) }
    where
    open-no : Closed (look t a b) → ⊥
    open-no e = not-less (high (look t a b)) (subst (λ m → (m < high (look t a b)) ≡ true) e (fst (both-say (open-question ns t (pair a b)) false u)))
  not-again t (triple a b c) p@(triple _ _ _) u h = no
    where
    stored : (a b c : Var n) → Bool
    stored a b c = is-third a (thirds (look t b c))
    clash : answered t (triple a b c) ≡ true → ⊥
    clash = snd (both-say (open-question ns t (triple a b c)) (answered t (triple a b c)) u)
    s₁ = stored a b c
    s₂ = stored a c b
    s₃ = stored b a c
    s₄ = stored b c a
    s₅ = stored c a b
    s₆ = stored c b a
    r₅ = s₅ or s₆
    r₄ = s₄ or r₅
    r₃ = s₃ or r₄
    r₂ = s₂ or r₃
    has : {q : Question n} → q ≡ p → Has t q
    has e = subst (Has t) (sym e) h
    no : Alike (triple a b c) p → ⊥
    no (inl e)                         = clash (or-first s₁ r₂ (has e))
    no (inr (inl e))                   = clash (or-second s₁ r₂ (or-first s₂ r₃ (has e)))
    no (inr (inr (inl e)))             = clash (or-second s₁ r₂ (or-second s₂ r₃ (or-first s₃ r₄ (has e))))
    no (inr (inr (inr (inl e))))       = clash (or-second s₁ r₂ (or-second s₂ r₃ (or-second s₃ r₄ (or-first s₄ r₅ (has e)))))
    no (inr (inr (inr (inr (inl e))))) = clash (or-second s₁ r₂ (or-second s₂ r₃ (or-second s₃ r₄ (or-second s₄ r₅ (or-first s₅ s₆ (has e))))))
    no (inr (inr (inr (inr (inr e))))) = clash (or-second s₁ r₂ (or-second s₂ r₃ (or-second s₃ r₄ (or-second s₄ r₅ (or-second s₅ s₆ (has e))))))

  module _ (period : Maybe Nat) where

    open Client meet number xs ns (unasked ns) period

    AllHave : Ledger n → List (Question n) → Set
    AllHave t []       = ⊤
    AllHave t (p ∷ ps) = Has t p × AllHave t ps

    private
      all-still : (t : Ledger n) (q : Question n) (ps : List (Question n)) → AllHave t ps → AllHave (solved t q) ps
      all-still t q []       h        = tt
      all-still t q (p ∷ ps) (h , hs) = has-still t q p h , all-still t q ps hs

      none-like : (t : Ledger n) (q : Question n) (ps : List (Question n)) → unasked ns t q ≡ true → AllHave t ps → NoneLike q ps
      none-like t q []       u h        = tt
      none-like t q (p ∷ ps) u (h , hs) = not-again t q p u h , none-like t q ps u hs

    -- `ps` was paid before.
    once-more : (a : Nat) (c : Client) (ps : List (Question n)) → AllHave (ledger-of c) ps → AllUnlike ps → AllUnlike (onto (bill meet number xs ns (unasked ns) period a c) ps)
    once-more a       (done _ _)                 ps h d = d
    once-more zero    (waiting _ _ _ _ _ _ _ _)  ps h d = d
    once-more (suc a) (waiting t k e q qs rs u o) ps h d = once-more a (onward rs qs (solved t q) k e u) (q ∷ ps)
      (subst (λ t → AllHave t (q ∷ ps)) (sym (onward-ledger meet number xs ns (unasked ns) period rs qs (solved t q) k e u)) (has-now t q , all-still t q ps h)) (none-like t q ps o h , d)

    paid-once : (a : Nat) → AllUnlike (onto (bill meet number xs ns (unasked ns) period a opened) [])
    paid-once a = once-more a opened [] tt tt
