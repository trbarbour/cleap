{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38F, the members with the largest numbers. CA37F's `largest-of` takes `m` of them for an anchor. No other choice of up to `m` of these
-- members has a greater sum (`largest-best`). That is about the numbers that are READ. If one is unknown, and read as 0, another choice may be
-- better in truth, and nothing here says otherwise.
module CA38F.Largest where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; choose ; _<_ ; +-mono ; reflexive)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA35D.Right using (Picked ; All-in)
open import CA37F.Anchor
open import CA38F.Stream

private variable
  n : Nat

-- What holds for all entries holds for those that are taken.
kept : {P : Entry n → Set} (m : Nat) (es : List (Entry n)) → All-in P es → All-in P (keep m es)
kept zero    es       h        = tt
kept (suc m) []       h        = tt
kept (suc m) (e ∷ es) (p , ps) = p , kept m es ps

all-put : {P : Entry n → Set} (m : Nat) (e : Entry n) (es : List (Entry n)) → P e → All-in P es → All-in P (put m e es)
all-put zero    e       _              p h        = tt
all-put (suc m) e       []             p h        = p , tt
all-put {P = P} (suc m) (v , b) ((w , c) ∷ es) p (q , qs) = by (w < v)
  where
  by : (d : Bool) → All-in P (placed m (v , b) (w , c) es d)
  by true  = p , kept m _ (q , qs)
  by false = q , all-put m (v , b) es p qs

private
  less-is : (a b : Nat) → (a < b) ≡ true → a ≤ b
  less-is a       zero    ()
  less-is zero    (suc b) _ = tt
  less-is (suc a) (suc b) e = less-is a b e

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    _ = tt
  not-less zero    (suc b) ()
  not-less (suc a) (suc b) e = not-less a b e

  -- The largest first
  Falling : List (Entry n) → Set
  Falling []             = ⊤
  Falling ((w , _) ∷ es) = All-in (λ e → fst e ≤ w) es × Falling es

  looser : (w v : Nat) (es : List (Entry n)) → w ≤ v → All-in (λ e → fst e ≤ w) es → All-in (λ e → fst e ≤ v) es
  looser w v []             h _        = tt
  looser w v ((u , _) ∷ es) h (p , ps) = ≤-trans u w v p h , looser w v es h ps

  falling-kept : (m : Nat) (es : List (Entry n)) → Falling es → Falling (keep m es)
  falling-kept zero    es       h        = tt
  falling-kept (suc m) []       h        = tt
  falling-kept (suc m) (e ∷ es) (p , ps) = kept m es p , falling-kept m es ps

  falling-put : (m : Nat) (e : Entry n) (es : List (Entry n)) → Falling es → Falling (put m e es)
  falling-put zero    e       _              h        = tt
  falling-put (suc m) e       []             h        = tt , tt
  falling-put (suc m) (v , b) ((w , c) ∷ es) (q , qs) = by (w < v) refl
    where
    by : (d : Bool) → (w < v) ≡ d → Falling (placed m (v , b) (w , c) es d)
    by true  e = kept m _ (less-is w v e , looser w v es (less-is w v e) q) , falling-kept m _ (q , qs)
    by false e = all-put m (v , b) es (not-less w v e) q , falling-put m (v , b) es qs

  -- The sum of the first k
  first : Nat → List (Entry n) → Nat
  first k es = all-values (keep k es)

  first-kept : (k m : Nat) (es : List (Entry n)) → k ≤ m → first k (keep m es) ≡ first k es
  first-kept zero    m       es       h = refl
  first-kept (suc k) zero    es       ()
  first-kept (suc k) (suc m) []       h = refl
  first-kept (suc k) (suc m) ((v , _) ∷ es) h = cong (v +_) (first-kept k m es h)

  -- One more of a falling list is at most its largest.
  one-further : (k v : Nat) (es : List (Entry n)) → All-in (λ e → fst e ≤ v) es → Falling es → first (suc k) es ≤ v + first k es
  one-further k       v []             _       _       = tt
  one-further zero    v ((w , _) ∷ es) (p , _) _       = +-mono w v 0 0 p tt
  one-further (suc k) v ((w , _) ∷ es) (p , ps) (q , qs) =
    subst (w + first (suc k) es ≤_) (arrange (w ∷ v ∷ first k es ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl)
      (+-mono w w (first (suc k) es) (v + first k es) (≤-refl w) (one-further k v es ps qs))

  -- With one more put in, the first k have at least as much as before,
  put-more : (m : Nat) (e : Entry n) (es : List (Entry n)) (k : Nat) → k ≤ m → Falling es → first k es ≤ first k (put m e es)
  put-more m       e       es             zero    h _ = tt
  put-more zero    e       es             (suc k) () _
  put-more (suc m) (v , b) []             (suc k) h _ = tt
  put-more (suc m) (v , b) ((w , c) ∷ es) (suc k) h (q , qs) = by (w < v) refl
    where
    by : (d : Bool) → (w < v) ≡ d → first (suc k) ((w , c) ∷ es) ≤ first (suc k) (placed m (v , b) (w , c) es d)
    by true  e = subst (λ s → first (suc k) ((w , c) ∷ es) ≤ v + s) (sym (first-kept k m ((w , c) ∷ es) h))
      (one-further k v ((w , c) ∷ es) (less-is w v e , looser w v es (less-is w v e) q) (q , qs))
    by false e = +-mono w w (first k es) (first k (put m (v , b) es)) (≤-refl w) (put-more m (v , b) es k h qs)

  -- and at least as much as the new one with the first k - 1.
  put-there : (m : Nat) (v : Nat) (b : Var n) (es : List (Entry n)) (k : Nat) → suc k ≤ m → Falling es → v + first k es ≤ first (suc k) (put m (v , b) es)
  put-there zero    v b es             k       () _
  put-there (suc m) v b []             zero    h _ = ≤-refl (v + 0)
  put-there (suc m) v b []             (suc k) h _ = ≤-refl (v + 0)
  put-there (suc m) v b ((w , c) ∷ es) k h (q , qs) = by (w < v) refl
    where
    by : (d : Bool) → (w < v) ≡ d → v + first k ((w , c) ∷ es) ≤ first (suc k) (placed m (v , b) (w , c) es d)
    by true  e = reflexive (cong (v +_) (sym (first-kept k m ((w , c) ∷ es) h)))
    by false e = on k h
      where
      on : (k : Nat) → k ≤ m → v + first k ((w , c) ∷ es) ≤ w + first k (put m (v , b) es)
      on zero    h = +-mono v w 0 0 (not-less w v e) tt
      on (suc k) h = subst (_≤ w + first (suc k) (put m (v , b) es)) (arrange (w ∷ v ∷ first k es ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl)
        (+-mono w w (v + first k es) (first (suc k) (put m (v , b) es)) (≤-refl w) (put-there m v b es k h qs))

-- What stands first is CA37F's choice.
top-is : (m : Nat) (r : Var n → Nat) (bs : List (Var n)) → top (ranked m (entries r bs)) ≡ largest-of m r bs
top-is m r []       = refl
top-is m r (b ∷ bs) = cong (put m (r b , b)) (top-is m r bs)

private
  top-falls : (m : Nat) (es : List (Entry n)) → Falling (top (ranked m es))
  top-falls m []       = tt
  top-falls m (e ∷ es) = falling-put m e (top (ranked m es)) (top-falls m es)

top-best : (m : Nat) (es cs : List (Entry n)) → Picked cs es → size cs ≤ m → all-values cs ≤ all-values (keep (size cs) (top (ranked m es)))
top-best m es             []             p              h = tt
top-best m []             (c ∷ cs)       ()             h
top-best m ((v , b) ∷ es) (c ∷ cs) (inl (refl , p)) h =
  ≤-trans (v + all-values cs) (v + first (size cs) (top (ranked m es))) (first (suc (size cs)) (put m (v , b) (top (ranked m es))))
    (+-mono v v (all-values cs) (first (size cs) (top (ranked m es))) (≤-refl v) (top-best m es cs p (≤-trans (size cs) (suc (size cs)) m (up (size cs)) h)))
    (put-there m v b (top (ranked m es)) (size cs) h (top-falls m es))
  where
  up : (a : Nat) → a ≤ suc a
  up zero    = tt
  up (suc a) = up a
top-best m (e ∷ es)       (c ∷ cs) (inr p)          h =
  ≤-trans (all-values (c ∷ cs)) (first (suc (size cs)) (top (ranked m es))) (first (suc (size cs)) (put m e (top (ranked m es))))
    (top-best m es (c ∷ cs) p h) (put-more m e (top (ranked m es)) (suc (size cs)) h (top-falls m es))

-- For the landed function: no choice of so many of these members has more than it takes.
largest-best : (m : Nat) (r : Var n → Nat) (bs : List (Var n)) (cs : List (Entry n)) → Picked cs (entries r bs) → size cs ≤ m →
               all-values cs ≤ all-values (keep (size cs) (largest-of m r bs))
largest-best m r bs cs p h = subst (λ es → all-values cs ≤ all-values (keep (size cs) es)) (top-is m r bs) (top-best m (entries r bs) cs p h)
