{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26J, what the rules of a search forbid. A session holds subtrees, and each that
-- waits for the next round counts twice, for its two sides. An answer uses one up. A silent
-- transition adds one at the most. So a search can't give answers faster than it has put
-- subtrees aside, and a word with an answer too early isn't met near the beginning.
module CA26J.Owed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; length)
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA11J.Rounds
open import CA11J.RoundsStores using (Keeping; SessionIn; more-in; by-rounds-in)
open import CA11J.RoundsStoresCertified using (more-alike; opened-alike-in)
open import CA19J.Runs using (stepped; stepped-+; +-suc; ≤-trans)
open import CA20J.Checkpoint using (to-the-last)
open import CA23C.Trace using (Trace; ended; going; silent; yields; add; trace)
open import CA24C.Exact using (notes-alike)
open import CA24C.Observed using (notes)

private variable
  A : Set

held : Session A → Nat
held (session ps ws) = length ps + (length ws + length ws)

-- Notes that c subtrees allow. While the search isn't over there is one at least.
Allowed : Nat → Trace A → Set
Allowed c       ended        = ⊤
Allowed c       going        = 1 ≤ c
Allowed c       (silent t)   = (1 ≤ c) × Allowed (suc c) t
Allowed zero    (yields _ _) = ⊥
Allowed (suc c) (yields _ t) = Allowed c t

private
  up : (a b : Nat) → a ≤ b → a ≤ suc b
  up = ≤-suc

  +0 : (m : Nat) → m + 0 ≡ m
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  -- A new round: two items for each subtree that waited.
  opened-many : (g : Nat) (ws : List (Waiting A)) (k : List (Item A)) → length (Keep.opened g ws k) ≡ (length ws + length ws) + length k
  opened-many g []                   k = refl
  opened-many g (waits δ i l r ∷ ws) k = trans (opened-many g ws _) (trans (+-suc (n + n) (suc (length k))) (cong suc (trans (+-suc (n + n) (length k)) (cong (_+ length k) (sym (+-suc n n))))))
    where n = length ws

  round-is : (ws : List (Waiting A)) → held (session (Keep.opened 0 ws []) []) ≡ held (session [] ws)
  round-is ws = trans (+0 _) (trans (opened-many 0 ws []) (+0 _))

  -- One transition of a session: silent, with one subtree more at the most, or an answer.
  data Step (x : Session A) : Set where
    over  : trace 0 x ≡ ended → ((q : Nat) → trace q x ≡ ended) → stepped 1 x ≡ ([] , x) → Step x
    quiet : (y : Session A) → held y ≤ suc (held x) → 1 ≤ held x → trace 0 x ≡ going → ((q : Nat) → trace (suc q) x ≡ silent (trace q y)) → snd (stepped 1 x) ≡ y → Step x
    gives : (v : A) (y : Session A) → suc (held y) ≡ held x → trace 0 x ≡ going → ((q : Nat) → trace (suc q) x ≡ yields v (trace q y)) → snd (stepped 1 x) ≡ y → Step x

  step : (x : Session A) → Step x
  step (session [] [])                       = over refl (λ q → refl) refl
  step (session [] ws@(_ ∷ _))               = quiet _ (subst (_≤ suc (held (session [] ws))) (sym (round-is ws)) (up (held (session [] ws)) (held (session [] ws)) (≤-refl (held (session [] ws))))) tt refl (λ q → refl) refl
  step (session (item n δ (ret v) ∷ p) ws)   = gives v (session p ws) refl refl (λ q → refl) refl
  step (session (item n δ fail ∷ p) ws)      = quiet (session p ws) (up m (suc m) (up m m (≤-refl m))) tt refl (λ q → refl) refl
    where m = held (session p ws)
  step (session (item n δ (choice i l r) ∷ p) ws) = by (decided i δ) n refl refl
    where
    x = session (item n δ (choice i l r) ∷ p) ws
    m = held (session p ws)
    after : Maybe Bool → Session _
    after d = snd (paused (Keep.search′ 0 (Keep.advanceC d [] ws n δ i l r p)))
    to : (d : Maybe Bool) → decided i δ ≡ d → fst (paused (Keep.search′ 0 (Keep.advanceC d [] ws n δ i l r p))) ≡ [] → held (after d) ≤ suc (suc m) → Step x
    to d e s b = quiet (after d) b tt refl
      (λ q → trans (cong (λ d → add (fst (paused (Keep.search′ 0 (Keep.advanceC d [] ws n δ i l r p)))) (trace q (after d))) e) (cong (λ vs → add vs (trace q (after d))) s)) (cong after e)
    by : (d : Maybe Bool) (k : Nat) → decided i δ ≡ d → n ≡ k → Step x
    by (just false) k       e _    = to (just false) e refl (up (suc m) (suc m) (≤-refl m))
    by (just true)  k       e _    = to (just true) e refl (up (suc m) (suc m) (≤-refl m))
    by nothing      zero    e refl = to nothing e refl (subst (_≤ suc (suc m)) (sym waits-twice) (≤-refl m))
      where
      waits-twice : length p + (suc (length ws) + suc (length ws)) ≡ suc (suc m)
      waits-twice = trans (cong (length p +_) (cong suc (+-suc (length ws) (length ws)))) (trans (+-suc (length p) _) (cong suc (+-suc (length p) _)))
    by nothing      (suc k) e refl = to nothing e refl (≤-refl m)

  spend : (c m : Nat) (v : A) (t : Trace A) → suc m ≤ c → ((c : Nat) → m ≤ c → Allowed c t) → Allowed c (yields v t)
  spend zero    m v t () f
  spend (suc c) m v t l  f = f c l

-- Whatever a session shows is allowed by what it holds.
allowed : (q : Nat) (x : Session A) (c : Nat) → held x ≤ c → Allowed c (trace q x)
allowed q x c l = by q (step x)
  where
  by : (q : Nat) → Step x → Allowed c (trace q x)
  by q       (over _ e _)             = subst (Allowed c) (sym (e q)) tt
  by zero    (quiet y _ one e _ _)    = subst (Allowed c) (sym e) (≤-trans 1 (held x) c one l)
  by zero    (gives v y h e _ _)      = subst (Allowed c) (sym e) (≤-trans 1 (held x) c (subst (1 ≤_) h tt) l)
  by (suc q) (quiet y b one _ e _)    = subst (Allowed c) (sym (e q)) (≤-trans 1 (held x) c one l , allowed q y (suc c) (≤-trans (held y) (suc (held x)) (suc c) b l))
  by (suc q) (gives v y h _ e _)      = subst (Allowed c) (sym (e q)) (spend c (held y) v (trace q y) (subst (_≤ c) (sym h) l) (allowed q y))

-- After T transitions there are at most T more than before.
grows-by-one : (T : Nat) (x : Session A) → held (snd (stepped T x)) ≤ T + held x
grows-by-one zero    x@(session _ _) = ≤-refl (held x)
grows-by-one (suc T) x = subst (λ y → held y ≤ suc T + held x) (sym (cong snd (stepped-+ 1 T x)))
  (≤-trans (held (snd (stepped T y))) (T + held y) (suc (T + held x)) (grows-by-one T y) (subst (T + held y ≤_) (+-suc T (held x)) (more-of T (one (step x)))))
  where
  y = snd (stepped 1 x)
  more-of : (T : Nat) {a b : Nat} → a ≤ b → T + a ≤ T + b
  more-of zero    l = l
  more-of (suc T) l = more-of T l
  one : Step x → held y ≤ suc (held x)
  one (over _ _ e)          = subst (λ z → held z ≤ suc (held x)) (sym (cong snd e)) (up (held x) (held x) (≤-refl (held x)))
  one (quiet z b _ _ _ e)   = subst (λ z → held z ≤ suc (held x)) (sym e) b
  one (gives v z h _ _ e)   = subst (λ z → held z ≤ suc (held x)) (sym e) (up (held z) (held x) (subst (held z ≤_) h (up (held z) (held z) (≤-refl (held z)))))

------------------------------------------------------------------------
-- The places of a search, on either store

module _ (h : Keeping) (first : Nat) (t : Tree A) where

  -- After T transitions the search has T + 1 subtrees at the most.
  after-so-many : (T q : Nat) → Allowed (suc T) (notes h q (snd (more-in h (T answers-within T) (by-rounds-in h first t))))
  after-so-many T q = subst (Allowed (suc T)) (sym (trans (notes-alike h q _ _ (snd (more-alike h (T answers-within T) _ _ (opened-alike-in h first t)))) (cong (λ m → trace q (snd m)) (to-the-last T T x₀ (≤-refl T)))))
    (allowed q (snd (stepped T x₀)) (suc T) (subst (held (snd (stepped T x₀)) ≤_) (trans (+-suc T 0) (cong suc (+0 T))) (grows-by-one T x₀)))
    where x₀ = by-rounds first t

  -- So no search begins with an answer and goes on: the exchange can't be at its beginning.
  no-answer-first : (q : Nat) {v : A} {u : Trace A} → notes h q (by-rounds-in h first t) ≡ yields v (silent u) → ⊥
  no-answer-first q {v} {u} e = by (subst (Allowed 1) (trans (sym (notes-alike h q _ _ (opened-alike-in h first t))) e) (allowed q (by-rounds first t) 1 tt))
    where
    by : (1 ≤ 0) × Allowed 1 u → ⊥
    by (() , _)
