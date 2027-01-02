{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38K: no policy spends more than the credit, whoever asks: the client, the sum or direct counting. This holds for all blocks, hints and credits.
module CA38K.Spent where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (+-zero ; +-comm ; +-assoc ; ≤-refl ; ≤-trans ; ≤-more ; ≤-plus)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA30R.Spend using (Question)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros)
open import CA33F.Tail using (Asked ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA35S.Spent using (all-spent)
open import CA35S.Triples using (look-for)
open import CA36D.Client using (module Regional)
open import CA36F.Batch using (Plan)
open import CA36R.After using (each-question)
open import CA36R.Client using (State ; Four ; Answers ; Stand ; too-many ; settled ; lacks ; lacks₄ ; answers ; limits ; stand ; look-if) renaming (ledger to its-own ; paid to in-the-sum ; module Turns to Sum)
open import CA36R.Once using (fours-of) renaming (within to sum-within)
open import CA37F.Anchor using (Found ; module Stops)
open import CA37G.Packed using (unknown ; work ; low ; high ; empty) renaming (go to on-and-on ; State to Direct ; turn to go-on ; paid to solves)
open import CA37R.Client using (module Resolve ; with-excess)
open import CA37R.Parts using (parts ; begun ; direct ; paid-in-all)
open import CA37R.PartsRight using (not-more ; nothing-at-first ; pays-no-more)
open import CA38K.First

private variable
  j n : Nat

private
  add-≤ : {a b c d : Nat} → a ≤ b → c ≤ d → a + c ≤ b + d
  add-≤ {a} {b} {c} {d} = ≤-plus a b c d

  covers : (k m : Nat) → k ≤ m → k + (m - k) ≡ m
  covers zero    m       _ = refl
  covers (suc k) zero    ()
  covers (suc k) (suc m) l = cong suc (covers k m l)

  -- What was spent, and then no more than what is left
  and-the-rest : (x d a : Nat) → x ≤ a → d ≤ a - x → x + d ≤ a
  and-the-rest x d a l m = subst (x + d ≤_) (covers x a l) (add-≤ {x} {x} (≤-refl x) m)

  is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  is-below zero    b       _ = tt
  is-below (suc a) zero    ()
  is-below (suc a) (suc b) e = is-below a b e

  not-above : (a b : Nat) → smaller a b ≤ b
  not-above a b = by (a ≤ᵇ b) refl
    where
    by : (c : Bool) → (a ≤ᵇ b) ≡ c → choose c a b ≤ b
    by true  e = is-below a b e
    by false _ = ≤-refl b

module _ {j n : Nat} (which : {m : Nat} → Choice m) (how : List (Four n) → Plan n) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (period : Maybe Nat) where
  private
    N  = each tuples as
    zs = Zeros.proved way as tried
    module Client = Regional which 0 joint tuples as N upper-first period
    module R = Resolve which how as N
    module S = Stops how as N (2 ∷ [])
    module T = Sum how as N
  open Run which how as N zs period

  private
    at-end : (credit probes : Nat) → Client.State
    at-end = ordinarily

    asked-all : (s : Client.State) → size (asked s) ≡ size (Client.paid s)
    asked-all s = go (Client.paid s)
      where
      go : (qs : List (Asked n)) → size (each-question qs) ≡ size qs
      go []       = refl
      go (_ ∷ qs) = cong suc (go qs)

    client-within : (a b : Nat) → size (Client.paid (at-end a b)) ≤ a
    client-within a b = subst (size (Client.paid (at-end a b)) ≤_)
      (all-spent (worth N) (bounds-of which 0 N) (in-round which 0 N) (one-then-tail which 0 N) period Client.learn Client.keep (look-for N) a (Client.opening zs b)) (≤-more (size (Client.paid (at-end a b))) (snd (Client.spend a (Client.opening zs b))))

  ----------------------------------------------------------------------
  -- Nothing beyond the credit

  private
    straight-within : (a : Nat) (D : Direct {j}) → solves (go-on a D) ≤ a + solves D
    straight-within a D = by (high D ≤ᵇ low D)
      where
      by : (c : Bool) → solves (choose c D (on-and-on a (work D) (low D) (high D) (solves D) (empty D))) ≤ a + solves D
      by true  = subst (solves D ≤_) (+-comm (solves D) a) (≤-more (solves D) a)
      by false = pays-no-more a (work D) (low D) (high D) (solves D) (empty D)

    begun-pays : (b : Nat) (t : Ledger n) (k : Limits) → paid-in-all (parts (direct b (begun which as N t k))) ≤ b
    begun-pays b t k = subst (paid-in-all (parts (direct b (begun which as N t k))) ≤_) (trans (cong (b +_) (nothing-at-first which as N t k)) (+-zero b)) (not-more b (begun which as N t k))

    handed-within : (a : Nat) (s : Client.State) → size (Client.paid s) ≤ a → spent {j} (handed-over a s) ≤ a
    handed-within a s l = subst (λ m → m + paid-in-all (parts c) ≤ a) (sym (asked-all s)) (and-the-rest (size (Client.paid s)) (paid-in-all (parts c)) a l (begun-pays (a - size (Client.paid s)) (Client.its-ledger s) (Client.limits s)))
      where c = direct (a - size (Client.paid s)) (begun which as N (Client.its-ledger s) (Client.limits s))

    fours-are : (st : Answers n) → size (fours-of st) ≡ size st
    fours-are []       = refl
    fours-are (_ ∷ st) = cong suc (fours-are st)

    -- Going on leaves the sum as it is.
    the-same-sum : (b : Nat) (s : State n) (f : Maybe (Found n)) (r : Stand n) → state-of (R.directly b (R.on-from s f r)) ≡ s
    the-same-sum b s (just f) r            = refl
    the-same-sum b s nothing  (too-many _) = refl
    the-same-sum b s nothing  settled      = refl
    the-same-sum b s nothing  (lacks _ _)  = refl
    the-same-sum b s nothing  (lacks₄ _ _) = refl

    direct-within : (b : Nat) (s : State n) (f : Maybe (Found n)) (r : Stand n) → directly-paid (R.directly b (R.on-from s f r)) ≤ b
    direct-within b s (just f) r            = begun-pays b (its-own s) (with-excess N s f)
    direct-within b s nothing  (too-many _) = begun-pays b (its-own s) (limits s)
    direct-within b s nothing  settled      = tt
    direct-within b s nothing  (lacks _ _)  = tt
    direct-within b s nothing  (lacks₄ _ _) = tt

    no-more-fours : (b : Nat) (f : Maybe (Found n)) → S.left-for b f ≤ b
    no-more-fours b nothing  = ≤-refl b
    no-more-fours b (just _) = tt

    joined-within : (a : Nat) (s₀ : State n) → size (in-the-sum s₀) ≤ a → size (answers s₀) ≡ 0 →
                    size (in-the-sum (state-of (in-turn a s₀))) + (size (answers (state-of (in-turn a s₀))) + directly-paid (in-turn a s₀)) ≤ a
    joined-within a s₀ l none = subst (λ s → size (in-the-sum s) + (size (answers s) + directly-paid (in-turn a s₀)) ≤ a) (sym (the-same-sum (for-direct a s₀ s₂) s₂ f (stand s₂)))
        (subst (_≤ a) (+-assoc P₂ A₂ (directly-paid (in-turn a s₀))) (and-the-rest (P₂ + A₂) (directly-paid (in-turn a s₀)) a sum-≤ (direct-within (for-direct a s₀ s₂) s₂ f (stand s₂))))
      where
      b₃ = for-threes a s₀
      s₁ = T.threes b₃ s₀
      f  = S.look-first (stand s₁) (its-own s₁) (answers s₁)
      b₄ = S.left-for (for-fours a s₀ s₁) f
      s₂ = T.fours b₄ s₁
      P₁ = size (in-the-sum s₁)
      P₂ = size (in-the-sum s₂)
      A₂ = size (answers s₂)
      first  = sum-within how as N b₃ 0 s₀
      second = sum-within how as N 0 b₄ s₁
      P₁≤a : P₁ ≤ a
      P₁≤a = subst (P₁ ≤_) (trans (+-comm b₃ (size (in-the-sum s₀))) (covers (size (in-the-sum s₀)) a l)) (fst first)
      none₁ : size (answers s₁) ≤ 0
      none₁ = subst (size (answers s₁) ≤_) none (subst (_≤ size (answers s₀)) (fours-are (answers s₁)) (subst (size (fours-of (answers s₁)) ≤_) (fours-are (answers s₀)) (snd first)))
      A₂≤ : A₂ ≤ a - P₁
      A₂≤ = ≤-trans A₂ (b₄ + 0) (a - P₁)
        (≤-trans A₂ (b₄ + size (answers s₁)) (b₄ + 0) (subst (_≤ b₄ + size (answers s₁)) (fours-are (answers s₂)) (subst (λ m → size (fours-of (answers s₂)) ≤ b₄ + m) (fours-are (answers s₁)) (snd second)))
          (add-≤ {b₄} {b₄} (≤-refl b₄) none₁))
        (subst (_≤ a - P₁) (sym (+-zero b₄)) (no-more-fours (a - P₁) f))
      sum-≤ : P₂ + A₂ ≤ a
      sum-≤ = ≤-trans (P₂ + A₂) (P₁ + A₂) a (add-≤ {P₂} {P₁} {A₂} {A₂} (fst second) (≤-refl A₂)) (and-the-rest P₁ A₂ a P₁≤a A₂≤)

    look-pays : (t : Ledger n) (k : Limits) (qs : List (Question n)) (c : Bool) → (in-the-sum (look-if N t [] k qs c) ≡ qs) × (answers (look-if N t [] k qs c) ≡ [])
    look-pays t k qs true  = refl , refl
    look-pays t k qs false = refl , refl

    summed-within : (a : Nat) (s : Client.State) → size (Client.paid s) ≤ a → spent (summed {j = j} (size (Client.paid s)) (in-turn a (sum-of s))) ≤ a
    summed-within a s l = joined-within a (sum-of s) (subst (_≤ a) (sym (trans (cong size (fst at-first)) (asked-all s))) l) (cong size (snd at-first))
      where at-first = look-pays (Client.its-ledger s) (Client.best (Client.client s)) (asked s) (meets (Client.best (Client.client s)))

  -- What a policy spends is never more than the credit.
  within : (p : Policy) (a : Nat) → spent (run p a) ≤ a
  within straight  a = subst (spent (run straight a) ≤_) (+-zero a) (straight-within a (unknown as))
  within (after k) a = handed-within a (at-end (smaller k a) 0) (≤-trans (size (Client.paid (at-end (smaller k a) 0))) (smaller k a) a (client-within (smaller k a) 0) (not-above k a))
  within ordinary  a = subst (_≤ a) (sym (asked-all s)) (client-within a a)
    where s = at-end a a
  within joined    a = summed-within a (at-end a 0) (client-within a 0)
