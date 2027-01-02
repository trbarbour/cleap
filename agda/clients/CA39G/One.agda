{-# OPTIONS --safe --cubical-compatible #-}

module CA39G.One where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose; smaller; smaller-fits; smaller-greatest; _≤ᵇ_; tested; Means; test-true)
open import CA23F.Numbers using (≤-refl; ≤-trans; ≤-plus)
open import CA30R.Ledger using (larger; Limits; lowest; highest; from-to)
open import CA31E.Resume using (meets)
open import CA36D.Regions using (plus)
open import CA37G.Packed using (Work; State; go; low; high; paid; done; still; step; solved-one; turn; state; begin)
  renaming (lowest to least; highest to greatest)
open import CA37R.Parts using (Part; going; shut; limits-of; open-part; blocks-of)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)

private variable
  j n : Nat

both : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
both a b with a ≤ᵇ b | tested a b
... | true | h = h , ≤-refl b
... | false | h = ≤-refl a , ≤-trans b (suc b) a (up b) h
  where
  up : (i : Nat) → i ≤ suc i
  up zero = tt
  up (suc i) = up i

mins : (a b c d : Nat) → a ≤ b → c ≤ d → smaller a c ≤ smaller b d
mins a b c d p q = smaller-greatest b d (smaller a c)
  (≤-trans (smaller a c) a b (fst r) p) (≤-trans (smaller a c) c d (snd r) q)
  where r = smaller-fits a c (smaller a c) (≤-refl (smaller a c))

-- Either the upper endpoint was unchanged or it is at least the local cap.
Bound : Nat → Nat → Nat → Set
Bound c a b = (a ≤ b) × ((a ≡ b) ⊎ (c ≤ a))

limit : (c a b h : Nat) → Bound c a b → Bound c (smaller a h) (smaller b h)
limit c a b h (p , inl refl) = ≤-refl (smaller a h) , inl refl
limit c a b h (p , inr q) = mins a b h h p (≤-refl h) , by (a ≤ᵇ h) (tested a h) (b ≤ᵇ h) (tested b h)
  where
  by : (x : Bool) → Means a h x → (y : Bool) → Means b h y →
    (choose x a h ≡ choose y b h) ⊎ (c ≤ choose x a h)
  by true _ _ _ = inr q
  by false _ false _ = inl refl
  by false _ true r = inr (≤-trans c a h q (≤-trans a b h p r))

Under : Nat → Nat → Set
Under c l = c ≤ l → ⊥

test : (c a b l : Nat) → Bound c a b → Under c l → (a ≤ᵇ l) ≡ (b ≤ᵇ l)
test c a b l (p , inl refl) u = refl
test c a b l (p , inr q) u with a ≤ᵇ l | tested a l | b ≤ᵇ l | tested b l
... | true | h | _ | _ = ⊥-elim (u (≤-trans c a l q h))
... | false | _ | true | h = ⊥-elim (u (≤-trans c a l q (≤-trans a b l p h)))
... | false | _ | false | _ = refl

Rel : Limits → Limits → Set
Rel a b = (lowest a ≡ lowest b) × (highest a ≤ highest b)

add : (a b d e : Limits) → Rel a b → Rel d e → Rel (plus a d) (plus b e)
add a b d e (p , q) (r , s) = trans (cong (_+ lowest d) p) (cong (lowest b +_) r) ,
  ≤-plus (highest a) (highest b) (highest d) (highest e) q s

now : State {j} → Limits
now s = from-to (low s) (high s)

Same : State {j} → State {j} → Set
Same a b = (paid a ≡ paid b) × Rel (now a) (now b)

-- Within a turn the sequence of calls to step ignores both endpoints.
walk : (g : Nat) (W : Work {j}) (l a b p e : Nat) → a ≤ b → Same (go g W l a p e) (go g W l b p e)
walk zero W l a b p e h = refl , refl , mins a b (greatest W) (greatest W) h (≤-refl (greatest W))
walk (suc g) (done s) l a b p e h = refl , refl , mins a b s s h (≤-refl s)
walk (suc g) (still w) l a b p e h with step w
... | solved-one x W = walk g W l a b (suc p) (x + e) h

turns : (g : Nat) (W : Work {j}) (l a b c : Nat) → Bound c a b → Under c l →
  Same (turn g (state W l a 0 0)) (turn g (state W l b 0 0))
turns g W l a b c h u rewrite test c a b l h u with b ≤ᵇ l
... | true = refl , refl , fst h
... | false = walk g W l a b 0 0 (fst h)

-- One step of Parts.pay, retaining the budget passed to the tail.
next-credit : Nat → Part j → Nat
next-credit g (shut _) = g
next-credit g (going s) = g - (paid (turn g s) - paid s)

after : Nat → Part j → Limits
after g (shut k) = k
after g (going s) = now (turn g s)

Aligned : Nat → Part j → Part j → Set
Aligned g p q = Rel (limits-of p) (limits-of q) ×
  (next-credit g p ≡ next-credit g q) × Rel (after g p) (after g q)

module _ (as : Family (Block j) n) (xs : List (Var n)) where

  local : (l a : Nat) → Part j
  local l a = open-part as xs (from-to l a)

  base : (l a : Nat) → l ≤ lowest (limits-of (local l a))
  base l a with a ≤ᵇ l
  ... | true = ≤-refl l
  ... | false = fst (both l _)

  parallel : (g l a b c : Nat) → Bound c a b → Under c (lowest (limits-of (local l a))) →
    Aligned g (local l a) (local l b)
  parallel g l a b c h u = by (a ≤ᵇ l) (b ≤ᵇ l) (test c a b l h (λ p → u (≤-trans c l _ p (base l a)))) u
    where
    open import CA37G.Packed using (next; members; started)
    W = next 0 (members (blocks-of as xs))
    part : Nat → Bool → Part j
    part z t = choose t (shut (from-to l z)) (going (started l z (blocks-of as xs)))
    by : (p q : Bool) → p ≡ q → Under c (lowest (limits-of (part a p))) → Aligned g (part a p) (part b q)
    by true .true refl _ = (refl , fst h) , refl , refl , fst h
    by false .false refl v =
      let z = limit c a b (greatest W) h
          r = turns g W (larger l (least W)) (smaller a (greatest W)) (smaller b (greatest W)) c z v
      in (refl , fst z) , cong (g -_) (fst r) , snd r
