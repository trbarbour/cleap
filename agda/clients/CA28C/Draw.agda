{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C, the theorems for a draw as the generator makes it, `upToᴸ s (numᴸ n)`, after any
-- decisions, and for CA20F: its price charges a hidden key of such a draw. Nothing is said
-- about other draws, which may read the same key, or about the test around the draw.
module CA28C.Draw where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat)
open import Search.Programs using (numᴸ)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Assignments using (Assignment; Agrees; same-key)
open import CA15E.Sound using (Each)
open import CA18B.Hints using (size; key; keysᴺ; Item; at; unit; items)
open import CA18B.Justified using (Known-key; Coveredᴺ)
open import CA19F.Program using (Point)
open import CA20F.Enough using (InItem; support-reads)
open import CA20F.Support using (support)
open import CA22L.Cost using (price)
open import CA26M.Certified using (numeral)
open import CA27B.Chains using (Among)
open import CA27B.Numbers using (go-on)
open import CA27B.Path using (Open; Asks)
open import CA28C.Exact
open import CA28C.Hides
open import CA28C.Price

------------------------------------------------------------------------
-- 1. The tree and the keys of the draw

ladder-size : (n : Nat) (s : Supply) → size (ladder n s) ≡ n
ladder-size zero    s = refl
ladder-size (suc n) s = cong suc (ladder-size n (left (right s)))

draw-tree : (n : Nat) (s : Supply) → observeNat (upToᴸ s (numᴸ n)) ≡ rungs (ladder n s)
draw-tree zero    s = refl
draw-tree (suc n) s = trans (cong (λ T → choice s T (observeNat (upToᴸ (left (right s)) (numᴸ n)))) (numeral (suc n)))
  (trans (cong (choice s (ret (suc n))) (draw-tree n (left (right s))))
         (cong (λ v → choice s (ret (suc v)) (rungs (ladder n (left (right s))))) (sym (ladder-size n (left (right s))))))

private
  no-keys : (n : Nat) → keysᴺ (numᴸ n) ≡ []
  no-keys zero    = refl
  no-keys (suc n) = no-keys n

draw-keys : (n : Nat) (s : Supply) → keysᴺ (upToᴸ s (numᴸ n)) ≡ ladder n s
draw-keys zero    s = refl
draw-keys (suc n) s = cong (s ∷_) (trans (cong (_++ keysᴺ (upToᴸ (left (right s)) (numᴸ n))) (no-keys n)) (draw-keys n (left (right s))))

-- Later names are longer, so all are different.
private
  long : ID → Nat
  long []      = 0
  long (_ ∷ i) = suc (long i)

  not-shorter : (a : Nat) → suc a ≤ a → ⊥
  not-shorter (suc a) p = not-shorter a p

  weaker : (a b : Nat) → a ≤ b → a ≤ suc b
  weaker zero    b       p = tt
  weaker (suc a) (suc b) p = weaker a b p

  longer-fresh : (i : ID) (n : Nat) (s : Supply) → suc (long i) ≤ long s → Fresh i (ladder n s)
  longer-fresh i zero    s p = tt
  longer-fresh i (suc n) s p = by (sameID s i) refl , longer-fresh i n (left (right s)) (weaker (suc (long i)) (suc (long s)) (weaker (suc (long i)) (long s) p))
    where
    by : (b : Bool) → sameID s i ≡ b → sameID s i ≡ false
    by false e = e
    by true  e = ⊥-elim (not-shorter (long i) (subst (λ j → suc (long i) ≤ long j) (same-key s i e) p))

ladder-apart : (n : Nat) (s : Supply) → Apart (ladder n s)
ladder-apart zero    s = tt
ladder-apart (suc n) s = longer-fresh s n (left (right s)) (weaker (long s) (long s) (≤-refl (long s))) , ladder-apart n (left (right s))

------------------------------------------------------------------------
-- 2. The draw

module _ (n : Nat) (s : Supply) where

  private
    a  = upToᴸ s (numᴸ n)
    is = ladder n s

  module _ (δ : Decisions) where

    -- The certificate: whatever is decided later, no path of this draw asks for the key.
    hidden-key : (k i : ID) → Hides δ is k i → (e : Assignment) → Agrees δ e → Asks e (observeNat a) i → ⊥
    hidden-key k i h e g q = never-asked δ is (ladder-apart n s) k i h e g (subst (λ T → Asks e T i) (draw-tree n s) q)

    hidden-no-effect : (k i : ID) → Hides δ is k i → (b : Bool) (m : Nat) → search m ((i , b) ∷ δ) (observeNat a) ≡ search m δ (observeNat a)
    hidden-no-effect k i h b m = subst (λ T → search m ((i , b) ∷ δ) T ≡ search m δ T) (sym (draw-tree n s)) (no-effect δ is (ladder-apart n s) k i h b m)

    -- An open key of the draw is hidden, or the path that goes on asks for it.
    each-open-key : (i : ID) → Known-key (keysᴺ a) i → Open δ i → (Σ ID λ k → Hides δ is k i) ⊎ Asks (go-on δ) (observeNat a) i
    each-open-key i k o = subst (λ T → (Σ ID λ k → Hides δ is k i) ⊎ Asks (go-on δ) T i) (sym (draw-tree n s))
      (hidden-or-asked δ is i (subst (λ js → Known-key js i) (draw-keys n s) k) o)

    -- The exact price, for ordinary search
    exact-price : (m : Nat) → (Exhausted (status (search m δ (observeNat a))) → remaining δ is ≤ m) × (remaining δ is ≤ m → Exhausted (status (search m δ (observeNat a))))
    exact-price m = subst (λ T → (Exhausted (status (search m δ T)) → remaining δ is ≤ m) × (remaining δ is ≤ m → Exhausted (status (search m δ T)))) (sym (draw-tree n s))
      (needed m δ is (ladder-apart n s) , enough m δ is (ladder-apart n s))

    -- and for paths
    most-of-a-path : ((e : Assignment) → Agrees δ e → pays e δ (observeNat a) ≤ remaining δ is) × (pays (go-on δ) δ (observeNat a) ≡ remaining δ is)
    most-of-a-path = subst (λ T → ((e : Assignment) → Agrees δ e → pays e δ T ≤ remaining δ is) × (pays (go-on δ) δ T ≡ remaining δ is)) (sym (draw-tree n s))
      (no-more δ is , attained δ is)

    -- The count of the draw's open keys has the hidden ones in addition.
    count-too-high : price (keysᴺ a) δ ≡ remaining δ is + hidden δ is
    count-too-high = trans (cong (λ js → price js δ) (draw-keys n s)) (trans (sym (charged-is-price δ is)) (overcharge δ is))

------------------------------------------------------------------------
-- 3. In a package of CA19F: a hidden key of a draw that the sum reads is in CA20F's list and
-- open, so it is charged.

private
  covered-known : (ks : List ID) (a : Natᴸ) → Coveredᴺ ks a → (i : ID) → Known-key (keysᴺ a) i → Known-key ks i
  covered-known ks zeroᴸ           c i (() , _)
  covered-known ks (sucᴸ a)        c i k = covered-known ks a c i k
  covered-known ks failᴺ           c i (() , _)
  covered-known ks (choiceᴺ j l r) ((x , p) , _)  i (inl _ , q) = x , trans p q
  covered-known ks (choiceᴺ j l r) (_ , cl , cr) i (inr x , q) = in-either (keysᴺ l) (covered-known ks l cl i) (x , q)
    where
    in-either : (js : List ID) → (Known-key js i → Known-key ks i) → Known-key (js ++ keysᴺ r) i → Known-key ks i
    in-either []       f k           = covered-known ks r cr i k
    in-either (_ ∷ js) f (inl _ , p) = f (inl tt , p)
    in-either (_ ∷ js) f (inr y , p) = in-either js (λ { (y , p) → f (inr y , p) }) (y , p)

  its-item : {Γ : Ctx} (ks : List ID) (γ : Envᴸ Γ) (x : Var Γ nat) (us : List (Item Γ)) → Each (InItem ks γ) us → Among x us → Coveredᴺ ks (valueᴸ x γ)
  its-item ks γ x []          h       ()
  its-item ks γ x (unit ∷ us) (_ , h) m = its-item ks γ x us h m
  its-item ks γ x (at y ∷ us) (c , h) (inl refl) = c
  its-item ks γ x (at y ∷ us) (c , h) (inr m)    = its-item ks γ x us h m

charged-by-CA20F : (P : Point) (x : Var (Point.scope P) nat) → Among x (items (Point.sum P))
                 → (n : Nat) (s : Supply) → valueᴸ x (Point.numbers P) ≡ upToᴸ s (numᴸ n)
                 → (δ : Decisions) (k i : ID) → Hides δ (ladder n s) k i
                 → Known-key (support P) i × Open δ i × ((e : Assignment) → Agrees δ e → Asks e (observeNat (valueᴸ x (Point.numbers P))) i → ⊥)
charged-by-CA20F P x m n s v δ k i h =
  covered-known (support P) (valueᴸ x γ) (its-item (support P) γ x (items (Point.sum P)) (support-reads P) m) i
    (subst (λ a → Known-key (keysᴺ a) i) (sym v) (subst (λ js → Known-key js i) (sym (draw-keys n s)) (later-known δ (ladder n s) k i h))) ,
  still-open δ (ladder n s) k i h ,
  λ e g q → hidden-key n s δ k i h e g (subst (λ a → Asks e (observeNat a) i) v q)
  where
  γ = Point.numbers P
