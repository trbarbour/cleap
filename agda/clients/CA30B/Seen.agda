{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30B, why the gap in the converse never shows in the client. A path that asks for
-- a key only behind the guard pays exactly. So the solver refutes nothing on it, the pruned
-- search walks it to its end, and it is cut there if its keys cost more than the fuel. Then
-- the status is known. If the status isn't known, the converse holds.
module CA30B.Seen where

open import Kics.Base
open import Kics.Bag using (sym; trans; subst)
open import Kics.Runtime using (ID; Decisions; decided; Tree; ret; choice; fail; search; searchC; status; Status; cut; exhausted; both; both-exhausted; Outcome; outcome; join; Exhausted; _≤_)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx)
open import CA13H.Language using (Problem; All) renaming (Var to Unknown)
open import CA13H.Store using (start-all)
open import CA15E.Assignments using (Assignment; Agrees; agrees-more; FollowsC; Follows)
open import CA15E.Prune
open import CA15E.Sound using (begin; Holds; Learnt; check-keeps; bindings-hold; row)
open import CA18B.Hints renaming (plain to unhinted)
open import CA18B.Justified using (Known-key; Coveredᵀ; items-justified; erased)
open import CA18B.Numbers using (at-most-true)
open import CA19F.Program using (Point)
open import CA20F.Judge using (Why; unknown; judge; too-little-fuel)
open import CA20F.Support using (support; read)
open import CA20F.Use using (the-sum's; report-on)
open import CA22L.Cost using (Once; price; price-at-first; distinct-once)
open import CA22L.Judge using (has-fuel; says-once)
import CA22L.Right as LR
open import CA27B.Path using (Open; Asks; AsksC; Asks-all; paid)
open import CA27B.Right using (guard-at)
open import CA28O.Right using (no-fuel)
open import CA29S.Meet
open import CA30B.Behind

private variable
  Γ : Ctx
  A : Set

------------------------------------------------------------------------
-- 1. Any tree with hints. If the hints on the path of `e` are true for `e`, the search
-- never leaves out that path.

module _ {A : Set} (n : Nat) (key : Unknown n → ID) (e : Assignment) where

  True-on  : Hinted n A → Set
  True-onC : Bool → Hinted n A → Hinted n A → Set
  True-on (ret _)        = ⊤
  True-on fail           = ⊤
  True-on (choice i l r) = True-onC (e i) l r
  True-on (under cs h)   = All n (row {A} n key e) cs × True-on h
  True-onC false l r = True-on l
  True-onC true  l r = True-on r

  -- The tree with nothing but that path
  side : Bool → Tree A → Tree A → Tree A
  side false x y = x
  side true  x y = y

  only : Hinted n A → Tree A
  only (ret v)        = ret v
  only fail           = fail
  only (choice i l r) = choice i (side (e i) (only l) fail) (side (e i) fail (only r))
  only (under _ h)    = only h

  only-asks : (h : Hinted n A) (i : ID) → Asks e (erase h) i → Asks e (only h) i
  only-asks (choice j l r) i (inl p) = inl p
  only-asks (choice j l r) i (inr h) = inr (by (e j) h)
    where
    by : (b : Bool) → AsksC b e (erase l) (erase r) i → AsksC b e (side b (only l) fail) (side b fail (only r)) i
    by false h = only-asks l i h
    by true  h = only-asks r i h
  only-asks (under _ h)    i q = only-asks h i q

  module _ (k : Nat) where

    private
      P  = prune n key k {A}
      PC = pruneC n key k {A}
      EC = enterC n key k {A}
      H  = Holds {A} n key e

      done : (o p : Outcome A) → Exhausted (status o) → Exhausted (status p) → Exhausted (status (join o p))
      done (outcome _ exhausted) (outcome _ exhausted) _ _ = tt
      done (outcome _ cut)       _                     () _
      done (outcome _ exhausted) (outcome _ cut)       _ ()

    -- If the part that was walked has come to its end, then so has that path.
    walk  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Agrees δ e → H s → True-on h → Exhausted (walked (P m δ s h)) → Exhausted (status (search m δ (only h)))
    walkC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → decided i δ ≡ c → Agrees δ e → H s → True-onC (e i) l r
          → Exhausted (walked (PC c m δ s i l r)) → Exhausted (status (searchC c m δ i (side (e i) (only l) fail) (side (e i) fail (only r))))
    walkE : (c : Checked n) (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) → check n k s cs ≡ c → Agrees δ e → H s → All n (row {A} n key e) cs → True-on h
          → Exhausted (walked (EC c m δ h)) → Exhausted (status (search m δ (only h)))
    walk m δ s (ret _)        a q t x = tt
    walk m δ s fail           a q t x = tt
    walk m δ s (choice i l r) a q t x = walkC (decided i δ) m δ s i l r refl a q t x
    walk m δ s (under cs h)   a q (c , t) x = walkE (check n k s cs) m δ s cs h refl a q c t x
    walkE refuted     m δ s cs h r a q c t x = ⊥-elim (subst (Learnt {A} n key e) r (check-keeps {A} n key k s cs e q c))
    walkE (open-as u) m δ s cs h r a q c t x = walk m δ u h a (subst (Learnt {A} n key e) r (check-keeps {A} n key k s cs e q c)) t x
    walkC (just false) m δ s i l r o a q t x = by (e i) (a i false o) t
      where
      by : (b : Bool) → b ≡ false → True-onC b l r → Exhausted (status (search m δ (side b (only l) fail)))
      by false _ t = walk m δ s l a q t x
      by true  () t
    walkC (just true)  m δ s i l r o a q t x = by (e i) (a i true o) t
      where
      by : (b : Bool) → b ≡ true → True-onC b l r → Exhausted (status (search m δ (side b fail (only r))))
      by true  _ t = walk m δ s r a q t x
      by false () t
    walkC nothing zero    δ s i l r o a q t ()
    walkC nothing (suc m) δ s i l r o a q t x = by (e i) refl t
      where
      new : (b : Bool) → Decisions
      new b = (i , b) ∷ δ
      T = told n key k {A} i
      xs = both-exhausted (walked (EC (check n k s (T false)) m (new false) l)) (walked (EC (check n k s (T true)) m (new true) r)) x
      agree : (b : Bool) → e i ≡ b → Agrees (new b) e
      agree b p = subst (λ b → Agrees ((i , b) ∷ δ) e) p (agrees-more i δ e a)
      by : (b : Bool) → e i ≡ b → True-onC b l r → Exhausted (status (join (search m (new false) (side b (only l) fail)) (search m (new true) (side b fail (only r)))))
      by false p t = done (search m (new false) (only l)) (outcome [] exhausted) (walkE _ m (new false) s (T false) l refl (agree false p) q (bindings-hold {A} n key e i false p (vars n)) t (fst xs)) tt
      by true  p t = done (outcome [] exhausted) (search m (new true) (only r)) tt (walkE _ m (new true) s (T true) r refl (agree true p) q (bindings-hold {A} n key e i true p (vars n)) t (snd xs))

    -- So it has paid for all keys that this path asks for.
    walked-paid : (js : List ID) → Once js → (m : Nat) (h : Hinted n A) → True-on h → Asks-all e [] (erase h) js → Exhausted (walked (begin n key k m h)) → price js [] ≤ m
    walked-paid js once m h t q x = paid js once e m [] (only h) (λ _ _ ()) (λ i c o → only-asks h i (q i c o))
      (walk m [] (nothing-known n) h (λ _ _ ()) (start-all n (row {A} n key e) , tt) t x)

------------------------------------------------------------------------
-- 2. The hints of a guard are true for a path that gets through it.

module _ (γ : Envᴸ Γ) {A : Set} (ks : List ID) (T : Tree A) (e : Assignment) where

  private
    n = size ks

    plain-true : (t : Tree A) → True-on n (key ks) e (unhinted γ ks T t)
    plain-true (ret _)        = tt
    plain-true fail           = tt
    plain-true (choice i l r) = by (e i)
      where
      by : (b : Bool) → True-onC n (key ks) e b (unhinted γ ks T l) (unhinted γ ks T r)
      by false = plain-true l
      by true  = plain-true r

    -- It comes to the end of the bare guard.
    through  : (o : Left) (us : List (Item Γ)) → Passes e γ o us → Follows e (erase (items-tree γ ks (ret tt) o us)) tt
    throughN : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → PassesN e γ o a us → Follows e (erase (number-tree γ ks (ret tt) o a us)) tt
    through (just zero)    [] p = refl
    through (just (suc _)) [] ()
    through nothing        [] ()
    through o (unit ∷ us) p = through (less-one o) us p
    through o (at x ∷ us) p = throughN o (valueᴸ x γ) us p
    throughN o zeroᴸ           us p = through o us p
    throughN o (sucᴸ a)        us p = throughN (less-one o) a us p
    throughN o failᴺ           us ()
    throughN o (choiceᴺ i l r) us p = by (e i) p
      where
      by : (b : Bool) → PassesC b e γ o l r us → FollowsC b e (erase (number-tree γ ks (ret tt) o l us)) (erase (number-tree γ ks (ret tt) o r us)) tt
      by false p = throughN o l us p
      by true  p = throughN o r us p

  items-true  : (o : Left) (us : List (Item Γ)) → Passes e γ o us → True-on n (key ks) e (items-tree γ ks T o us)
  number-true : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → PassesN e γ o a us → True-on n (key ks) e (number-tree γ ks T o a us)
  items-true (just zero)    [] p = plain-true T
  items-true (just (suc _)) [] ()
  items-true nothing        [] ()
  items-true o (unit ∷ us) p = items-true (less-one o) us p
  items-true o (at x ∷ us) p = fst (items-justified γ ks (ret tt) o (at x ∷ us)) e tt (throughN o (valueᴸ x γ) us p) , number-true o (valueᴸ x γ) us p
  number-true o zeroᴸ           us p = items-true o us p
  number-true o (sucᴸ a)        us p = number-true (less-one o) a us p
  number-true o failᴺ           us ()
  number-true o (choiceᴺ i l r) us p = by (e i) p
    where
    by : (b : Bool) → PassesC b e γ o l r us → True-onC n (key ks) e b (number-tree γ ks T o l us) (number-tree γ ks T o r us)
    by false p = number-true o l us p
    by true  p = number-true o r us p

------------------------------------------------------------------------
-- 3. The client's search

module _ (k m t : Nat) (P : Point) where

  private
    γ = Point.numbers P
    us = items (Point.sum P)
    ks = support P
    R = report-on k m t P

  -- A path that pays and asks for all keys costs what the walked part had.
  pays-paid : (e : Assignment) → Passes e γ (just t) us → Full t P [] e → Exhausted (walked R) → price ks [] ≤ m
  pays-paid e p f x = walked-paid (size ks) (key ks) e k ks (distinct-once (read γ us)) m (items-tree γ ks (observePair (Point.after P)) (just t) us) (items-true γ ks (observePair (Point.after P)) e (just t) us p)
    (subst (λ T → Asks-all e [] T ks) (sym (erased (Point.sum P) (Point.supply P) t γ (Point.after P) ks)) (full-asks t P [] e f)) x

  -- Not knowing means that the walked part came to its end.
  unknown-walked : (w : Why) → judge (just ks) R ≡ unknown w → Exhausted (walked R)
  unknown-walked w u = by (walked R) (has-fuel (just ks) m) (trans (LR.same-judge (just ks) m R (LR.all-alike k m t P (just ks) (LR.counts k m t P the-sum's))) u)
    where
    by : (s : Status) (b : Bool) → says-once s b (skipped R) too-little-fuel ≡ unknown w → Exhausted s
    by exhausted b _  = tt
    by cut       b ()

  -- THE CONVERSE FOR THE CLIENT: where its evidence doesn't know the status, and the search
  -- is cut with fuel for all keys but one, there is a witness.
  unknown-witness : (w : Why) → judge (just ks) R ≡ unknown w → Coveredᵀ ks (guard-at t P) → price ks [] ≤ suc m → status (search m [] (guard-at t P)) ≡ cut
                  → Σ Assignment λ e → Witness [] e P
  unknown-witness w u c h x = let e , _ , f = cut-full t P m [] c h x in by e f (resolved-at t P [] e f)
    where
    by : (e : Assignment) → Full t P [] e → Witness [] e P ⊎ Only-behind t [] e P → Σ Assignment λ e → Witness [] e P
    by e f (inl q)                       = e , q
    by e f (inr (_ , _ , _ , _ , p , _)) = ⊥-elim (no-fuel k m t P w u (at-most-true (size ks) m (subst (_≤ m) (price-at-first ks) (pays-paid e p f (unknown-walked w u)))))
