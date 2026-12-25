{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E: a tree under a total assignment of bits to keys. There is one path to
-- follow, and no decisions, fuel or search. A derivation under decisions `δ` is a path
-- under some assignment that agrees with `δ`, in both directions.
module CA15E.Assignments where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime

private variable
  A : Set
  v : A

Assignment : Set
Assignment = ID → Bool

Agrees : Decisions → Assignment → Set
Agrees δ e = (i : ID) (b : Bool) → decided i δ ≡ just b → e i ≡ b

Follows  : Assignment → Tree A → A → Set
FollowsC : Bool → Assignment → Tree A → Tree A → A → Set
Follows e (ret w)        v = w ≡ v
Follows e (choice i l r) v = FollowsC (e i) e l r v
Follows e fail           v = ⊥
FollowsC false e l r v = Follows e l v
FollowsC true  e l r v = Follows e r v

------------------------------------------------------------------------
-- Keys and decisions

same-key : (i j : ID) → sameID i j ≡ true → i ≡ j
same-key []          []          _ = refl
same-key (false ∷ i) (false ∷ j) e = cong (false ∷_) (same-key i j e)
same-key (true ∷ i)  (true ∷ j)  e = cong (true ∷_)  (same-key i j e)
same-key []          (_ ∷ _)     ()
same-key (false ∷ _) []          ()
same-key (true ∷ _)  []          ()
same-key (false ∷ _) (true ∷ _)  ()
same-key (true ∷ _)  (false ∷ _) ()

key-itself : (i : ID) → sameID i i ≡ true
key-itself []          = refl
key-itself (false ∷ i) = key-itself i
key-itself (true ∷ i)  = key-itself i

newest-decided : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
newest-decided i b δ with sameID i i | key-itself i
... | true | _ = refl

private
  clash : {b : Bool} → _≡_ {A = Maybe Bool} nothing (just b) → ⊥
  clash ()

  just-injective : {a b : Bool} → just a ≡ just b → a ≡ b
  just-injective {a} e = cong (λ { nothing → a ; (just b) → b }) e

-- What was decided stays decided when an open key is decided.
kept : (i : ID) (b : Bool) (δ : Decisions) → decided i δ ≡ nothing
     → (j : ID) (c : Bool) → decided j δ ≡ just c → decided j ((i , b) ∷ δ) ≡ just c
kept i b δ o j c d with sameID j i | same-key j i
... | false | _ = d
... | true  | s = ⊥-elim (clash (trans (sym (subst (λ k → decided k δ ≡ nothing) (sym (s refl)) o)) d))

agrees-less : (i : ID) (b : Bool) (δ : Decisions) (e : Assignment) → decided i δ ≡ nothing → Agrees ((i , b) ∷ δ) e → Agrees δ e
agrees-less i b δ e o a j c d = a j c (kept i b δ o j c d)

agrees-newest : (i : ID) (b : Bool) (δ : Decisions) (e : Assignment) → Agrees ((i , b) ∷ δ) e → e i ≡ b
agrees-newest i b δ e a = a i b (newest-decided i b δ)

agrees-more : (i : ID) (δ : Decisions) (e : Assignment) → Agrees δ e → Agrees ((i , e i) ∷ δ) e
agrees-more i δ e a j c d with sameID j i | same-key j i
... | false | _ = a j c d
... | true  | s = trans (cong e (s refl)) (just-injective d)

-- An undecided key gets `false`.
fill : Decisions → Assignment
fill δ i = given (decided i δ)
  where
  given : Maybe Bool → Bool
  given nothing  = false
  given (just b) = b

fill-agrees : (δ : Decisions) → Agrees δ (fill δ)
fill-agrees δ i b d with decided i δ
... | just _  = just-injective d
... | nothing = ⊥-elim (clash d)

------------------------------------------------------------------------
-- The step along a choice

follow : (e : Assignment) (b : Bool) {i : ID} {l r : Tree A} → e i ≡ b → FollowsC b e l r v → Follows e (choice i l r) v
follow {v = v} e b {i} {l} {r} p f = subst (λ c → FollowsC c e l r v) (sym p) f

followed : (e : Assignment) (b : Bool) {i : ID} {l r : Tree A} → e i ≡ b → Follows e (choice i l r) v → FollowsC b e l r v
followed {v = v} e b {i} {l} {r} p f = subst (λ c → FollowsC c e l r v) p f

------------------------------------------------------------------------
-- A derivation gives an assignment

Under : Decisions → (Assignment → Set) → Set
Under δ P = Σ Assignment λ e → Agrees δ e × P e

assign  : (δ : Decisions) (t : Tree A) → Derivation δ t v → Under δ λ e → Follows e t v
assignC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ c → DerivationC c δ i l r v
        → Under δ λ e → Follows e (choice i l r) v
assign δ (ret w)        d = fill δ , fill-agrees δ , d
assign δ (choice i l r) d = assignC (decided i δ) δ i l r refl d
assignC (just false) δ i l r o d = let e , a , f = assign δ l d in e , a , follow e false {i} {l} {r} (a i false o) f
assignC (just true)  δ i l r o d = let e , a , f = assign δ r d in e , a , follow e true  {i} {l} {r} (a i true o) f
assignC nothing δ i l r o (inl d) = let e , a , f = assign _ l d in
  e , agrees-less i false δ e o a , follow e false {i} {l} {r} (agrees-newest i false δ e a) f
assignC nothing δ i l r o (inr d) = let e , a , f = assign _ r d in
  e , agrees-less i true δ e o a , follow e true {i} {l} {r} (agrees-newest i true δ e a) f

-- And an assignment gives a derivation.
derive  : (δ : Decisions) (t : Tree A) (e : Assignment) → Agrees δ e → Follows e t v → Derivation δ t v
deriveC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (e : Assignment) → decided i δ ≡ c → Agrees δ e
        → Follows e (choice i l r) v → DerivationC c δ i l r v
deriveN : (b : Bool) (δ : Decisions) (i : ID) (l r : Tree A) (e : Assignment) → Agrees ((i , b) ∷ δ) e
        → FollowsC b e l r v → DerivationC nothing δ i l r v
derive δ (ret w)        e a f = f
derive δ (choice i l r) e a f = deriveC (decided i δ) δ i l r e refl a f
deriveC (just false) δ i l r e o a f = derive δ l e a (followed e false {i} {l} {r} (a i false o) f)
deriveC (just true)  δ i l r e o a f = derive δ r e a (followed e true {i} {l} {r} (a i true o) f)
deriveC nothing      δ i l r e o a f = deriveN (e i) δ i l r e (agrees-more i δ e a) f
deriveN false δ i l r e a f = inl (derive _ l e a f)
deriveN true  δ i l r e a f = inr (derive _ r e a f)

------------------------------------------------------------------------
-- No derivation under these decisions, whatever the value. No fuel is mentioned, so
-- this holds for a search at every fuel.
Barren : Decisions → Tree A → Set
Barren {A} δ t = {v : A} → Derivation δ t v → ⊥
