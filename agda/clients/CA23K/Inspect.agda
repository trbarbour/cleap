{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23K, a test whether two trees have a key in common, with a budget of its own. A look
-- reads one node, a split or an end. A comparison sets one key beside another. Each has its own
-- budget, and none of them is the fuel of a search. The first tree is read before the second
-- one. Nothing is read after a budget is used up, or after a common key.
module CA23K.Inspect where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.States using (sameID-true)
open import CA20L.Product using (Separate)

private variable
  A B : Set

-- What is found, with the looks and the comparisons that are left.
data Finding : Set where
  apart       : (looks compares : Nat) → Finding
  common      : ID → (looks compares : Nat) → Finding
  no-looks    : (compares : Nat) → Finding
  no-compares : (looks : Nat) → Finding

------------------------------------------------------------------------
-- The test. `k` goes on with what is left, so nothing waits behind a budget that is used up.

collect : (looks compares : Nat) → Tree A → List ID → (Nat → List ID → Finding) → Finding
collect zero    c t              ks k = no-looks c
collect (suc b) c (ret _)        ks k = k b ks
collect (suc b) c (choice i l r) ks k = collect b c l (i ∷ ks) λ b′ ks′ → collect b′ c r ks′ k
collect (suc b) c fail           ks k = k b ks

seek  : Nat → ID → List ID → (found none-left : Nat → Finding) → (Nat → Finding) → Nat → Finding
seekB : Bool → Nat → ID → List ID → (found none-left : Nat → Finding) → (Nat → Finding) → Nat → Finding
seek c       i []       found none-left k b = k c
seek zero    i (j ∷ js) found none-left k b = none-left b
seek (suc c) i (j ∷ js) found none-left k b = seekB (sameID i j) c i js found none-left k b
seekB true  c i js found none-left k b = found c
seekB false c i js found none-left k b = seek c i js found none-left k b

scan : (looks compares : Nat) → List ID → Tree B → (Nat → Nat → Finding) → Finding
scan zero    c ks u              k = no-looks c
scan (suc b) c ks (ret _)        k = k b c
scan (suc b) c ks (choice i l r) k = seek c i ks (common i b) no-compares (λ c′ → scan b c′ ks l λ b″ c″ → scan b″ c″ ks r k) b
scan (suc b) c ks fail           k = k b c

inspect : (looks compares : Nat) → Tree A → Tree B → Finding
inspect b c t u = collect b c t [] λ b′ ks → scan b′ c ks u apart

------------------------------------------------------------------------
-- What a whole reading takes

count : List A → Nat
count []       = 0
count (_ ∷ xs) = suc (count xs)

nodes : Tree A → Nat
nodes (ret _)        = 1
nodes (choice _ l r) = suc (nodes l + nodes r)
nodes fail           = 1

splits : Tree A → Nat
splits (ret _)        = 0
splits (choice _ l r) = suc (splits l + splits r)
splits fail           = 0

-- The keys of `t` in front of `ks`, the last one read first
back : Tree A → List ID → List ID
back (ret _)        ks = ks
back (choice i l r) ks = back r (back l (i ∷ ks))
back fail           ks = ks

-- Every split of the second tree is compared with all of `n` keys.
asks : Nat → Tree B → Nat
asks n (ret _)        = 0
asks n (choice _ l r) = n + (asks n l + asks n r)
asks n fail           = 0

private
  +-assoc : (x y z : Nat) → (x + y) + z ≡ x + (y + z)
  +-assoc zero    y z = refl
  +-assoc (suc x) y z = cong suc (+-assoc x y z)

  +-suc : (x y : Nat) → x + suc y ≡ suc (x + y)
  +-suc zero    y = refl
  +-suc (suc x) y = cong suc (+-suc x y)

  +-zero : (x : Nat) → x + 0 ≡ x
  +-zero zero    = refl
  +-zero (suc x) = cong suc (+-zero x)

  +-comm : (x y : Nat) → x + y ≡ y + x
  +-comm zero    y = sym (+-zero y)
  +-comm (suc x) y = trans (cong suc (+-comm x y)) (sym (+-suc y x))

keys-read : (t : Tree A) (ks : List ID) → count (back t ks) ≡ splits t + count ks
keys-read (ret _)        ks = refl
keys-read (choice i l r) ks = trans (keys-read r (back l (i ∷ ks)))
  (trans (cong (splits r +_) (trans (keys-read l (i ∷ ks)) (+-suc (splits l) (count ks))))
  (trans (+-suc (splits r) (splits l + count ks)) (cong suc (trans (sym (+-assoc (splits r) (splits l) (count ks))) (cong (_+ count ks) (+-comm (splits r) (splits l)))))))
keys-read fail           ks = refl

------------------------------------------------------------------------
-- Keys and lists

Is-in : ID → List ID → Set
Is-in i []       = ⊥
Is-in i (j ∷ js) = (sameID i j ≡ true) ⊎ Is-in i js

private
  same-self : (i : ID) → sameID i i ≡ true
  same-self []          = refl
  same-self (false ∷ i) = same-self i
  same-self (true ∷ i)  = same-self i

  is-key : {i j : ID} (ks : List ID) → i ≡ j → Is-in i (j ∷ ks)
  is-key {i} ks e = inl (subst (λ x → sameID i x ≡ true) e (same-self i))

stays : (t : Tree A) (ks : List ID) (i : ID) → Is-in i ks → Is-in i (back t ks)
stays (ret _)        ks i m = m
stays (choice j l r) ks i m = stays r (back l (j ∷ ks)) i (stays l (j ∷ ks) i (inr m))
stays fail           ks i m = m

listed : (t : Tree A) (ks : List ID) (i : ID) → i occurs-in t → Is-in i (back t ks)
listed (choice j l r) ks i (inl e)       = stays r (back l (j ∷ ks)) i (stays l (j ∷ ks) i (is-key ks e))
listed (choice j l r) ks i (inr (inl o)) = stays r (back l (j ∷ ks)) i (listed l (j ∷ ks) i o)
listed (choice j l r) ks i (inr (inr o)) = listed r (back l (j ∷ ks)) i o

from-tree : (t : Tree A) (ks : List ID) (i : ID) → Is-in i (back t ks) → (i occurs-in t) ⊎ Is-in i ks
from-tree (ret _)        ks i m = inr m
from-tree (choice j l r) ks i m = right-side (from-tree r (back l (j ∷ ks)) i m)
  where
  here : Is-in i (j ∷ ks) → (i occurs-in choice j l r) ⊎ Is-in i ks
  here (inl e) = inl (inl (sameID-true i j e))
  here (inr n) = inr n
  left-side : (i occurs-in l) ⊎ Is-in i (j ∷ ks) → (i occurs-in choice j l r) ⊎ Is-in i ks
  left-side (inl o) = inl (inr (inl o))
  left-side (inr n) = here n
  right-side : (i occurs-in r) ⊎ Is-in i (back l (j ∷ ks)) → (i occurs-in choice j l r) ⊎ Is-in i ks
  right-side (inl o) = inl (inr (inr o))
  right-side (inr n) = left-side (from-tree l (j ∷ ks) i n)
from-tree fail           ks i m = inr m

------------------------------------------------------------------------
-- From a verdict back to the trees. The reading of the first tree was complete, unless the
-- looks ran out.

private
  collected : (P : Finding → Set) → ((c : Nat) → P (no-looks c) → ⊥) → (b c : Nat) (t : Tree A) (ks : List ID) (k : Nat → List ID → Finding)
            → P (collect b c t ks k) → Σ Nat λ b′ → (b ≡ nodes t + b′) × P (k b′ (back t ks))
  collected P no zero    c t              ks k y = ⊥-elim (no c y)
  collected P no (suc b) c (ret _)        ks k y = b , refl , y
  collected P no (suc b) c (choice i l r) ks k y =
    let b₁ , e₁ , y₁ = collected P no b c l (i ∷ ks) _ y
        b₂ , e₂ , y₂ = collected P no b₁ c r (back l (i ∷ ks)) k y₁
    in b₂ , cong suc (trans e₁ (trans (cong (nodes l +_) e₂) (sym (+-assoc (nodes l) (nodes r) b₂)))) , y₂
  collected P no (suc b) c fail           ks k y = b , refl , y

  missed : (c b : Nat) (i : ID) (js : List ID) (k : Nat → Finding) {x y : Nat} → seek c i js (common i b) no-compares k b ≡ apart x y
         → Σ Nat λ c′ → (c ≡ count js + c′) × ((Is-in i js → ⊥) × (k c′ ≡ apart x y))
  missed c       b i []       k e = c , refl , (λ ()) , e
  missed zero    b i (j ∷ js) k ()
  missed (suc c) b i (j ∷ js) k {x} {y} e = go (sameID i j) refl e
    where
    go : (d : Bool) → sameID i j ≡ d → seekB d c i js (common i b) no-compares k b ≡ apart x y
       → Σ Nat λ c′ → (suc c ≡ suc (count js + c′)) × ((Is-in i (j ∷ js) → ⊥) × (k c′ ≡ apart x y))
    go true  p ()
    go false p e = let c′ , q , no , e′ = missed c b i js k e in c′ , cong suc q , neither no , e′
      where
      neither : (Is-in i js → ⊥) → Is-in i (j ∷ js) → ⊥
      neither no (inl q) with trans (sym p) q
      ... | ()
      neither no (inr m) = no m

Fresh : List ID → Tree B → Set
Fresh ks u = (i : ID) → i occurs-in u → Is-in i ks → ⊥

private
  scanned : (b c : Nat) (ks : List ID) (u : Tree B) (k : Nat → Nat → Finding) {x y : Nat} → scan b c ks u k ≡ apart x y
          → Σ Nat λ b′ → Σ Nat λ c′ → ((b ≡ nodes u + b′) × (c ≡ asks (count ks) u + c′)) × (Fresh ks u × (k b′ c′ ≡ apart x y))
  scanned zero    c ks u              k ()
  scanned (suc b) c ks (ret _)        k e = b , c , (refl , refl) , (λ _ ()) , e
  scanned (suc b) c ks (choice i l r) k e =
    let c₀ , q₀ , no , e₀ = missed c b i ks _ e
        b₁ , c₁ , (p₁ , q₁) , fl , e₁ = scanned b c₀ ks l _ e₀
        b₂ , c₂ , (p₂ , q₂) , fr , e₂ = scanned b₁ c₁ ks r k e₁
        n = count ks
    in b₂ , c₂ , (cong suc (trans p₁ (trans (cong (nodes l +_) p₂) (sym (+-assoc (nodes l) (nodes r) b₂)))) ,
                  trans q₀ (trans (cong (n +_) (trans q₁ (trans (cong (asks n l +_) q₂) (sym (+-assoc (asks n l) (asks n r) c₂))))) (sym (+-assoc n (asks n l + asks n r) c₂)))) ,
       (λ { j (inl p) m → no (subst (λ x → Is-in x ks) p m) ; j (inr (inl o)) m → fl j o m ; j (inr (inr o)) m → fr j o m }) , e₂
  scanned (suc b) c ks fail           k e = b , c , (refl , refl) , (λ _ ()) , e

-- "Apart" is right, and its two numbers tell exactly what the test has cost.
apart-means : (b c : Nat) (t : Tree A) (u : Tree B) {x y : Nat} → inspect b c t u ≡ apart x y
            → Separate t u × ((b ≡ (nodes t + nodes u) + x) × (c ≡ asks (splits t) u + y))
apart-means b c t u {x} {y} e =
  let b₁ , p₁ , e₁ = collected (_≡ apart x y) (λ _ ()) b c t [] _ e
      b₂ , c₂ , (p₂ , q₂) , fresh , e₂ = scanned b₁ c (back t []) u apart e₁
  in (λ i o o′ → fresh i o′ (listed t [] i o)) ,
     (trans p₁ (trans (cong (nodes t +_) (trans p₂ (cong (nodes u +_) (cong looks-of e₂)))) (sym (+-assoc (nodes t) (nodes u) x))) ,
      trans q₂ (trans (cong (λ n → asks n u + c₂) (trans (keys-read t []) (+-zero (splits t)))) (cong (asks (splits t) u +_) (cong compares-of e₂))))
  where
  looks-of compares-of : Finding → Nat
  looks-of (apart b _) = b
  looks-of _           = 0
  compares-of (apart _ c) = c
  compares-of _           = 0

------------------------------------------------------------------------
-- A common key that is reported is one.

Names : Finding → ID → Set
Names (common i _ _) j = i ≡ j
Names _              j = ⊥

private
  hit : (c b : Nat) (i j : ID) (js : List ID) (k : Nat → Finding) → Names (seek c i js (common i b) no-compares k b) j
      → ((i ≡ j) × Is-in i js) ⊎ (Σ Nat λ c′ → Names (k c′) j)
  hit c       b i j []       k y = inr (c , y)
  hit zero    b i j (h ∷ js) k ()
  hit (suc c) b i j (h ∷ js) k y = go (sameID i h) refl y
    where
    later : ((i ≡ j) × Is-in i js) ⊎ (Σ Nat λ c′ → Names (k c′) j) → ((i ≡ j) × Is-in i (h ∷ js)) ⊎ (Σ Nat λ c′ → Names (k c′) j)
    later (inl (e , m)) = inl (e , inr m)
    later (inr z)       = inr z
    go : (d : Bool) → sameID i h ≡ d → Names (seekB d c i js (common i b) no-compares k b) j → ((i ≡ j) × Is-in i (h ∷ js)) ⊎ (Σ Nat λ c′ → Names (k c′) j)
    go true  p y = inl (y , inl p)
    go false p y = later (hit c b i j js k y)

  met : (b c : Nat) (ks : List ID) (u : Tree B) (j : ID) (k : Nat → Nat → Finding) → Names (scan b c ks u k) j
      → ((j occurs-in u) × Is-in j ks) ⊎ (Σ Nat λ b′ → Σ Nat λ c′ → Names (k b′ c′) j)
  met zero    c ks u              j k ()
  met (suc b) c ks (ret _)        j k y = inr (b , c , y)
  met (suc b) c ks (choice i l r) j k y = first (hit c b i j ks _ y)
    where
    Found = ((j occurs-in choice i l r) × Is-in j ks) ⊎ (Σ Nat λ b′ → Σ Nat λ c′ → Names (k b′ c′) j)
    third : {b₁ c₁ : Nat} → ((j occurs-in r) × Is-in j ks) ⊎ (Σ Nat λ b′ → Σ Nat λ c′ → Names (k b′ c′) j) → Found
    third (inl (o , m)) = inl (inr (inr o) , m)
    third (inr z)       = inr z
    second : ((j occurs-in l) × Is-in j ks) ⊎ (Σ Nat λ b₁ → Σ Nat λ c₁ → Names (scan b₁ c₁ ks r k) j) → Found
    second (inl (o , m))        = inl (inr (inl o) , m)
    second (inr (b₁ , c₁ , y₁)) = third {b₁} {c₁} (met b₁ c₁ ks r j k y₁)
    first : ((i ≡ j) × Is-in i ks) ⊎ (Σ Nat λ c₀ → Names (scan b c₀ ks l λ b₁ c₁ → scan b₁ c₁ ks r k) j) → Found
    first (inl (e , m))   = inl (inl (sym e) , subst (λ x → Is-in x ks) e m)
    first (inr (c₀ , y₀)) = second (met b c₀ ks l j _ y₀)
  met (suc b) c ks fail           j k y = inr (b , c , y)

common-means : (b c : Nat) (t : Tree A) (u : Tree B) (j : ID) → Names (inspect b c t u) j → (j occurs-in t) × (j occurs-in u)
common-means b c t u j y with collected (λ v → Names v j) (λ _ ()) b c t [] _ y
... | b₁ , _ , y₁ = go (met b₁ c (back t []) u j apart y₁)
  where
  inside : (j occurs-in t) ⊎ ⊥ → j occurs-in t
  inside (inl o) = o
  inside (inr ())
  go : ((j occurs-in u) × Is-in j (back t [])) ⊎ (Σ Nat λ _ → Σ Nat λ _ → ⊥) → (j occurs-in t) × (j occurs-in u)
  go (inl (o , m)) = inside (from-tree t [] j m) , o
  go (inr (_ , _ , ()))

------------------------------------------------------------------------
-- With enough of both budgets separate trees are always found to be so.

private
  collect-enough : (b c : Nat) (t : Tree A) (ks : List ID) (k : Nat → List ID → Finding) → collect (nodes t + b) c t ks k ≡ k b (back t ks)
  collect-enough b c (ret _)        ks k = refl
  collect-enough b c (choice i l r) ks k = trans (cong (λ n → collect n c l (i ∷ ks) λ b′ ks′ → collect b′ c r ks′ k) (+-assoc (nodes l) (nodes r) b))
    (trans (collect-enough (nodes r + b) c l (i ∷ ks) _) (collect-enough b c r (back l (i ∷ ks)) k))
  collect-enough b c fail           ks k = refl

  seek-enough : (c b : Nat) (i : ID) (js : List ID) (found none-left k : Nat → Finding) → (Is-in i js → ⊥) → seek (count js + c) i js found none-left k b ≡ k c
  seek-enough c b i []       f n k no = refl
  seek-enough c b i (j ∷ js) f n k no = go (sameID i j) refl
    where
    go : (d : Bool) → sameID i j ≡ d → seekB d (count js + c) i js f n k b ≡ k c
    go true  p = ⊥-elim (no (inl p))
    go false p = seek-enough c b i js f n k (λ m → no (inr m))

  scan-enough : (b c : Nat) (ks : List ID) (u : Tree B) (k : Nat → Nat → Finding) → Fresh ks u → scan (nodes u + b) (asks (count ks) u + c) ks u k ≡ k b c
  scan-enough b c ks (ret _)        k fresh = refl
  scan-enough b c ks (choice i l r) k fresh =
    trans (cong (λ d → seek d i ks (common i H) no-compares (λ c′ → scan H c′ ks l rest) H) (+-assoc n (asks n l + asks n r) c))
    (trans (seek-enough ((asks n l + asks n r) + c) H i ks _ _ _ (fresh i (inl refl)))
    (trans (two (+-assoc (nodes l) (nodes r) b) (+-assoc (asks n l) (asks n r) c))
    (trans (scan-enough (nodes r + b) (asks n r + c) ks l rest (λ j o → fresh j (inr (inl o)))) (scan-enough b c ks r k (λ j o → fresh j (inr (inr o)))))))
    where
    n = count ks
    H = (nodes l + nodes r) + b
    rest : Nat → Nat → Finding
    rest b″ c″ = scan b″ c″ ks r k
    two : {b b′ c c′ : Nat} → b ≡ b′ → c ≡ c′ → scan b c ks l rest ≡ scan b′ c′ ks l rest
    two refl refl = refl
  scan-enough b c ks fail           k fresh = refl

enough : (b c : Nat) (t : Tree A) (u : Tree B) → Separate t u → inspect ((nodes t + nodes u) + b) (asks (splits t) u + c) t u ≡ apart b c
enough b c t u s = trans (cong (λ n → collect n C t [] next) (+-assoc (nodes t) (nodes u) b))
  (trans (collect-enough (nodes u + b) C t [] next)
  (trans (cong (λ n → scan (nodes u + b) (asks n u + c) (back t []) u apart) (sym (trans (keys-read t []) (+-zero (splits t)))))
  (scan-enough b c (back t []) u apart (λ i o m → s i (inside (from-tree t [] i m)) o))))
  where
  C = asks (splits t) u + c
  next : Nat → List ID → Finding
  next b′ ks = scan b′ C ks u apart
  inside : {i : ID} → (i occurs-in t) ⊎ ⊥ → i occurs-in t
  inside (inl o) = o
  inside (inr ())

------------------------------------------------------------------------
-- What isn't looked at doesn't matter. `shown b t` is the part of `t` that `b` looks can see, and
-- `rest b t` is what they leave for the next tree.

rest : Nat → Tree A → Nat
rest zero    t              = zero
rest (suc b) (ret _)        = b
rest (suc b) (choice _ l r) = rest (rest b l) r
rest (suc b) fail           = b

shown : Nat → Tree A → Tree A
shown zero    t              = fail
shown (suc b) (ret a)        = ret a
shown (suc b) (choice i l r) = choice i (shown b l) (shown (rest b l) r)
shown (suc b) fail           = fail

private
  collect-shown : (b c : Nat) (t : Tree A) (ks : List ID) (k k′ : Nat → List ID → Finding) → ((js : List ID) → k (rest b t) js ≡ k′ (rest b t) js)
                → collect b c t ks k ≡ collect b c (shown b t) ks k′
  collect-shown zero    c t              ks k k′ e = refl
  collect-shown (suc b) c (ret _)        ks k k′ e = e ks
  collect-shown (suc b) c (choice i l r) ks k k′ e = collect-shown b c l (i ∷ ks) _ _ (λ js → collect-shown (rest b l) c r js k k′ e)
  collect-shown (suc b) c fail           ks k k′ e = e ks

  seek-same : (c b : Nat) (i : ID) (js : List ID) (f n k k′ : Nat → Finding) → ((c : Nat) → k c ≡ k′ c) → seek c i js f n k b ≡ seek c i js f n k′ b
  seek-same c       b i []       f n k k′ e = e c
  seek-same zero    b i (j ∷ js) f n k k′ e = refl
  seek-same (suc c) b i (j ∷ js) f n k k′ e = go (sameID i j)
    where
    go : (d : Bool) → seekB d c i js f n k b ≡ seekB d c i js f n k′ b
    go true  = refl
    go false = seek-same c b i js f n k k′ e

  scan-shown : (b c : Nat) (ks : List ID) (u : Tree B) (k k′ : Nat → Nat → Finding) → ((c : Nat) → k (rest b u) c ≡ k′ (rest b u) c)
             → scan b c ks u k ≡ scan b c ks (shown b u) k′
  scan-shown zero    c ks u              k k′ e = refl
  scan-shown (suc b) c ks (ret _)        k k′ e = e c
  scan-shown (suc b) c ks (choice i l r) k k′ e = seek-same c b i ks _ _ _ _ (λ c′ → scan-shown b c′ ks l _ _ (λ c″ → scan-shown (rest b l) c″ ks r k k′ e))
  scan-shown (suc b) c ks fail           k k′ e = e c

only-shown : (b c : Nat) (t : Tree A) (u : Tree B) → inspect b c t u ≡ inspect b c (shown b t) (shown (rest b t) u)
only-shown b c t u = collect-shown b c t [] _ _ (λ js → scan-shown (rest b t) c js u apart apart (λ _ → refl))

private
  above : (m n : Nat) → m ≤ n → m ≤ suc n
  above zero    n       p = tt
  above (suc m) (suc n) p = above m n p

-- That part has no more splits than there are looks.
shown-small : (b : Nat) (t : Tree A) → splits (shown b t) + rest b t ≤ b
shown-small zero    t              = tt
shown-small (suc b) (ret _)        = above b b (≤-refl b)
shown-small (suc b) (choice i l r) = small
  where
  small : (splits (shown b l) + splits (shown (rest b l) r)) + rest (rest b l) r ≤ b
  small = through (sym (+-assoc x y z)) (trans-≤ (x + (y + z)) (x + rest b l) b (plus x (y + z) (rest b l) (shown-small (rest b l) r)) (shown-small b l))
    where
    x = splits (shown b l)
    y = splits (shown (rest b l) r)
    z = rest (rest b l) r
    through : {m m′ n : Nat} → m ≡ m′ → m ≤ n → m′ ≤ n
    through refl p = p
    trans-≤ : (x y z : Nat) → x ≤ y → y ≤ z → x ≤ z
    trans-≤ zero    y       z       p q = tt
    trans-≤ (suc x) (suc y) (suc z) p q = trans-≤ x y z p q
    plus : (a m n : Nat) → m ≤ n → a + m ≤ a + n
    plus zero    m n p = p
    plus (suc a) m n p = plus a m n p
shown-small (suc b) fail           = above b b (≤-refl b)
