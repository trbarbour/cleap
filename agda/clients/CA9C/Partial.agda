{-# OPTIONS --safe --cubical-compatible #-}

-- Finite partial decisions (step CA9C, section 2). They are the runtime's own lists,
-- read by its own `decided`: the entry nearest the head counts, and an entry behind
-- it for the same identity is never seen. Everything here is stated by lookup, so no
-- premise on repeated entries or on the order of writes is needed.
module CA9C.Partial where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (ID; Decisions; decided; sameID)
open import Link.States
open import Link.Follow using (_≈_; into-both)
open import Meaning.Approximation using (Prop)

------------------------------------------------------------------------
-- The order is `Into`: `ω` keeps what `δ` has decided. Up to `_≈_` it is a partial
-- order with a least element (`into-both` is antisymmetry).

into-refl : (δ : Decisions) → Into δ δ
into-refl δ i b e = e

into-≈ : {δ ω : Decisions} → δ ≈ ω → Into δ ω
into-≈ s i b e = trans (sym (s i)) e

≈-sym : {δ ω : Decisions} → δ ≈ ω → ω ≈ δ
≈-sym s i = sym (s i)

≈-trans : {δ θ ω : Decisions} → δ ≈ θ → θ ≈ ω → δ ≈ ω
≈-trans s r i = trans (s i) (r i)

empty-least : (ω : Decisions) → Into [] ω
empty-least ω i b e = ⊥-elim (nothing≢just e)

just-injective : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-injective {a = a} = cong (λ { nothing → a ; (just x) → x })

------------------------------------------------------------------------
-- Compatible: the two agree wherever both have decided

Agree : Decisions → Decisions → Set
Agree δ ε = (i : ID) (b c : Bool) → decided i δ ≡ just b → decided i ε ≡ just c → b ≡ c

agree-sym : {δ ε : Decisions} → Agree δ ε → Agree ε δ
agree-sym a i b c e f = sym (a i c b f e)

-- `Agree` is a type of functions, and the core can't prove that it has at most one
-- element. So pairs carry the result of a test, which has one witness or none.
True : Bool → Set
True true  = ⊤
True false = ⊥

true-prop : (b : Bool) → Prop (True b)
true-prop true  _ _ = refl
true-prop false ()

private
  fine : Maybe Bool → Maybe Bool → Bool
  fine (just false) (just true)  = false
  fine (just true)  (just false) = false
  fine _            _            = true

  fine-sound : (m n : Maybe Bool) {b c : Bool} → True (fine m n) → m ≡ just b → n ≡ just c → b ≡ c
  fine-sound (just false) (just false) t e f = trans (sym (just-injective e)) (just-injective f)
  fine-sound (just true)  (just true)  t e f = trans (sym (just-injective e)) (just-injective f)
  fine-sound (just false) (just true)  ()
  fine-sound (just true)  (just false) ()
  fine-sound nothing      n            t e f = ⊥-elim (nothing≢just e)
  fine-sound (just false) nothing      t e f = ⊥-elim (nothing≢just f)
  fine-sound (just true)  nothing      t e f = ⊥-elim (nothing≢just f)

  fine-complete : (m n : Maybe Bool) → ((b c : Bool) → m ≡ just b → n ≡ just c → b ≡ c) → True (fine m n)
  fine-complete (just false) (just true)  a = false≢true (a false true refl refl)
  fine-complete (just true)  (just false) a = false≢true (sym (a true false refl refl))
  fine-complete (just false) (just false) a = tt
  fine-complete (just true)  (just true)  a = tt
  fine-complete nothing      n            a = tt
  fine-complete (just false) nothing      a = tt
  fine-complete (just true)  nothing      a = tt

  both-true : (a b : Bool) → True a → True b → True (a && b)
  both-true true b x y = y

  true-both : (a b : Bool) → True (a && b) → True a × True b
  true-both true b y = tt , y

  -- Every identity of `κ` is looked up on both sides.
  check : Decisions → Decisions → Decisions → Bool
  check []            δ ε = true
  check ((i , _) ∷ κ) δ ε = fine (decided i δ) (decided i ε) && check κ δ ε

  check-at : (κ δ ε : Decisions) {i : ID} {b : Bool} → (i , b) ∈ κ → True (check κ δ ε) → True (fine (decided i δ) (decided i ε))
  check-at ((j , c) ∷ κ) δ ε (inl e) t =
    subst (λ x → True (fine (decided x δ) (decided x ε))) (cong fst e) (fst (true-both (fine (decided j δ) (decided j ε)) _ t))
  check-at ((j , c) ∷ κ) δ ε (inr m) t = check-at κ δ ε m (snd (true-both (fine (decided j δ) (decided j ε)) _ t))

  check-all : (κ δ ε : Decisions) → Agree δ ε → True (check κ δ ε)
  check-all []            δ ε a = tt
  check-all ((i , _) ∷ κ) δ ε a = both-true (fine (decided i δ) (decided i ε)) _ (fine-complete _ _ (a i)) (check-all κ δ ε a)

-- What a lookup finds is an entry.
entry : (i : ID) (δ : Decisions) {b : Bool} → decided i δ ≡ just b → (i , b) ∈ δ
entry i []            e = ⊥-elim (nothing≢just e)
entry i ((j , c) ∷ δ) e with sameID i j | sameID-true i j
... | true  | same = inl (pair (sym (same refl)) (just-injective e))
  where
  pair : {i j : ID} {b c : Bool} → i ≡ j → b ≡ c → (i , b) ≡ (j , c)
  pair refl refl = refl
... | false | _    = inr (entry i δ e)

compatible? : Decisions → Decisions → Bool
compatible? δ ε = check δ δ ε

Compatible : Decisions → Decisions → Set
Compatible δ ε = True (compatible? δ ε)

compatible-prop : (δ ε : Decisions) → Prop (Compatible δ ε)
compatible-prop δ ε = true-prop (compatible? δ ε)

agrees : (δ ε : Decisions) → Compatible δ ε → Agree δ ε
agrees δ ε t i b c e f = fine-sound (decided i δ) (decided i ε) (check-at δ δ ε (entry i δ e) t) e f

is-compatible : (δ ε : Decisions) → Agree δ ε → Compatible δ ε
is-compatible δ ε = check-all δ δ ε

-- Two with a common extension agree. So where they don't, there is none.
common : (δ ε ω : Decisions) → Into δ ω → Into ε ω → Agree δ ε
common δ ε ω f g i b c d e = just-injective (trans (sym (f i b d)) (g i c e))

no-common : (δ ε : Decisions) → (Compatible δ ε → ⊥) → (ω : Decisions) → Into δ ω → Into ε ω → ⊥
no-common δ ε n ω f g = n (is-compatible δ ε (common δ ε ω f g))

------------------------------------------------------------------------
-- The union, where the first side is looked at first

merge : Decisions → Decisions → Decisions
merge δ ε = δ ++ ε

first : Maybe Bool → Maybe Bool → Maybe Bool
first (just b) n = just b
first nothing  n = n

lookup-merge : (i : ID) (δ ε : Decisions) → decided i (merge δ ε) ≡ first (decided i δ) (decided i ε)
lookup-merge i []            ε = refl
lookup-merge i ((j , c) ∷ δ) ε with sameID i j
... | true  = refl
... | false = lookup-merge i δ ε

merge-≈ : {δ δ′ ε ε′ : Decisions} → δ ≈ δ′ → ε ≈ ε′ → merge δ ε ≈ merge δ′ ε′
merge-≈ {δ} {δ′} {ε} {ε′} s r i = trans (lookup-merge i δ ε) (trans (two first (s i) (r i)) (sym (lookup-merge i δ′ ε′)))
  where
  two : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

-- `μ` is a least common extension.
record Least (δ ε μ : Decisions) : Set where
  constructor least
  field
    left-in  : Into δ μ
    right-in : Into ε μ
    below    : (ω : Decisions) → Into δ ω → Into ε ω → Into μ ω
open Least public

least-unique : (δ ε μ ν : Decisions) → Least δ ε μ → Least δ ε ν → μ ≈ ν
least-unique δ ε μ ν l r = into-both μ ν (below l ν (left-in r) (right-in r)) (below r μ (left-in l) (right-in l))

merge-below : (δ ε ω : Decisions) → Into δ ω → Into ε ω → Into (merge δ ε) ω
merge-below δ ε ω f g i b e = go (decided i δ) refl (trans (sym (lookup-merge i δ ε)) e)
  where
  go : (m : Maybe Bool) → decided i δ ≡ m → first m (decided i ε) ≡ just b → decided i ω ≡ just b
  go (just c) d h = f i b (trans d h)
  go nothing  d h = g i b h

merge-least : (δ ε : Decisions) → Agree δ ε → Least δ ε (merge δ ε)
merge-least δ ε a = least
  (λ i b e → trans (lookup-merge i δ ε) (cong (λ m → first m (decided i ε)) e))
  (λ i c e → trans (lookup-merge i δ ε) (go i c (decided i δ) refl e))
  (merge-below δ ε)
  where
  go : (i : ID) (c : Bool) (m : Maybe Bool) → decided i δ ≡ m → decided i ε ≡ just c → first m (decided i ε) ≡ just c
  go i c nothing  d e = e
  go i c (just b) d e = cong just (a i b c d e)

merge-comm : (δ ε : Decisions) → Agree δ ε → merge δ ε ≈ merge ε δ
merge-comm δ ε a = least-unique δ ε (merge δ ε) (merge ε δ) (merge-least δ ε a) (least (right-in r) (left-in r) λ ω f g → below r ω g f)
  where
  r : Least ε δ (merge ε δ)
  r = merge-least ε δ (agree-sym {δ} {ε} a)

------------------------------------------------------------------------
-- Restriction to a set of identities, given by a test. An identity is in the set or
-- not whatever has been decided. That is what `fixed` means here.

only : Bool → Maybe Bool → Maybe Bool
only true  m = m
only false m = nothing

restrict : (ID → Bool) → Decisions → Decisions
restrict S []            = []
restrict S ((i , b) ∷ δ) with S i
... | true  = (i , b) ∷ restrict S δ
... | false = restrict S δ

lookup-restrict : (S : ID → Bool) (i : ID) (δ : Decisions) → decided i (restrict S δ) ≡ only (S i) (decided i δ)
lookup-restrict S i [] with S i
... | true  = refl
... | false = refl
lookup-restrict S i ((j , b) ∷ δ) with S j in s
... | true with sameID i j | sameID-true i j
...   | true  | same = sym (cong (λ x → only x (just b)) (trans (cong S (same refl)) s))
...   | false | _    = lookup-restrict S i δ
lookup-restrict S i ((j , b) ∷ δ) | false with sameID i j | sameID-true i j
...   | true  | same = trans (lookup-restrict S i δ) (gone (S i) (trans (cong S (same refl)) s))
  where
  gone : (x : Bool) → x ≡ false → only x (decided i δ) ≡ only x (just b)
  gone true  e = ⊥-elim (false≢true (sym e))
  gone false e = refl
...   | false | _    = lookup-restrict S i δ

only-first : (x : Bool) (m n : Maybe Bool) → only x (first m n) ≡ first (only x m) (only x n)
only-first true  m n = refl
only-first false m n = refl

-- For the union as a function on lists this holds with no premise.
restrict-merge : (S : ID → Bool) (δ ε : Decisions) → restrict S (merge δ ε) ≈ merge (restrict S δ) (restrict S ε)
restrict-merge S δ ε i = trans (lookup-restrict S i (merge δ ε)) (trans (cong (only (S i)) (lookup-merge i δ ε))
  (trans (only-first (S i) (decided i δ) (decided i ε))
  (trans (two (sym (lookup-restrict S i δ)) (sym (lookup-restrict S i ε))) (sym (lookup-merge i (restrict S δ) (restrict S ε))))))
  where
  two : {a a′ b b′ : Maybe Bool} → a ≡ a′ → b ≡ b′ → first a b ≡ first a′ b′
  two refl refl = refl

restrict-into : (S : ID → Bool) (δ : Decisions) → Into (restrict S δ) δ
restrict-into S δ i b e = go (S i) (trans (sym (lookup-restrict S i δ)) e)
  where
  go : (x : Bool) → only x (decided i δ) ≡ just b → decided i δ ≡ just b
  go true  h = h
  go false h = ⊥-elim (nothing≢just h)

restrict-agree : (S : ID → Bool) (δ ε : Decisions) → Agree δ ε → Agree (restrict S δ) (restrict S ε)
restrict-agree S δ ε a i b c d e = a i b c (restrict-into S δ i b d) (restrict-into S ε i c e)

-- For compatible assignments it is a statement about least common extensions,
-- whichever ones are chosen.
restrict-least : (S : ID → Bool) (δ ε μ ν : Decisions) → Agree δ ε → Least δ ε μ → Least (restrict S δ) (restrict S ε) ν → restrict S μ ≈ ν
restrict-least S δ ε μ ν a l r = ≈-trans {restrict S μ} {restrict S (merge δ ε)} {ν} same
  (≈-trans {restrict S (merge δ ε)} {merge (restrict S δ) (restrict S ε)} {ν} (restrict-merge S δ ε)
    (least-unique (restrict S δ) (restrict S ε) _ ν (merge-least _ _ (restrict-agree S δ ε a)) r))
  where
  same : restrict S μ ≈ restrict S (merge δ ε)
  same i = trans (lookup-restrict S i μ) (trans (cong (only (S i)) (least-unique δ ε μ _ l (merge-least δ ε a) i)) (sym (lookup-restrict S i (merge δ ε))))

-- Agreement seen on a set and on its complement is agreement.
flip : Bool → Bool
flip true  = false
flip false = true

agree-glue : (S : ID → Bool) (δ ε : Decisions) → Agree (restrict S δ) (restrict S ε)
           → Agree (restrict (λ i → flip (S i)) δ) (restrict (λ i → flip (S i)) ε) → Agree δ ε
agree-glue S δ ε a a′ i b c d e = go (S i) refl
  where
  seen : (S : ID → Bool) (δ : Decisions) {b : Bool} → S i ≡ true → decided i δ ≡ just b → decided i (restrict S δ) ≡ just b
  seen S δ s e = trans (lookup-restrict S i δ) (trans (cong (λ x → only x (decided i δ)) s) e)
  go : (x : Bool) → S i ≡ x → b ≡ c
  go true  s = a i b c (seen S δ s d) (seen S ε s e)
  go false s = a′ i b c (seen _ δ (cong flip s) d) (seen _ ε (cong flip s) e)

------------------------------------------------------------------------
-- One identity, decided to the left, to the right, and not at all

module At (i : ID) where
  went-left went-right : Decisions
  went-left  = (i , false) ∷ []
  went-right = (i , true) ∷ []

  opposed : Agree went-left went-right → ⊥
  opposed a = false≢true (a i false true (decided-here i false []) (decided-here i true []))

  -- One set that hides `i` shows no conflict, and there is one.
  hides : ID → Bool
  hides j = flip (sameID j i)

  hidden : Agree (restrict hides went-left) (restrict hides went-right)
  hidden j b c d e = ⊥-elim (nothing≢just (trans (sym (none (sameID j i) refl)) (trans (sym (lookup-restrict hides j went-left)) d)))
    where
    none : (x : Bool) → sameID j i ≡ x → only (flip (sameID j i)) (decided j went-left) ≡ nothing
    none true  s = cong (λ x → only (flip x) (decided j went-left)) s
    none false s = trans (cong (λ x → only (flip x) (decided j went-left)) s) (decided-other j i false [] λ { refl → false≢true (trans (sym s) (sameID-refl i)) })

  no-global : ((S : ID → Bool) (δ ε : Decisions) → Agree (restrict S δ) (restrict S ε) → Agree δ ε) → ⊥
  no-global f = opposed (f hides went-left went-right hidden)

  -- Unequal and compatible.
  empty-left : Agree [] went-left
  empty-left j b c d e = ⊥-elim (nothing≢just d)

  unequal : [] ≈ went-left → ⊥
  unequal s = nothing≢just (trans (s i) (decided-here i false []))

  -- Compatibility isn't equality of ANY two reports, whatever is reported and
  -- wherever: left ~ nothing ~ right, and left and right are not compatible.
  no-report : {D : Set} (f g : Decisions → D) → ((δ ε : Decisions) → Agree δ ε → f δ ≡ g ε)
            → ((δ ε : Decisions) → f δ ≡ g ε → Agree δ ε) → ⊥
  no-report f g there back = opposed (back went-left went-right
    (trans (there went-left [] left-empty) (trans (sym (there [] [] λ j b c d e → ⊥-elim (nothing≢just d))) (there [] went-right λ j b c d e → ⊥-elim (nothing≢just d)))))
    where
    left-empty : Agree went-left []
    left-empty j b c d e = ⊥-elim (nothing≢just e)

------------------------------------------------------------------------
-- Total on a fixed domain, compatible IS equal

record Fills (D : List ID) (δ : Decisions) : Set where
  constructor fills
  field
    everywhere : (i : ID) → i ∈ D → Σ Bool λ b → decided i δ ≡ just b
    nowhere    : (i : ID) (b : Bool) → decided i δ ≡ just b → i ∈ D
open Fills public

table : List ID → Decisions → List (Maybe Bool)
table []      δ = []
table (i ∷ D) δ = decided i δ ∷ table D δ

private
  first-of : {A : Set} → A → List A → A
  first-of a []      = a
  first-of a (x ∷ _) = x
  rest-of : {A : Set} → List A → List A
  rest-of []       = []
  rest-of (_ ∷ xs) = xs

  cons≡ : {A : Set} {x y : A} {xs ys : List A} → x ≡ y → xs ≡ ys → (x ∷ xs) ≡ (y ∷ ys)
  cons≡ refl refl = refl

table-at : (D : List ID) (δ ε : Decisions) → table D δ ≡ table D ε → (i : ID) → i ∈ D → decided i δ ≡ decided i ε
table-at []      δ ε e i ()
table-at (j ∷ D) δ ε e i (inl h) = subst (λ x → decided x δ ≡ decided x ε) h (cong (first-of nothing) e)
table-at (j ∷ D) δ ε e i (inr m) = table-at D δ ε (cong rest-of e) i m

table-≡ : (D : List ID) (δ ε : Decisions) → ((i : ID) → i ∈ D → decided i δ ≡ decided i ε) → table D δ ≡ table D ε
table-≡ []      δ ε f = refl
table-≡ (j ∷ D) δ ε f = cons≡ (f j (inl refl)) (table-≡ D δ ε λ i m → f i (inr m))

full-equal : (D : List ID) (δ ε : Decisions) → Fills D δ → Fills D ε → Agree δ ε → table D δ ≡ table D ε
full-equal D δ ε f g a = table-≡ D δ ε λ i m →
  let b , d = everywhere f i m ; c , e = everywhere g i m in trans d (trans (cong just (a i b c d e)) (sym e))

equal-full : (D : List ID) (δ ε : Decisions) → Fills D δ → table D δ ≡ table D ε → Agree δ ε
equal-full D δ ε f e i b c d h = just-injective (trans (sym d) (trans (table-at D δ ε e i (nowhere f i b d)) h))

-- And then the union adds nothing to either.
full-merge : (D : List ID) (δ ε : Decisions) → Fills D δ → Fills D ε → Agree δ ε → merge δ ε ≈ δ
full-merge D δ ε f g a = into-both (merge δ ε) δ (merge-below δ ε δ (into-refl δ) back) (left-in (merge-least δ ε a))
  where
  back : Into ε δ
  back i c e = trans (table-at D δ ε (full-equal D δ ε f g a) i (nowhere g i c e)) e

tables : Discrete (List (Maybe Bool))
tables []       []       = yes refl
tables []       (_ ∷ _)  = no λ e → subst (λ { [] → ⊤ ; (_ ∷ _) → ⊥ }) e tt
tables (_ ∷ _)  []       = no λ e → subst (λ { [] → ⊥ ; (_ ∷ _) → ⊤ }) e tt
tables (m ∷ xs) (n ∷ ys) with one-by-one m n | tables xs ys
  where
  one-by-one : Discrete (Maybe Bool)
  one-by-one nothing      nothing      = yes refl
  one-by-one nothing      (just _)     = no nothing≢just
  one-by-one (just _)     nothing      = no λ e → nothing≢just (sym e)
  one-by-one (just false) (just false) = yes refl
  one-by-one (just true)  (just true)  = yes refl
  one-by-one (just false) (just true)  = no λ e → false≢true (just-injective e)
  one-by-one (just true)  (just false) = no λ e → false≢true (sym (just-injective e))
... | yes a | yes b = yes (cons≡ a b)
... | no n  | _     = no λ e → n (cong (first-of nothing) e)
... | yes _ | no n  = no λ e → n (cong rest-of e)
