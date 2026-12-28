{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31L, what stays true of a pool of families, after each command of any history. The
-- entries, each counted once, have at most as many places as the budget (`within`). What is
-- told is what CA29I's account says, so it is CA30K's too (`as-expected`, `as-in-CA30K`).
-- Members of one family have one request, and an entry belongs to one family only (`Akin`). If
-- nobody clears, a family has one index for all its members (`united`).
module CA31L.Kept where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; Means ; tested ; +-comm ; +-assoc ; +-zero ; more ; never)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; bounded ; bounded-by ; evict ; request ; places)
open import CA28Q.Bound using (request-within)
open import CA28Q.Exact using (opened-right)
open import CA29I.Fresh using (All ; All-found ; taken-all ; map-found ; map-length ; Account ; account ; Seen ; seen ; fresh ; expected ; expected-of ; lookup-in ; request-good)
open import CA30K.Pool using (Question ; question ; Live ; live ; taken ; beside ; limited ; wants ; Tagged ; tagged ; Pool ; pool ; name-of ; charge-of ; charge ; adds-to ; if-first ; referred ; is
  ; Keeping ; stays ; grows ; keeping-if ; Command ; open-new ; fork ; lookup ; release ; clear ; Policy ; keep-all ; empty)
import CA30K.Pool as One
open import CA29I.Pool using (taken-if)
open import CA30K.Charge using (==-self ; ==-reads ; ==-flip ; just-reads ; content ; Alike ; Coherent ; Under ; unknown ; Kept ; kept ; empty-kept ; told-kept ; Reordered ; reordered ; Splits ; taken-splits ; Fine)
open import CA30K.Fresh using (Right-one ; entry ; entries-of ; AllGood ; Agrees ; told-good ; taken-map)
import CA30K.Fresh as One-fresh
open import CA31L.Common
open import CA31L.Cover using (Serves ; request-serves)

private variable
  A E F : Set

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  all-map : {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
  all-map f []       h        = tt
  all-map f (x ∷ xs) (h , hs) = f h , all-map f xs hs

  all-in : {P : F → Set} (g : E → F) (xs : List E) → All P (map g xs) → All (λ x → P (g x)) xs
  all-in g []       h        = tt
  all-in g (x ∷ xs) (h , hs) = h , all-in g xs hs

------------------------------------------------------------------------
-- 1. Without the families, each command but a lookup is CA30K's.

Found : Set → Set
Found A = Maybe (Member A × List (Member A))

bare-found : Found A → Maybe (Tagged A × List (Tagged A))
bare-found r = map-found Member.session r

taken-bare : (n : Nat) (Ms : List (Member A)) → taken name-of n (bare Ms) ≡ bare-found (taken called n Ms)
taken-bare n []       = refl
taken-bare n (M ∷ Ms) = by (n == called M)
  where
  put : (r : Found _) → beside (Member.session M) (bare-found r) ≡ bare-found (beside M r)
  put nothing  = refl
  put (just _) = refl
  by : (b : Bool) → taken-if b name-of n (Member.session M) (bare Ms) ≡ bare-found (taken-if b called n M Ms)
  by true  = refl
  by false = trans (cong (beside (Member.session M)) (taken-bare n Ms)) (put (taken called n Ms))

as-told : Told A → One.Told A
as-told (o , P) = o , as-pool P

data No-lookup {A : Set} : Command A → Set where
  open-new : (q : Question A) → No-lookup (open-new q)
  fork     : (n : Nat) → No-lookup (fork n)
  release  : (n : Nat) → No-lookup (release n)
  clear    : (n : Nat) (bs : List Bool) → No-lookup (clear n bs)

-- CA30K's commands with a rule by which nobody gives up places; here only a lookup would ask it.
told-bare : (c : Command A) → No-lookup c → (P : Commons A) → One.told keep-all c (as-pool P) ≡ as-told (told c P)
told-bare _ (open-new q@(question m ws f δ t)) (commons s b x i all) = subst (λ l → One.on-open keep-all s b x i (l < s) (bare all) q ≡ as-told (on-open s b x i (length all < s) all q)) (sym (map-length Member.session all)) (by (length all < s))
  where
  by : (c : Bool) → One.on-open keep-all s b x i c (bare all) q ≡ as-told (on-open s b x i c all q)
  by true  = refl
  by false = refl
told-bare _ (fork n) (commons s b x i all) = subst (λ l → One.on-fork keep-all s b x i (l < s) (bare all) (taken name-of n (bare all)) ≡ as-told (told (fork n) (commons s b x i all))) (sym (map-length Member.session all))
  (subst (λ r → One.on-fork keep-all s b x i (length all < s) (bare all) r ≡ as-told (told (fork n) (commons s b x i all))) (sym (taken-bare n all)) (by (length all < s) (taken called n all)))
  where
  by : (c : Bool) (r : Found _) → One.on-fork keep-all s b x i c (bare all) (bare-found r) ≡ as-told (on-fork s b x i c all r)
  by true  nothing                                      = refl
  by false nothing                                      = refl
  by false (just _)                                     = refl
  by true  (just (member (tagged (live _ _ _) _) _ , _)) = refl
told-bare _ (release n) (commons s b x i all) = subst (λ r → One.on-release keep-all s b x i (bare all) r ≡ as-told (told (release n) (commons s b x i all))) (sym (taken-bare n all)) (by (taken called n all))
  where
  by : (r : Found _) → One.on-release keep-all s b x i (bare all) (bare-found r) ≡ as-told (on-release s b x i all r)
  by nothing  = refl
  by (just _) = refl
told-bare _ (clear n bs) (commons s b x i all) = subst (λ r → One.on-clear keep-all s b x i bs (bare all) r ≡ as-told (told (clear n bs) (commons s b x i all))) (sym (taken-bare n all)) (by (taken called n all))
  where
  by : (r : Found _) → One.on-clear keep-all s b x i bs (bare all) (bare-found r) ≡ as-told (on-clear s b x i bs all r)
  by nothing                                             = refl
  by (just (member (tagged (live n q S) nothing) f , Ms))  = refl
  by (just (member (tagged (live n q S) (just j)) f , Ms)) = go ((Bounded.used (evict bs S) + charge (bare Ms)) ≤ᵇ b)
    where
    go : (c : Bool) → One.smaller keep-all s b x i c n q (evict bs S) (bare Ms) ≡ as-told (smaller s b x i c n q (evict bs S) f Ms)
    go true  = refl
    go false = refl

------------------------------------------------------------------------
-- 2. What holds between any two members

asked-by : Member A → Question A
asked-by M = Live.about (Tagged.on (Member.session M))

record Akin (M U : Member A) : Set where
  constructor akin
  field
    one-request : Member.family M ≡ Member.family U → asked-by M ≡ asked-by U
    one-family  : (i : Nat) → entry-of M ≡ just i → entry-of U ≡ just i → Member.family M ≡ Member.family U

akin-flip : (M U : Member A) → Akin M U → Akin U M
akin-flip M U (akin q f) = akin (λ e → sym (q (sym e))) (λ i a b → sym (f i b a))

-- The same index, for members of one family
Uniform : Member A → Member A → Set
Uniform M U = Member.family M ≡ Member.family U → (entry-of M ≡ entry-of U) × (content (Member.session M) ≡ content (Member.session U))

uniform-flip : (M U : Member A) → Uniform M U → Uniform U M
uniform-flip M U h e = sym (fst (h (sym e))) , sym (snd (h (sym e)))

Pairs : (E → E → Set) → List E → Set
Pairs R []       = ⊤
Pairs R (x ∷ xs) = All (R x) xs × Pairs R xs

Pairs-found : (E → E → Set) → Maybe (E × List E) → Set
Pairs-found R nothing         = ⊤
Pairs-found R (just (x , xs)) = Pairs R (x ∷ xs)

taken-pairs : (R : E → E → Set) → ((x y : E) → R x y → R y x) → (name : E → Nat) (n : Nat) (xs : List E) → Pairs R xs → Pairs-found R (taken name n xs)
taken-pairs R flip name n []       h        = tt
taken-pairs R flip name n (x ∷ xs) (h , hs) = by (n == name x)
  where
  put : (r : Maybe (_ × List _)) → All-found (R x) r → Pairs-found R r → Pairs-found R (beside x r)
  put nothing         _        _        = tt
  put (just (y , ys)) (g , gs) (j , js) = (flip x y g , j) , gs , js
  by : (b : Bool) → Pairs-found R (taken-if b name n x xs)
  by true  = h , hs
  by false = put (taken name n xs) (taken-all (R x) name n xs h) (taken-pairs R flip name n xs hs)

-- A family is as old as some name.
Known : Nat → Member A → Set
Known x M = suc (Member.family M) ≤ x

record Sound (s b : Nat) (P : Commons A) : Set where
  constructor sound
  open Commons P
  field
    as-one : Kept s b (as-pool P)
    good   : AllGood (as-pool P)
    kin    : Pairs Akin members
    known  : All (Known next) members

none-sound : (s b : Nat) → Sound {A} s b (none-yet s b)
none-sound s b = sound (empty-kept s b) tt tt tt

------------------------------------------------------------------------
-- 3. The charge after a longer index was given to those that it serves: its places, and what
-- the others keep.

given-charge : (f : Nat) (e : Maybe Nat) (q : Question A) (S : Bounded A (Question.width q)) (i : Nat) (Us : List (Member A)) → All (λ U → Under i (Member.session U)) Us
             → (adds-to (just i) (Bounded.used S) (bare (map (given f e q S i) Us)) + charge (bare (map (given f e q S i) Us)) ≡ Bounded.used S + charge (bare (others f e Us)))
             × ((j : Nat) → (j == i) ≡ false → referred j (bare (map (given f e q S i) Us)) ≡ referred j (bare (others f e Us)))
given-charge f e q S i []       h        = refl , λ j d → refl
given-charge f e q S i (U ∷ Us) (h , hs) = by (served f e U)
  where
  c = Bounded.used S
  rest = given-charge f e q S i Us hs
  Gs = bare (map (given f e q S i) Us)
  Os = bare (others f e Us)
  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))
  kept-one : (e′ : Maybe Nat) → ((j : Nat) → e′ ≡ just j → suc j ≤ i) → (u : Nat)
           → if-first (is i e′ || referred i Gs) c + (adds-to e′ u Gs + charge Gs) ≡ c + (adds-to e′ u Os + charge Os)
  kept-one nothing  g u = fst rest
  kept-one (just j) g u = trans (cong (λ b → if-first (b || referred i Gs) c + (if-first (referred j Gs) u + charge Gs)) (trans (==-flip i j) differs))
    (trans (swap (if-first (referred i Gs) c) (if-first (referred j Gs) u) (charge Gs))
      (trans (two _+_ (cong (λ b → if-first b u) (snd rest j differs)) (fst rest)) (swap (if-first (referred j Os) u) c (charge Os))))
    where
    differs : (j == i) ≡ false
    differs = go (j == i) refl
      where
      go : (b : Bool) → (j == i) ≡ b → (j == i) ≡ false
      go false d = d
      go true  d with never i (subst (λ k → suc k ≤ i) (==-reads j i d) (g j refl))
      ... | ()
  by : (b : Bool) → let Vs = bare (given-if b f q S i U ∷ map (given f e q S i) Us) ; Ws = bare (others-if b U (others f e Us)) in
       (adds-to (just i) c Vs + charge Vs ≡ c + charge Ws) × ((j : Nat) → (j == i) ≡ false → referred j Vs ≡ referred j Ws)
  by true  = trans (cong (λ b → if-first (b || referred i Gs) c + (adds-to (just i) c Gs + charge Gs)) (==-self i)) (fst rest) , λ j d → trans (cong (_|| referred j Gs) d) (snd rest j d)
  by false = kept-one (entry-of U) h (charge-of (Member.session U)) , λ j d → cong (is j (entry-of U) ||_) (snd rest j d)

------------------------------------------------------------------------
-- 4. A lookup

private
  growth-fits : (w u o b : Nat) → growth w u o b ≡ grows → ((u + w) + o) ≤ b
  growth-fits zero    u o b ()
  growth-fits (suc w) u o b e = by (((u + suc w) + o) ≤ᵇ b) refl (tested ((u + suc w) + o) b)
    where
    by : (c : Bool) → (((u + suc w) + o) ≤ᵇ b) ≡ c → Means ((u + suc w) + o) b c → ((u + suc w) + o) ≤ b
    by true  _ h = h
    by false q h with trans (sym e) (cong keeping-if q)
    ... | ()

  if-kin-true : (a : Bool) {b : Bool} → if-kin a b ≡ true → a ≡ true
  if-kin-true true  h = refl
  if-kin-true false ()

  if-kin-then : (a : Bool) {b : Bool} → if-kin a b ≡ true → b ≡ true
  if-kin-then true  h = h
  if-kin-then false ()

  in-family : (f : Nat) (e : Maybe Nat) (U : Member A) → served f e U ≡ true → f ≡ Member.family U
  in-family f e U h = ==-reads f (Member.family U) (if-kin-true (f == Member.family U) h)

-- Nobody loses a place: a member that is served had the same index as the one that asked, or
-- it had no places.
Loses-nothing : Tagged A → Member A → Set
Loses-nothing T U = (Bounded.used (Live.held (Tagged.on (Member.session U))) ≡ 0) ⊎ (content (Member.session U) ≡ content T)

loses-nothing : (T : Tagged A) (f : Nat) (U : Member A) → Alike T (Member.session U) → CA30K.Charge.Honest (Member.session U) → served f (Tagged.entry T) U ≡ true → Loses-nothing T U
loses-nothing (tagged S nothing)  f (member (tagged (live _ _ _) nothing) g)  a (_ , z) h = inl z
loses-nothing (tagged S (just j)) f (member (tagged (live _ _ _) nothing) g)  a (_ , z) h = inl z
loses-nothing (tagged S nothing)  f (member (tagged (live _ _ _) (just i)) g) a o       h with if-kin-then (f == g) h
... | ()
loses-nothing (tagged S (just j)) f (member (tagged (live _ _ _) (just i)) g) a o       h with ==-reads j i (if-kin-then (f == g) h)
... | refl = inr (sym (a j refl refl))

-- And the longer index has all places of the one that was asked.
extension-serves : {m : Nat} (S : Bounded A m) (k : Nat) → Serves S (snd (request (limited (Bounded.used S + wants S k) S) k))
extension-serves S@(bounded _ _ _ _ _) k = request-serves S k (Bounded.used S + wants S k)

private
  pairs-map : {P : E → Set} {R : E → E → Set} {Q : F → F → Set} (g : E → F) → ((x y : E) → P x → P y → R x y → Q (g x) (g y)) → (xs : List E) → All P xs → Pairs R xs → Pairs Q (map g xs)
  pairs-map         g f []       h        r        = tt
  pairs-map {P = P} {R} {Q} g f (x ∷ xs) (h , hs) (r , rs) = each xs hs r , pairs-map g f xs hs rs
    where
    each : (ys : List _) → All P ys → All (R x) ys → All (Q (g x)) (map g ys)
    each []       _        _        = tt
    each (y ∷ ys) (j , js) (a , as) = f x y h j a , each ys js as

  all-both : {P Q R : E → Set} → ((x : E) → P x → Q x → R x) → (xs : List E) → All P xs → All Q xs → All R xs
  all-both f []       h        g        = tt
  all-both f (x ∷ xs) (h , hs) (g , gs) = f x h g , all-both f xs hs gs

  all-map-to : {P : E → Set} {Q : F → Set} (g : E → F) → ((x : E) → P x → Q (g x)) → (xs : List E) → All P xs → All Q (map g xs)
  all-map-to g f []       h        = tt
  all-map-to g f (x ∷ xs) (h , hs) = f x h , all-map-to g f xs hs

  all-bare : {P : Tagged A → Set} (Ms : List (Member A)) → All (λ M → P (Member.session M)) Ms → All P (bare Ms)
  all-bare []       h        = tt
  all-bare (M ∷ Ms) (h , hs) = h , all-bare Ms hs

  Alike-members : Member A → Member A → Set
  Alike-members M U = Alike (Member.session M) (Member.session U)

  coherent-pairs : (Ms : List (Member A)) → Coherent (bare Ms) → Pairs Alike-members Ms
  coherent-pairs []       h        = tt
  coherent-pairs (M ∷ Ms) (h , hs) = all-in Member.session Ms h , coherent-pairs Ms hs

  pairs-coherent : (Ms : List (Member A)) → Pairs Alike-members Ms → Coherent (bare Ms)
  pairs-coherent []       h        = tt
  pairs-coherent (M ∷ Ms) (h , hs) = all-bare Ms h , pairs-coherent Ms hs

  alike-flip : (M U : Member A) → Alike-members M U → Alike-members U M
  alike-flip M U h i a b = sym (h i b a)

  fresh-never : {X : Set} {i : Nat} (e : Maybe Nat) → ((j : Nat) → e ≡ just j → suc j ≤ i) → e ≡ just i → X
  fresh-never {i = i} e u h with never i (u i h)
  ... | ()

-- All that is known when a session was found that asks
record Asking (s b x i : Nat) (M : Member A) (Ms : List (Member A)) : Set where
  constructor asking
  field
    fine   : All (λ U → Fine x i (Member.session U)) (M ∷ Ms)
    alike  : Pairs Alike-members (M ∷ Ms)
    enough : charge (bare (M ∷ Ms)) ≤ b
    few    : length (M ∷ Ms) ≤ s
    good   : All (λ U → Right-one (Member.session U)) (M ∷ Ms)
    kin    : Pairs Akin (M ∷ Ms)
    known  : All (Known x) (M ∷ Ms)

asking-sound : (s b x i : Nat) (M : Member A) (Ms : List (Member A)) → Asking s b x i M Ms → Sound s b (commons s b x i (M ∷ Ms))
asking-sound s b x i M Ms (asking f a e l g k n) = sound (kept (refl , refl) (all-bare (M ∷ Ms) f) (pairs-coherent (M ∷ Ms) a) e (subst (_≤ s) (sym (map-length Member.session (M ∷ Ms))) l)) (all-bare (M ∷ Ms) g) k n

Asks : (s b x i : Nat) → Found A → Set
Asks s b x i nothing         = ⊤
Asks s b x i (just (M , Ms)) = Asking s b x i M Ms

found-asking : (s b x i n : Nat) (all : List (Member A)) → Sound s b (commons s b x i all) → Asks s b x i (taken called n all)
found-asking s b x i n all (sound (kept _ f c e l) g k w) =
  by (taken called n all) (taken-all _ called n all (all-in Member.session all f)) (taken-pairs Alike-members alike-flip called n all (coherent-pairs all c))
    (subst (Splits (bare all)) (taken-bare n all) (taken-splits n (bare all) c)) (taken-all _ called n all (all-in Member.session all g)) (taken-pairs Akin akin-flip called n all k) (taken-all _ called n all w)
  where
  by : (r : Found _) → All-found (λ U → Fine x i (Member.session U)) r → Pairs-found Alike-members r → Splits (bare all) (bare-found r) → All-found (λ U → Right-one (Member.session U)) r
     → Pairs-found Akin r → All-found (Known x) r → Asks s b x i r
  by nothing         _ _ _ _ _ _ = tt
  by (just (M , Ms)) f a R g k w = asking f a (subst (_≤ b) (Reordered.charged R) e) (subst (λ n → suc n ≤ s) (map-length Member.session Ms) (subst (_≤ s) (Reordered.as-many R) l)) g k w

------------------------------------------------------------------------
-- 5. A longer index, for a whole family

module Longer {A : Set} (s b x i : Nat) (n : Nat) (q : Question A) (S : Bounded A (Question.width q)) (e : Maybe Nat) (f : Nat) (Ms : List (Member A)) (S′ : Bounded A (Question.width q)) where

  M : Member A
  M = member (tagged (live n q S) e) f

  g : Member A → Member A
  g = given f e q S′ i

  new-one : Member A
  new-one = member (tagged (live n q S′) (just i)) f

  itself-served : served f e M ≡ true
  itself-served = trans (cong (λ b → if-kin b (no-other e e)) (==-self f)) (same e)
    where
    same : (e : Maybe Nat) → no-other e e ≡ true
    same nothing  = refl
    same (just j) = ==-self j

  as-given : map g (M ∷ Ms) ≡ new-one ∷ map g Ms
  as-given = cong (λ b → given-if b f q S′ i M ∷ map g Ms) itself-served

  -- What is known of each member beside the one that asks
  Beside : Member A → Set
  Beside U = Under i (Member.session U) × (f ≡ Member.family U → q ≡ asked-by U)

  -- Two members after it, by whom of them it serves
  two-members : (Q : Member A → Member A → Set) (U V : Member A)
              → ((v w : Tagged A) → (served f e U ≡ true) → (served f e V ≡ true) → Q (given-if true f q S′ i U) (given-if true f q S′ i V))
              → (served f e U ≡ true → served f e V ≡ false → Q (given-if true f q S′ i U) V)
              → (served f e U ≡ false → served f e V ≡ true → Q U (given-if true f q S′ i V)) → Q U V → Q (g U) (g V)
  two-members Q U V tt′ tf ft ff = by (served f e U) (served f e V) refl refl
    where
    by : (a c : Bool) → served f e U ≡ a → served f e V ≡ c → Q (given-if a f q S′ i U) (given-if c f q S′ i V)
    by true  true  h j = tt′ (Member.session U) (Member.session V) h j
    by true  false h j = tf h j
    by false true  h j = ft h j
    by false false h j = ff

  given-alike : (U V : Member A) → Beside U → Beside V → Alike-members U V → Alike-members (g U) (g V)
  given-alike U V (u , _) (v , _) h = two-members Alike-members U V (λ _ _ _ _ j a c → refl)
    (λ _ _ j a c → fresh-never (entry-of V) v (trans c (sym a))) (λ _ _ j a c → fresh-never (entry-of U) u (trans a (sym c))) h

  given-akin : (U V : Member A) → Beside U → Beside V → Akin U V → Akin (g U) (g V)
  given-akin U V (u , qu) (v , qv) h = two-members Akin U V (λ _ _ _ _ → akin (λ _ → refl) (λ _ _ _ → refl))
    (λ _ _ → akin qv (λ j a c → fresh-never (entry-of V) v (trans c (sym a)))) (λ _ _ → akin (λ r → sym (qu (sym r))) (λ j a c → fresh-never (entry-of U) u (trans a (sym c)))) h

  given-uniform : (U V : Member A) → Uniform M U → Uniform M V → Uniform U V → Uniform (g U) (g V)
  given-uniform U V mu mv h = two-members Uniform U V (λ _ _ _ _ _ → refl , refl) (λ _ no r → clash V mv no r) (λ no _ r → clash U mu no (sym r)) h
    where
    clash : {X : Set} (V : Member A) → Uniform M V → served f e V ≡ false → f ≡ Member.family V → X
    clash (member _ .f) h no refl with trans (sym no) (trans (cong (λ d → if-kin (f == f) (no-other e d)) (sym (fst (h refl)))) itself-served)
    ... | ()

  module _ (Q : Asking s b x i M Ms) (honest : (Bounded.used S′ ≡ places (Bounded.index S′))) (right : Right-one (tagged (live n q S′) (just i)))
           (fits : (Bounded.used S′ + charge (bare (others f e Ms))) ≤ b) where

    open Asking Q

    besides : All Beside (M ∷ Ms)
    besides = ((fst (snd (fst fine))) , (λ _ → refl)) , all-both (λ U F K → fst (snd F) , Akin.one-request K) Ms (snd fine) (fst kin)

    each-fine : (U : Member A) → Fine x i (Member.session U) → Fine x (suc i) (Member.session (g U))
    each-fine U (h , u , o) = by (served f e U)
      where
      by : (c : Bool) → Fine x (suc i) (Member.session (given-if c f q S′ i U))
      by true  = (honest , tt) , (λ j a → subst (λ k → suc k ≤ suc i) (just-reads a) (≤-refl (suc i))) , o
      by false = h , (λ j a → ≤-suc (suc j) i (u j a)) , o

    each-right : (U : Member A) → Right-one (Member.session U) → Right-one (Member.session (g U))
    each-right U h = by (served f e U)
      where
      by : (c : Bool) → Right-one (Member.session (given-if c f q S′ i U))
      by true  = right
      by false = h

    each-known : (U : Member A) → Known x U → Known x (g U)
    each-known U h = by (served f e U)
      where
      by : (c : Bool) → Known x (given-if c f q S′ i U)
      by true  = fst known
      by false = h

    now-asking : Asking s b x (suc i) new-one (map g Ms)
    now-asking = asking (subst (All _) as-given (all-map-to g each-fine (M ∷ Ms) fine)) (subst (Pairs Alike-members) as-given (pairs-map g given-alike (M ∷ Ms) besides alike))
      (subst (_≤ b) (sym (fst (given-charge f e q S′ i Ms (all-map (λ F → fst (snd F)) Ms (snd fine))))) fits) (subst (λ k → suc k ≤ s) (sym (map-length g Ms)) few)
      (subst (All _) as-given (all-map-to g each-right (M ∷ Ms) good)) (subst (Pairs Akin) as-given (pairs-map g given-akin (M ∷ Ms) besides kin)) (subst (All _) as-given (all-map-to g each-known (M ∷ Ms) known))

    -- No name and no request is changed.
    same-entries : map entry (bare (map g Ms)) ≡ map entry (bare Ms)
    same-entries = go Ms (snd besides)
      where
      go : (Us : List (Member A)) → All Beside Us → map entry (bare (map g Us)) ≡ map entry (bare Us)
      go []       h        = refl
      go (U ∷ Us) ((_ , r) , hs) = two _∷_ (by (served f e U) refl) (go Us hs)
        where
        by : (c : Bool) → served f e U ≡ c → entry (Member.session (given-if c f q S′ i U)) ≡ entry (Member.session U)
        by true  h = cong (called U ,_) (r (in-family f e U h))
        by false h = refl

------------------------------------------------------------------------
-- 6. One command

Replies : Seen A × Account A → Told A → Set
Replies e (o , P) = (seen o ≡ fst e) × (entries-of (as-pool P) ≡ snd e)

looked-up-sound : (s b x i k : Nat) (M : Member A) (Ms : List (Member A)) → Asking s b x i M Ms
                → Sound s b (snd (looked-up s b x i k (M , Ms))) × Replies (fresh (asked-by M) k , account s x (map entry (bare (M ∷ Ms)))) (looked-up s b x i k (M , Ms))
looked-up-sound {A} s b x i k M@(member (tagged (live n q S@(bounded _ _ _ u _)) e) f) Ms Q = by (growth w u o b) refl
  where
  w = wants S k
  o = charge (bare (others f e Ms))
  r = request (limited (u + w) S) k
  now = request-within (u + w) (limited (u + w) S) (refl , fst (fst (fst (Asking.fine Q))) , subst (u ≤_) (+-comm w u) (more w u)) k
  module L = Longer s b x i n q S e f Ms (snd r)
  by : (d : Keeping) → growth w u o b ≡ d → Sound s b (snd (looked-up-as s b x i k d (M , Ms))) × Replies (fresh q k , account s x (map entry (bare (M ∷ Ms)))) (looked-up-as s b x i k d (M , Ms))
  by stays _ = asking-sound s b x i M Ms Q , fst (request-good q 0 S (fst (Asking.good Q)) k) , refl
  by grows h = asking-sound s b x (suc i) L.new-one (map L.g Ms) next , fst (request-good q (u + w) S (fst (Asking.good Q)) k) , cong (λ es → account s x ((n , q) ∷ es)) (L.same-entries Q (fst (snd now)) right fits)
    where
    right = snd (request-good q (u + w) S (fst (Asking.good Q)) k)
    fits : (Bounded.used (snd r) + o) ≤ b
    fits = ≤-trans (Bounded.used (snd r) + o) ((u + w) + o) b (CA13D.Arithmetic.+-mono (Bounded.used (snd r)) (u + w) o o (snd (snd now)) (≤-refl o)) (growth-fits w u o b h)
    next = L.now-asking Q (fst (snd now)) right fits

private
  known-more : (x : Nat) {M : Member A} → Known x M → Known (suc x) M
  known-more x {M} h = ≤-suc (suc (Member.family M)) x h

  -- A new name isn't the name of an old family.
  new-family : (x : Nat) (T : Tagged A) (Ms : List (Member A)) → Tagged.entry T ≡ nothing → All (Known x) Ms → All (Akin (member T x)) Ms × All (Uniform (member T x)) Ms
  new-family x T []       z h        = tt , tt
  new-family x T (U ∷ Us) z (h , hs) = (akin (λ r → absurd r) (λ j a _ → is-nothing (trans (sym z) a)) , fst rest) , ((λ r → absurd r) , snd rest)
    where
    rest = new-family x T Us z hs
    absurd : {X : Set} → x ≡ Member.family U → X
    absurd r with never x (subst (λ k → suc k ≤ x) (sym r) h)
    ... | ()
    is-nothing : {X : Set} {j : Nat} → nothing ≡ just j → X
    is-nothing ()

told-kin : (s b : Nat) (c : Command A) → No-lookup c → (P : Commons A) → Sound s b P → Pairs Akin (Commons.members (snd (told c P))) × All (Known (Commons.next (snd (told c P)))) (Commons.members (snd (told c P)))
told-kin s b _ (open-new q@(question m ws f δ t)) (commons .s .b x i all) (sound (kept (refl , refl) _ _ _ _) _ k w) = by (length all < s)
  where
  by : (c : Bool) → let P′ = snd (on-open s b x i c all q) in Pairs Akin (Commons.members P′) × All (Known (Commons.next P′)) (Commons.members P′)
  by true  = (fst (new-family x _ all refl w) , k) , ≤-refl (suc x) , all-map (λ {U} → known-more x {U}) all w
  by false = k , w
told-kin s b _ (fork n) (commons .s .b x i all) Z@(sound (kept (refl , refl) _ _ _ _) _ k w) = by (length all < s) (taken called n all) (found-asking s b x i n all Z)
  where
  by : (c : Bool) (r : Found _) → Asks s b x i r → let P′ = snd (on-fork s b x i c all r) in Pairs Akin (Commons.members P′) × All (Known (Commons.next P′)) (Commons.members P′)
  by true  nothing                                            _ = k , w
  by false nothing                                            _ = k , w
  by false (just _)                                           _ = k , w
  by true  (just (M@(member (tagged (live _ q S) e) f) , Ms)) Q = ((akin (λ _ → refl) (λ _ _ _ → refl) , all-map (λ K → akin (Akin.one-request K) (Akin.one-family K)) Ms (fst (Asking.kin Q))) , Asking.kin Q)
    , known-more x {M} (fst (Asking.known Q)) , known-more x {M} (fst (Asking.known Q)) , all-map (λ {U} → known-more x {U}) Ms (snd (Asking.known Q))
told-kin s b _ (release n) (commons .s .b x i all) Z@(sound (kept (refl , refl) _ _ _ _) _ k w) = by (taken called n all) (found-asking s b x i n all Z)
  where
  by : (r : Found _) → Asks s b x i r → let P′ = snd (on-release s b x i all r) in Pairs Akin (Commons.members P′) × All (Known (Commons.next P′)) (Commons.members P′)
  by nothing         _ = k , w
  by (just (M , Ms)) Q = snd (Asking.kin Q) , snd (Asking.known Q)
told-kin s b _ (clear n bs) (commons .s .b x i all) Z@(sound (kept (refl , refl) _ _ _ _) _ k w) = by (taken called n all) (found-asking s b x i n all Z)
  where
  by : (r : Found _) → Asks s b x i r → let P′ = snd (on-clear s b x i bs all r) in Pairs Akin (Commons.members P′) × All (Known (Commons.next P′)) (Commons.members P′)
  by nothing                                              _ = k , w
  by (just (member (tagged (live n q S) nothing) f , Ms))  Q = Asking.kin Q , Asking.known Q
  by (just (member (tagged (live n q S) (just j)) f , Ms)) Q = go ((Bounded.used (evict bs S) + charge (bare Ms)) ≤ᵇ b)
    where
    go : (c : Bool) → let P′ = snd (smaller s b x i c n q (evict bs S) f Ms) in Pairs Akin (Commons.members P′) × All (Known (Commons.next P′)) (Commons.members P′)
    go true  = (all-both (λ U F K → akin (Akin.one-request K) (λ j a c → fresh-never (entry-of U) (fst (snd F)) (trans c (sym a)))) Ms (snd (Asking.fine Q)) (fst (Asking.kin Q)) , snd (Asking.kin Q)) , Asking.known Q
    go false = (all-map (λ K → akin (Akin.one-request K) (λ j ())) Ms (fst (Asking.kin Q)) , snd (Asking.kin Q)) , Asking.known Q

told-sound : (s b : Nat) (c : Command A) (P : Commons A) → Sound s b P → Sound s b (snd (told c P)) × Replies (expected-of c (entries-of (as-pool P))) (told c P)
told-sound {A} s b c P Z = by c
  where
  easy : (c : Command A) → No-lookup c → Sound s b (snd (told c P)) × Replies (expected-of c (entries-of (as-pool P))) (told c P)
  easy c no = sound (subst (λ r → Kept s b (snd r)) (told-bare c no P) (told-kept keep-all s b c (as-pool P) (Sound.as-one Z))) (snd was) (fst kin) (snd kin) , fst was
    where
    kin = told-kin s b c no P Z
    was = subst (Agrees (expected-of c (entries-of (as-pool P)))) (told-bare c no P) (told-good keep-all c (as-pool P) (Sound.good Z))
  look : (n k : Nat) (P : Commons A) → Sound s b P → Sound s b (snd (told (lookup n k) P)) × Replies (expected-of (lookup n k) (entries-of (as-pool P))) (told (lookup n k) P)
  look n k (commons .s .b x i all) Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) =
    subst (λ r → Sound s b (snd (told (lookup n k) (commons s b x i all))) × Replies (lookup-in s x k (map entry (bare all)) r) (told (lookup n k) (commons s b x i all)))
      (sym (trans (taken-map n (bare all)) (cong (map-found entry) (taken-bare n all)))) (go (taken called n all) (found-asking s b x i n all Z))
    where
    go : (r : Found A) → Asks s b x i r → Sound s b (snd (on-lookup s b x i k all r)) × Replies (lookup-in s x k (map entry (bare all)) (map-found entry (bare-found r))) (on-lookup s b x i k all r)
    go nothing         _ = Z , refl , refl
    go (just (M@(member (tagged (live _ _ _) _) _) , Ms)) Q = looked-up-sound s b x i k M Ms Q
  by : (c : Command A) → Sound s b (snd (told c P)) × Replies (expected-of c (entries-of (as-pool P))) (told c P)
  by (open-new q) = easy (open-new q) (open-new q)
  by (fork n)     = easy (fork n) (fork n)
  by (lookup n k) = look n k P Z
  by (release n)  = easy (release n) (release n)
  by (clear n bs) = easy (clear n bs) (clear n bs)

------------------------------------------------------------------------
-- 7. Any history

seen-in : List (Command A) → Commons A → List (Seen A)
seen-in cs P = map (λ r → seen (fst r)) (history cs P)

history-sound : (s b : Nat) (cs : List (Command A)) (P : Commons A) → Sound s b P → All (λ r → Sound s b (snd r)) (history cs P) × (seen-in cs P ≡ expected cs (entries-of (as-pool P)))
history-sound s b []       P Z = tt , refl
history-sound s b (c ∷ cs) P Z = (fst now , fst rest) , two _∷_ (fst (snd now)) (trans (snd rest) (cong (expected cs) (snd (snd now))))
  where
  now  = told-sound s b c P Z
  rest = history-sound s b cs (snd (told c P)) (fst now)

within : (s b : Nat) (cs : List (Command A)) → All (λ r → (charge (bare (Commons.members (snd r))) ≤ b) × (length (Commons.members (snd r)) ≤ s)) (history cs (none-yet s b))
within s b cs = all-map (λ {r} Z → Kept.enough (Sound.as-one Z) , subst (_≤ s) (map-length Member.session (Commons.members (snd r))) (Kept.few (Sound.as-one Z))) (history cs (none-yet s b)) (fst (history-sound s b cs (none-yet s b) (none-sound s b)))

as-expected : (s b : Nat) (cs : List (Command A)) → seen-in cs (none-yet s b) ≡ expected cs (account s 0 [])
as-expected s b cs = snd (history-sound s b cs (none-yet s b) (none-sound s b))

-- The same words as CA30K's pool, at any two budgets and with any rule there
as-in-CA30K : (p : Policy) (s b b′ : Nat) (cs : List (Command A)) → seen-in cs (none-yet s b) ≡ One-fresh.seen-in p cs (empty s b′)
as-in-CA30K p s b b′ cs = trans (as-expected s b cs) (sym (One-fresh.as-expected p s b′ cs))

------------------------------------------------------------------------
-- 8. Without a clear, one index serves all members of a family.

Not-clear : Command A → Set
Not-clear (clear _ _) = ⊥
Not-clear _           = ⊤

private
  uniform-found : (n : Nat) (all : List (Member A)) → Pairs Uniform all → Pairs-found Uniform (taken called n all)
  uniform-found n all = taken-pairs Uniform uniform-flip called n all

told-uniform : (s b : Nat) (c : Command A) → Not-clear c → (P : Commons A) → Sound s b P → Pairs Uniform (Commons.members P) → Pairs Uniform (Commons.members (snd (told c P)))
told-uniform s b (open-new q@(question m ws f δ t)) no (commons .s .b x i all) (sound (kept (refl , refl) _ _ _ _) _ _ w) H = by (length all < s)
  where
  by : (c : Bool) → Pairs Uniform (Commons.members (snd (on-open s b x i c all q)))
  by true  = snd (new-family x (tagged (live x q (bounded-by 0 m ws f δ t)) nothing) all refl w) , H
  by false = H
told-uniform s b (fork n) no (commons .s .b x i all) (sound (kept (refl , refl) _ _ _ _) _ _ _) H = by (length all < s) (taken called n all) (uniform-found n all H)
  where
  by : (c : Bool) (r : Found _) → Pairs-found Uniform r → Pairs Uniform (Commons.members (snd (on-fork s b x i c all r)))
  by true  nothing                                          _ = H
  by false nothing                                          _ = H
  by false (just _)                                         _ = H
  by true  (just (member (tagged (live _ q S) e) f , Ms)) (h , hs) = ((λ _ → refl , refl) , h) , h , hs
told-uniform s b (release n) no (commons .s .b x i all) (sound (kept (refl , refl) _ _ _ _) _ _ _) H = by (taken called n all) (uniform-found n all H)
  where
  by : (r : Found _) → Pairs-found Uniform r → Pairs Uniform (Commons.members (snd (on-release s b x i all r)))
  by nothing  _        = H
  by (just _) (_ , hs) = hs
told-uniform s b (clear n bs) () P Z H
told-uniform s b (lookup n k) no (commons .s .b x i all) (sound (kept (refl , refl) _ _ _ _) _ _ _) H = by (taken called n all) (uniform-found n all H)
  where
  by : (r : Found _) → Pairs-found Uniform r → Pairs Uniform (Commons.members (snd (on-lookup s b x i k all r)))
  by nothing                                              _        = H
  by (just (M@(member (tagged (live n q S) e) f) , Ms)) (h , hs) = go (growth (wants S k) (Bounded.used S) (charge (bare (others f e Ms))) b)
    where
    module L = Longer s b x i n q S e f Ms (snd (request (limited (Bounded.used S + wants S k) S) k))
    go : (d : Keeping) → Pairs Uniform (Commons.members (snd (looked-up-as s b x i k d (M , Ms))))
    go stays = h , hs
    go grows = subst (Pairs Uniform) L.as-given (pairs-map L.g L.given-uniform (M ∷ Ms) ((λ _ → refl , refl) , h) (h , hs))

united : (s b : Nat) (cs : List (Command A)) → All Not-clear cs → All (λ r → Pairs Uniform (Commons.members (snd r))) (history cs (none-yet s b))
united {A} s b cs no = go cs no (none-yet s b) (none-sound s b) tt
  where
  go : (cs : List (Command A)) → All Not-clear cs → (P : Commons A) → Sound s b P → Pairs Uniform (Commons.members P) → All (λ r → Pairs Uniform (Commons.members (snd r))) (history cs P)
  go []       no        P Z H = tt
  go (c ∷ cs) (n , no) P Z H = now , go cs no (snd (told c P)) (fst (told-sound s b c P Z)) now
    where now = told-uniform s b c n P Z H
