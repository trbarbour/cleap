{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32K, the comparison. For any history, the sessions under their names tell what
-- CA31S's list of sessions tells, and have the same table after each command (`told-same`,
-- `tables-same`). So the replies and the charge are CA31L's too (`replies-same`,
-- `charge-same`). The sessions behind each command are the same ones, but the list has the one
-- that was used last at its front, and the map has no such order (`alongside`, `Stands`).
module CA32K.Agree where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA13D.Arithmetic using (_≤ᵇ_ ; never ; +-cancel ; +-assoc ; +-comm)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; bounded-by ; request ; evict)
open import CA29I.Fresh using (All ; All-found ; taken-all)
open import CA29I.Pool using (taken-if)
open import CA30K.Charge using (==-self ; ==-reads)
open import CA30K.Pool using (Question ; question ; Live ; live ; limited ; wants ; taken ; beside ; Tagged ; tagged ; charge ; Keeping ; stays ; grows ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome)
open import CA31L.Common using (Member ; member ; Commons ; commons ; none-yet ; called ; bare ; served ; given ; given-if ; if-kin ; no-other ; growth ; Told ; told ; history)
open import CA31S.Counted using (Table ; table ; no-rows ; extended ; for-all ; how-many ; how-many-if ; Tabled ; told-by ; history-by ; less ; again)
import CA31S.Counted as Listed
import CA31S.Agree as Scan
open import CA32K.Laws
open import CA32K.Named

private variable
  A E : Set

private
  two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  all-map : {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
  all-map f []       h        = tt
  all-map f (x ∷ xs) (h , hs) = f h , all-map f xs hs

  all-both : {P Q R : E → Set} → ({x : E} → P x → Q x → R x) → (xs : List E) → All P xs → All Q xs → All R xs
  all-both f []       _        _        = tt
  all-both f (x ∷ xs) (h , hs) (g , gs) = f h g , all-both f xs hs gs

  all-onto : {P : E → Set} (g : E → E) (xs : List E) → All (λ x → P (g x)) xs → All P (map g xs)
  all-onto g []       h        = tt
  all-onto g (x ∷ xs) (h , hs) = h , all-onto g xs hs

  just-is : {x y : E} → just x ≡ just y → x ≡ y
  just-is {x = x} e = cong (λ { nothing → x ; (just y) → y }) e

------------------------------------------------------------------------
-- 1. A list of sessions, and one that is taken out of it

summed : (Member A → Nat) → List (Member A) → Nat
summed f []       = 0
summed f (M ∷ Ms) = f M + summed f Ms

Not : Nat → Member A → Set
Not n U = n ≡ called U → ⊥

-- No two have one name.
Apart : List (Member A) → Set
Apart []       = ⊤
Apart (M ∷ Ms) = All (Not (called M)) Ms × Apart Ms

record Part (n : Nat) (all : List (Member A)) (M : Member A) (Ms : List (Member A)) : Set where
  constructor part
  field
    its-name : n ≡ called M
    sum-is   : (f : Member A → Nat) → summed f all ≡ f M + summed f Ms
    nobody-else : All (Not n) Ms
    apart    : Apart Ms

Parted : Nat → List (Member A) → Maybe (Member A × List (Member A)) → Set
Parted n all nothing         = All (Not n) all
Parted n all (just (M , Ms)) = Part n all M Ms

parted : (n : Nat) (all : List (Member A)) → Apart all → Parted n all (taken called n all)
parted n []       a        = tt
parted {A} n (U ∷ Us) (a , as) = by (n == called U) refl
  where
  behind : (r : Maybe (Member A × List (Member A))) → (n == called U) ≡ false → Parted n Us r → All-found (Not (called U)) r → Parted n (U ∷ Us) (beside U r)
  behind nothing         e h                g        = (λ { refl → clash (trans (sym e) (==-self n)) }) , h
    where
    clash : false ≡ true → ⊥
    clash ()
  behind (just (M , Ms)) e (part i s o p) (g , gs) =
    part i (λ f → trans (cong (f U +_) (s f)) (swap (f U) (f M) (summed f Ms))) ((λ { refl → clash (trans (sym e) (==-self n)) }) , o) (gs , p)
    where
    clash : false ≡ true → ⊥
    clash ()
    swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
    swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))
  by : (b : Bool) → (n == called U) ≡ b → Parted n (U ∷ Us) (taken-if b called n U Us)
  by true  e = part (==-reads n (called U) e) (λ f → refl) (all-map (λ g i → g (trans (sym (==-reads n (called U) e)) i)) Us a) as
  by false e = behind (taken called n Us) e (parted n Us as) (taken-all (Not (called U)) called n Us a)

ones : (xs : List (Member A)) → summed (λ _ → 1) xs ≡ length xs
ones []       = refl
ones (_ ∷ xs) = cong suc (ones xs)

------------------------------------------------------------------------
-- 2. A map that has the sessions of a list, each under its name

record Stands (x : Nat) (T : Index (Member A)) (all : List (Member A)) : Set where
  constructor stands
  field
    named-so : (n : Nat) (M : Member A) → find T (path n) ≡ just M → n ≡ called M
    there    : All (λ U → find T (path (called U)) ≡ just U) all
    sums     : (f : Member A → Nat) → total f T ≡ summed f all
    apart    : Apart all
    under    : All (λ U → suc (called U) ≤ x) all

empty-stands : Stands {A} 0 leaf []
empty-stands = stands (λ n M ()) tt (λ f → refl) tt tt

private
  -- One for a member with this name
  has-name : Nat → Member A → Nat
  has-name n U = one-if (n == called U)

  none-so : (n : Nat) (all : List (Member A)) → All (Not n) all → summed (has-name n) all ≡ 0
  none-so n []       h        = refl
  none-so n (U ∷ Us) (h , hs) = by (n == called U) refl
    where
    by : (b : Bool) → (n == called U) ≡ b → one-if b + summed (has-name n) Us ≡ 0
    by true  e = ⊥-elim (h (==-reads n (called U) e))
    by false e = none-so n Us hs

absent : (x n : Nat) (T : Index (Member A)) (all : List (Member A)) → Stands x T all → All (Not n) all → find T (path n) ≡ nothing
absent x n T all Z h = by (find T (path n)) refl
  where
  one-there : (M : Member _) → find T (path n) ≡ just M → n ≡ called M → 0 ≡ suc (total (has-name n) (drop (path n) T))
  one-there M e i = trans (sym (none-so n all h)) (trans (sym (Stands.sums Z (has-name n))) (trans (total-drop (has-name n) (path n) T)
    (cong (_+ total (has-name n) (drop (path n) T)) (trans (cong (of-maybe (has-name n)) e) (cong one-if (trans (cong (n ==_) (sym i)) (==-self n)))))))
  by : (r : Maybe (Member _)) → find T (path n) ≡ r → find T (path n) ≡ nothing
  by nothing  e = e
  by (just M) e with one-there M e (Stands.named-so Z n M e)
  ... | ()

-- The scan and the map find the same session.
Meets : Nat → Index (Member A) → Maybe (Member A × List (Member A)) → Set
Meets n T nothing        = find T (path n) ≡ nothing
Meets n T (just (M , _)) = find T (path n) ≡ just M

meets : (x n : Nat) (T : Index (Member A)) (all : List (Member A)) → Stands x T all → Meets n T (taken called n all)
meets x n T all Z = by (taken called n all) (parted n all (Stands.apart Z)) (taken-all (λ U → find T (path (called U)) ≡ just U) called n all (Stands.there Z))
  where
  by : (r : Maybe (Member _ × List (Member _))) → Parted n all r → All-found (λ U → find T (path (called U)) ≡ just U) r → Meets n T r
  by nothing         h _       = absent x n T all Z h
  by (just (M , Ms)) h (g , _) = subst (λ n → find T (path n) ≡ just M) (sym (Part.its-name h)) g

private
  apart-path : (m n : Nat) → (m ≡ n → ⊥) → path m ≡ path n → ⊥
  apart-path m n d e = d (same-name m n e)

  -- Is it this name?
  which : (m n : Nat) → (m ≡ n) ⊎ (m ≡ n → ⊥)
  which m n = by (m == n) refl
    where
    clash : false ≡ true → ⊥
    clash ()
    by : (b : Bool) → (m == n) ≡ b → (m ≡ n) ⊎ (m ≡ n → ⊥)
    by true  e = inl (==-reads m n e)
    by false e = inr (λ { refl → clash (trans (sym e) (==-self m)) })

-- The rest of a pool, when the one with a name is out of the list. Whatever stands under that
-- name in the map, the others are found as before.
put-stands : (x n : Nat) (M : Member A) (T : Index (Member A)) (Ms : List (Member A)) → n ≡ called M → suc n ≤ x
           → ((k : Nat) (U : Member A) → find T (path k) ≡ just U → k ≡ called U)
           → All (λ U → find T (path (called U)) ≡ just U) Ms → All (Not n) Ms → Apart Ms → All (λ U → suc (called U) ≤ x) Ms
           → ((f : Member A → Nat) → total f (drop (path n) T) ≡ summed f Ms) → Stands x (put (path n) M T) (M ∷ Ms)
put-stands x .(called M) M T Ms refl l so th no ap un su = stands so′ (find-put (path n) M T , all-both (λ d h → trans (find-put-other (path n) _ M T (apart-path n _ d)) h) Ms no th)
  (λ f → trans (total-put f (path n) M T) (cong (f M +_) (su f))) (no , ap) (l , un)
  where
  n = called M
  so′ : (k : Nat) (U : Member _) → find (put (path n) M T) (path k) ≡ just U → k ≡ called U
  so′ k U e = by (which n k)
    where
    by : (n ≡ k) ⊎ (n ≡ k → ⊥) → k ≡ called U
    by (inl refl) = cong called (just-is (trans (sym (find-put (path n) M T)) e))
    by (inr d)    = so k U (trans (sym (find-put-other (path n) (path k) M T (apart-path n k d))) e)

private
  dropped : (x n : Nat) (T : Index (Member A)) (all : List (Member A)) (M : Member A) (Ms : List (Member A)) → Stands x T all → find T (path n) ≡ just M → Part n all M Ms
          → (f : Member A → Nat) → total f (drop (path n) T) ≡ summed f Ms
  dropped x n T all M Ms Z e P f = +-cancel (f M) (trans (cong (λ r → of-maybe f r + total f (drop (path n) T)) (sym e))
    (trans (sym (total-drop f (path n) T)) (trans (Stands.sums Z f) (Part.sum-is P f))))

-- A session that wasn't there
new-stands : (x : Nat) (M : Member A) (T : Index (Member A)) (all : List (Member A)) → called M ≡ x → Stands x T all → Stands (suc x) (put (path x) M T) (M ∷ all)
new-stands x M T all c Z = put-stands (suc x) x M T all (sym c) (≤-refl x) (Stands.named-so Z) (Stands.there Z) no (Stands.apart Z) (all-map (λ {U} → ≤-suc (suc (called U)) x) all (Stands.under Z))
  (λ f → trans (sym (trans (total-drop f (path x) T) (cong (λ r → of-maybe f r + total f (drop (path x) T)) (absent x x T all Z no)))) (Stands.sums Z f))
  where
  no : All (Not x) all
  no = all-map (λ { {U} l refl → never (called U) l }) all (Stands.under Z)

module _ {A : Set} (x n : Nat) (T : Index (Member A)) (all : List (Member A)) (M : Member A) (Ms : List (Member A))
         (Z : Stands x T all) (e : find T (path n) ≡ just M) (P : Part n all M Ms)
         (th : All-found (λ U → find T (path (called U)) ≡ just U) (just (M , Ms))) (un : All-found (λ U → suc (called U) ≤ x) (just (M , Ms))) where

  -- Another session under its name
  renewed-stands : (M′ : Member A) → n ≡ called M′ → Stands x (put (path n) M′ T) (M′ ∷ Ms)
  renewed-stands M′ c = put-stands x n M′ T Ms c (subst (λ k → suc k ≤ x) (sym (Part.its-name P)) (fst un)) (Stands.named-so Z) (snd th) (Part.nobody-else P) (Part.apart P) (snd un)
    (dropped x n T all M Ms Z e P)

  -- The one that was used comes to the front of the list, and the map stays.
  front-stands : Stands x T (M ∷ Ms)
  front-stands = stands (Stands.named-so Z) th (λ f → trans (Stands.sums Z f) (Part.sum-is P f)) (subst (λ k → All (Not k) Ms) (Part.its-name P) (Part.nobody-else P) , Part.apart P) un

  drop-stands : Stands x (drop (path n) T) Ms
  drop-stands = stands so (all-both (λ d h → trans (find-drop-other (path n) _ T (apart-path n _ d)) h) Ms (Part.nobody-else P) (snd th)) (dropped x n T all M Ms Z e P) (Part.apart P) (snd un)
    where
    clash : {X : Set} {U : Member A} → nothing ≡ just U → X
    clash ()
    so : (k : Nat) (U : Member A) → find (drop (path n) T) (path k) ≡ just U → k ≡ called U
    so k U h = by (which n k)
      where
      by : (n ≡ k) ⊎ (n ≡ k → ⊥) → k ≡ called U
      by (inl refl) = clash (trans (sym (find-drop (path n) T)) h)
      by (inr d)    = Stands.named-so Z k U (trans (sym (find-drop-other (path n) (path k) T (apart-path n k d))) h)

-- A change of all sessions that leaves the names
each-stands : (x : Nat) (g : Member A → Member A) (T : Index (Member A)) (all : List (Member A)) → ((U : Member A) → called (g U) ≡ called U) → Stands x T all → Stands x (each g T) (map g all)
each-stands x g T all c Z = stands so
  (all-onto g all (all-map (λ {U} h → trans (find-each g T (path (called (g U)))) (trans (cong (λ n → map-maybe g (find T (path n))) (c U)) (cong (map-maybe g) h))) all (Stands.there Z)))
  (λ f → trans (total-each f g T) (trans (Stands.sums Z (λ U → f (g U))) (sum-map f all))) (names all (Stands.apart Z))
  (all-onto g all (all-map (λ {U} → subst (λ n → suc n ≤ x) (sym (c U))) all (Stands.under Z)))
  where
  sum-map : (f : Member _ → Nat) (Us : List (Member _)) → summed (λ U → f (g U)) Us ≡ summed f (map g Us)
  sum-map f []       = refl
  sum-map f (U ∷ Us) = cong (f (g U) +_) (sum-map f Us)
  names : (Us : List (Member _)) → Apart Us → Apart (map g Us)
  names []       h        = tt
  names (U ∷ Us) (h , hs) = all-onto g Us (all-map (λ {V} d i → d (trans (sym (c U)) (trans i (c V)))) Us h) , names Us hs
  so : (n : Nat) (M : Member _) → find (each g T) (path n) ≡ just M → n ≡ called M
  so n M h = by (find T (path n)) refl (trans (sym (find-each g T (path n))) h)
    where
    by : (r : Maybe (Member _)) → find T (path n) ≡ r → map-maybe g r ≡ just M → n ≡ called M
    by (just U) e i = trans (Stands.named-so Z n U e) (trans (sym (c U)) (cong called (just-is i)))

------------------------------------------------------------------------
-- 3. Whom a longer index serves

given-name : (f : Nat) (e : Maybe Nat) (q : Question A) (S : Bounded A (Question.width q)) (i : Nat) (U : Member A) → called (given f e q S i U) ≡ called U
given-name f e q S i U = by (served f e U)
  where
  by : (b : Bool) → called (given-if b f q S i U) ≡ called U
  by true  = refl
  by false = refl

-- The one that asks is served.
serves-itself : (T : Tagged A) (f : Nat) → served f (Tagged.entry T) (member T f) ≡ true
serves-itself T f = trans (cong (λ b → if-kin b (no-other (Tagged.entry T) (Tagged.entry T))) (==-self f)) (by (Tagged.entry T))
  where
  by : (e : Maybe Nat) → no-other e e ≡ true
  by nothing  = refl
  by (just j) = ==-self j

how-many-sum : (f : Nat) (e : Maybe Nat) (Us : List (Member A)) → summed (serves f e) Us ≡ how-many f e Us
how-many-sum f e []       = refl
how-many-sum f e (U ∷ Us) = by (served f e U)
  where
  by : (b : Bool) → one-if b + summed (serves f e) Us ≡ how-many-if b (how-many f e Us)
  by true  = cong suc (how-many-sum f e Us)
  by false = how-many-sum f e Us

------------------------------------------------------------------------
-- 4. One command

-- The numbers are the same, and the map has the sessions of the list.
Beside : Named A → Commons A → Set
Beside (named s b x i m T) (commons s′ b′ x′ i′ all) = ((s ≡ s′) × (b ≡ b′) × (x ≡ x′) × (i ≡ i′)) × (m ≡ length all) × Stands x T all

-- The same is told, and the table is the same one.
Agrees : Step A → Tabled A → Set
Agrees r u = (fst (fst r) ≡ fst (fst u)) × (snd r ≡ snd u) × Beside (snd (fst r)) (snd (fst u))

private
  same-numbers : {s b x i : Nat} → (s ≡ s) × (b ≡ b) × (x ≡ x) × (i ≡ i)
  same-numbers = refl , refl , refl , refl

module _ {A : Set} (s b x i : Nat) (T : Index (Member A)) (all : List (Member A)) (t : Table) (Z : Stands x T all) where

  private
    m = length all

    Found : Set
    Found = Maybe (Member A × List (Member A))

    There Below : Member A → Set
    There U = find T (path (called U)) ≡ just U
    Below U = suc (called U) ≤ x

    fewer : (n : Nat) (M : Member A) (Ms : List (Member A)) → Part n all M Ms → m ≡ suc (length Ms)
    fewer n M Ms P = trans (sym (ones all)) (trans (Part.sum-is P (λ _ → 1)) (cong suc (ones Ms)))

    kept-as-is : (o : Outcome A) → Agrees ((o , named s b x i m T) , t) ((o , commons s b x i all) , t)
    kept-as-is o = refl , refl , same-numbers , refl , Z

  open-same : (c : Bool) (q : Question A) → Agrees (on-open s b x i m T c q t) (CA31L.Common.on-open s b x i c all q , t)
  open-same false q                    = kept-as-is _
  open-same true  q@(question w ws f δ r) = refl , refl , same-numbers , refl , new-stands x _ T all refl Z


  -- What is known of the session that the scan takes out, if there is one
  Taken : Nat → Found → Set
  Taken n r = Meets n T r × (Parted n all r × (All-found There r × All-found Below r))

  taken-is : (n : Nat) → Taken n (taken called n all)
  taken-is n = meets x n T all Z , parted n all (Stands.apart Z) , taken-all There called n all (Stands.there Z) , taken-all Below called n all (Stands.under Z)

  fork-same : (n : Nat) (c : Bool) (r : Found) → Taken n r → Agrees (on-fork s b x i m T c (find T (path n)) t) (CA31L.Common.on-fork s b x i c all r , Listed.fork-table c r t)
  fork-same n c nothing (e , _) = subst (λ g → Agrees (on-fork s b x i m T c g t) _) (sym e) (by c)
    where
    by : (c : Bool) → Agrees (on-fork s b x i m T c nothing t) (CA31L.Common.on-fork s b x i c all nothing , Listed.fork-table c nothing t)
    by true  = kept-as-is _
    by false = kept-as-is _
  fork-same n false (just (M , Ms)) (e , _) = subst (λ g → Agrees (on-fork s b x i m T false g t) (CA31L.Common.on-fork s b x i false all (just (M , Ms)) , t)) (sym e) (kept-as-is _)
  fork-same n true (just (M@(member (tagged (live k q S) j) f) , Ms)) (e , (P , (th , un))) =
    subst (λ g → Agrees (on-fork s b x i m T true g t) (CA31L.Common.on-fork s b x i true all (just (M , Ms)) , again j t)) (sym e)
      (refl , refl , same-numbers , cong suc (fewer n M Ms P) , new-stands x (member (tagged (live x q S) j) f) T (M ∷ Ms) refl (front-stands x n T all M Ms Z e P th un))

  release-same : (n : Nat) (r : Found) → Taken n r → Agrees (on-release s b x i m (path n) T (find T (path n)) t) (CA31L.Common.on-release s b x i all r , Listed.release-table r t)
  release-same n nothing (e , _) = subst (λ g → Agrees (on-release s b x i m (path n) T g t) (CA31L.Common.on-release s b x i all nothing , t)) (sym e) (kept-as-is _)
  release-same n (just (M , Ms)) (e , (P , (th , un))) =
    subst (λ g → Agrees (on-release s b x i m (path n) T g t) (CA31L.Common.on-release s b x i all (just (M , Ms)) , less (CA31L.Common.entry-of M) t)) (sym e)
      (refl , refl , same-numbers , cong (_- 1) (fewer n M Ms P) , drop-stands x n T all M Ms Z e P th un)

  lookup-same : (n k : Nat) (r : Found) → Taken n r → Agrees (on-lookup s b x i m k T (find T (path n)) t) (Listed.lookup-by s b x i k all r t)
  lookup-same n k nothing (e , _) = subst (λ g → Agrees (on-lookup s b x i m k T g t) (Listed.lookup-by s b x i k all nothing t)) (sym e) (kept-as-is _)
  lookup-same n k (just (M@(member U@(tagged (live n′ q S) j) f) , Ms)) (e , (P , (th , un))) =
    subst (λ g → Agrees (on-lookup s b x i m k T g t) (Listed.looked-up-by s b x i k (M , Ms) t)) (sym e) (by (growth (wants S k) (Bounded.used S) (Table.total off) b))
    where
    off = extended j t
    S′  = snd (request (limited (Bounded.used S + wants S k) S) k)
    g   = given f j q S′ i
    front = front-stands x n T all M Ms Z e P th un
    size : (M′ : Member A) → m ≡ length (M′ ∷ map g Ms)
    size M′ = trans (fewer n M Ms P) (cong suc (sym (CA29I.Fresh.map-length g Ms)))
    others-are : total (serves f j) T - 1 ≡ how-many f j Ms
    others-are = cong (_- 1) (trans (Stands.sums front (serves f j)) (two _+_ (cong one-if (serves-itself U f)) (how-many-sum f j Ms)))
    longer-is : g M ≡ member (tagged (live n′ q S′) (just i)) f
    longer-is = cong (λ b → given-if b f q S′ i M) (serves-itself U f)
    by : (c : Keeping) → Agrees (looked-up-as s b x i m k T c M t off) (Listed.grown c i (how-many f j Ms) t off (CA31L.Common.looked-up-as s b x i k c (M , Ms)))
    by stays = refl , refl , same-numbers , fewer n M Ms P , front
    by grows = refl , cong (λ h → for-all i h (Bounded.used S′) off) others-are , same-numbers , size (g M)
      , subst (λ M′ → Stands x (each g T) (M′ ∷ map g Ms)) longer-is (each-stands x g T (M ∷ Ms) (given-name f j q S′ i) front)

  clear-same : (n : Nat) (bs : List Bool) (r : Found) → Taken n r → Agrees (on-clear s b x i m bs (path n) T (find T (path n)) t) (Listed.clear-by s b x i bs all r t)
  clear-same n bs nothing (e , _) = subst (λ g → Agrees (on-clear s b x i m bs (path n) T g t) (Listed.clear-by s b x i bs all nothing t)) (sym e) (kept-as-is _)
  clear-same n bs (just (M@(member (tagged (live n′ q S) nothing) f) , Ms)) (e , (P , (th , un))) =
    subst (λ g → Agrees (on-clear s b x i m bs (path n) T g t) (Listed.cleared-by s b x i bs (M , Ms) t)) (sym e) (refl , refl , same-numbers , fewer n M Ms P , front-stands x n T all M Ms Z e P th un)
  clear-same n bs (just (M@(member (tagged (live n′ q S) (just j)) f) , Ms)) (e , (P , (th , un))) =
    subst (λ g → Agrees (on-clear s b x i m bs (path n) T g t) (Listed.cleared-by s b x i bs (M , Ms) t)) (sym e) (by ((Bounded.used S′ + Table.total off) ≤ᵇ b))
    where
    S′  = evict bs S
    off = less (just j) t
    by : (c : Bool) → Agrees (smaller s b x i m (path n) T c n′ q S′ f off) (Listed.smaller-by s b x i c n′ q S′ f Ms off)
    by true  = refl , refl , same-numbers , fewer n M Ms P , renewed-stands x n T all M Ms Z e P th un (member (tagged (live n′ q S′) (just i)) f) (Part.its-name P)
    by false = refl , refl , same-numbers , fewer n M Ms P , renewed-stands x n T all M Ms Z e P th un (member (tagged (live n′ q (evict [] S′)) nothing) f) (Part.its-name P)

step-same : (c : Command A) (P : Named A) (Q : Commons A) (t : Table) → Beside P Q → Agrees (step c P t) (told-by c Q t)
step-same (open-new q)  (named s b x i .(length all) T) (commons .s .b .x .i all) t ((refl , refl , refl , refl) , refl , Z) = open-same s b x i T all t Z (length all < s) q
step-same (fork n)     (named s b x i .(length all) T) (commons .s .b .x .i all) t ((refl , refl , refl , refl) , refl , Z) = fork-same s b x i T all t Z n (length all < s) (taken called n all) (taken-is s b x i T all t Z n)
step-same (lookup n k) (named s b x i .(length all) T) (commons .s .b .x .i all) t ((refl , refl , refl , refl) , refl , Z) = lookup-same s b x i T all t Z n k (taken called n all) (taken-is s b x i T all t Z n)
step-same (release n)  (named s b x i .(length all) T) (commons .s .b .x .i all) t ((refl , refl , refl , refl) , refl , Z) = release-same s b x i T all t Z n (taken called n all) (taken-is s b x i T all t Z n)
step-same (clear n bs) (named s b x i .(length all) T) (commons .s .b .x .i all) t ((refl , refl , refl , refl) , refl , Z) = clear-same s b x i T all t Z n bs (taken called n all) (taken-is s b x i T all t Z n)

------------------------------------------------------------------------
-- 5. Any history

onward-is : (next : Named A → Table → List (Step A)) (r : Step A) → onward next r ≡ r ∷ next (snd (fst r)) (snd r)
onward-is next ((o , named s b x i zero T)    , table rs zero)    = refl
onward-is next ((o , named s b x i zero T)    , table rs (suc w)) = refl
onward-is next ((o , named s b x i (suc m) T) , table rs zero)    = refl
onward-is next ((o , named s b x i (suc m) T) , table rs (suc w)) = refl

-- Two histories of one length, command by command
Along : List (Step A) → List (Tabled A) → Set
Along []       []       = ⊤
Along []       (_ ∷ _)  = ⊥
Along (_ ∷ _)  []       = ⊥
Along (r ∷ rs) (u ∷ us) = Agrees r u × Along rs us

along : (cs : List (Command A)) (P : Named A) (Q : Commons A) (t : Table) → Beside P Q → Along (steps cs P t) (history-by cs Q t)
along []       P Q t Z = tt
along {A} (c ∷ cs) P Q t Z = subst (λ us → Along (steps (c ∷ cs) P t) us) (sym (Scan.onward-is (history-by cs) (told-by c Q t)))
  (subst (λ rs → Along rs (told-by c Q t ∷ history-by cs (snd (fst (told-by c Q t))) (snd (told-by c Q t)))) (sym (onward-is (steps cs) (step c P t))) (by (step c P t) (told-by c Q t) (step-same c P Q t Z)))
  where
  by : (r : Step A) (u : Tabled A) → Agrees r u → Along (r ∷ steps cs (snd (fst r)) (snd r)) (u ∷ history-by cs (snd (fst u)) (snd u))
  by ((o , P′) , t′) ((.o , Q′) , .t′) (refl , refl , B) = (refl , refl , B) , along cs P′ Q′ t′ B

private
  read : {X : Set} (f : Step A → X) (g : Tabled A → X) → ((r : Step A) (u : Tabled A) → Agrees r u → f r ≡ g u) → (rs : List (Step A)) (us : List (Tabled A)) → Along rs us → map f rs ≡ map g us
  read f g h []       []       _        = refl
  read f g h (r ∷ rs) (u ∷ us) (k , ks) = two _∷_ (h r u k) (read f g h rs us ks)

  map-twice : {X Y Z : Set} (g : Y → Z) (f : X → Y) (xs : List X) → map g (map f xs) ≡ map (λ x → g (f x)) xs
  map-twice g f []       = refl
  map-twice g f (x ∷ xs) = cong (g (f x) ∷_) (map-twice g f xs)

module _ {A : Set} (s b : Nat) (cs : List (Command A)) where

  private
    R : List (Step A)
    R = steps cs (nobody s b) no-rows
    H : List (Tabled A)
    H = history-by cs (none-yet s b) no-rows

  alongside : Along R H
  alongside = along cs (nobody s b) (none-yet s b) no-rows ((refl , refl , refl , refl) , refl , empty-stands)

  told-same : map (λ r → fst (fst r)) R ≡ map (λ u → fst (fst u)) H
  told-same = read _ _ (λ r u h → fst h) R H alongside

  tables-same : map snd R ≡ map snd H
  tables-same = read _ _ (λ r u h → fst (snd h)) R H alongside

  -- What is told is CA31L's.
  replies-same : map (λ r → fst (fst r)) R ≡ map fst (history cs (none-yet s b))
  replies-same = trans told-same (trans (sym (map-twice fst fst H)) (cong (map fst) (Scan.history-same s b cs)))

  -- The total in the table is CA31L's charge.
  charge-same : map (λ r → Table.total (snd r)) R ≡ map (λ u → charge (bare (Commons.members (snd u)))) (history cs (none-yet s b))
  charge-same = trans (read _ _ (λ r u h → cong Table.total (fst (snd h))) R H alongside)
    (trans (pointwise H (Scan.total-same s b cs)) (trans (sym (map-twice (λ u → charge (bare (Commons.members (snd u)))) fst H)) (cong (map (λ u → charge (bare (Commons.members (snd u))))) (Scan.history-same s b cs))))
    where
    pointwise : (us : List (Tabled A)) → All (λ u → Table.total (snd u) ≡ charge (bare (Commons.members (snd (fst u))))) us
              → map (λ u → Table.total (snd u)) us ≡ map (λ u → charge (bare (Commons.members (snd (fst u))))) us
    pointwise []       h        = refl
    pointwise (u ∷ us) (h , hs) = two _∷_ h (pointwise us hs)
