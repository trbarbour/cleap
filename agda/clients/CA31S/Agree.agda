{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31S, the comparison. For any history, the families with a table tell what CA31L's
-- tell, and have the same members with the same entries (`history-same`). The total of the
-- table is CA31L's charge after each command (`total-same`), so it is within the budget
-- (`total-within`). An identity to which nobody refers has no row, then or later, whether it
-- went by a release, by a clear, or since a longer index took its place (`stale-has-no-row`).
module CA31S.Agree where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; never)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; bounded-by ; evict ; request)
open import CA29I.Fresh using (All ; All-found ; taken-all)
open import CA30K.Pool using (Question ; question ; Live ; live ; taken ; limited ; wants ; Tagged ; tagged ; name-of ; charge-of ; charge ; emptied ; is ; referred ; references ; Keeping ; stays ; grows
  ; Command ; open-new ; fork ; lookup ; release ; clear)
open import CA30K.Charge using (==-self ; ==-reads ; ==-flip ; just-reads ; Under ; unknown ; Kept ; kept ; references-few)
open import CA31K.Table using (without-in)
open import CA31K.Rows
open import CA31L.Kept using (Akin ; akin ; Asking ; asking ; Asks ; found-asking ; Sound ; sound ; none-sound ; told-sound ; within)
open import CA31S.Counted

private variable
  A : Set

private
  all-map : {E : Set} {P Q : E → Set} → ({x : E} → P x → Q x) → (xs : List E) → All P xs → All Q xs
  all-map f []       h        = tt
  all-map f (x ∷ xs) (h , hs) = f h , all-map f xs hs

  all-bare : {P : Tagged A → Set} (Ms : List (Member A)) → All (λ M → P (Member.session M)) Ms → All P (bare Ms)
  all-bare []       h        = tt
  all-bare (M ∷ Ms) (h , hs) = h , all-bare Ms hs

------------------------------------------------------------------------
-- 1. Taking a member out of the pool

Same-bare : List (Member A) → Maybe (Member A × List (Member A)) → Set
Same-bare all nothing         = ⊤
Same-bare all (just (M , Ms)) = (j : Nat) → asked j (bare all) ≡ asked j (bare (M ∷ Ms))

taken-same : (s b : Nat) (n : Nat) (all : List (Member A)) {x i : Nat} → Sound s b (commons s b x i all) → Same-bare all (taken called n all)
taken-same s b n all Z = by (taken called n all) (subst (Same-asked (bare all)) (CA31L.Kept.taken-bare n all) (taken-asked n (bare all) (Kept.alike (Sound.as-one Z))))
  where
  by : (r : Maybe (Member _ × List (Member _))) → Same-asked (bare all) (CA31L.Kept.bare-found r) → Same-bare all r
  by nothing  h = tt
  by (just _) h = h

------------------------------------------------------------------------
-- 2. The row of the entry that is extended goes, and what is left is right for the others.
-- Whoever has that entry is of the same family, so all its references go.

private
  if-kin-both : (a : Bool) {b : Bool} → a ≡ true → if-kin a b ≡ b
  if-kin-both true  _ = refl
  if-kin-both false ()

  if-kin-second : (a : Bool) {b : Bool} → if-kin a b ≡ true → b ≡ true
  if-kin-second true  h = h
  if-kin-second false ()

  clash : {X : Set} {b : Bool} → b ≡ true → b ≡ false → X
  clash refl ()

  fresh-never : {X : Set} {i j : Nat} → suc j ≤ i → (i == j) ≡ true → X
  fresh-never {i = i} {j} u h with ==-reads i j h
  ... | refl with never i u
  ...   | ()

-- A member of another family has another entry.
Family-fits : Nat → Nat → Member A → Set
Family-fits f j U = entry-of U ≡ just j → f ≡ Member.family U

others-asked : (f j : Nat) (Us : List (Member A)) → All (Family-fits f j) Us → (k : Nat) → asked k (map (emptied (j ∷ [])) (bare Us)) ≡ asked k (bare (others f (just j) Us))
others-asked f j []       h        k = refl
others-asked f j (U@(member (tagged S nothing) g) ∷ Us)  (h , hs) k = by (served f (just j) U)
  where
  by : (b : Bool) → asked k (map (emptied (j ∷ [])) (bare Us)) ≡ asked k (bare (others-if b U (others f (just j) Us)))
  by true  = others-asked f j Us hs k
  by false = others-asked f j Us hs k
others-asked f j (U@(member (tagged S@(live _ _ _) (just l)) g) ∷ Us) (h , hs) k = by (l == j) refl (served f (just j) U) refl
  where
  T = tagged S (just l)
  rest = others-asked f j Us hs k
  by : (a : Bool) → (l == j) ≡ a → (c : Bool) → served f (just j) U ≡ c
     → asked k (CA30K.Pool.emptied-if (a || false) T ∷ map (emptied (j ∷ [])) (bare Us)) ≡ asked k (bare (others-if c U (others f (just j) Us)))
  by true  e true  d = rest
  by false e true  d = clash (if-kin-second (f == g) d) (trans (==-flip j l) e)
  by false e false d = cong (joined (is k (just l)) (charge-of T)) rest
  by true  e false d = clash (trans (if-kin-both (f == g) (trans (cong (f ==_) (sym (h (cong just (==-reads l j e))))) (==-self f))) (trans (==-flip j l) e)) d

others-asked-none : (f : Nat) (Us : List (Member A)) → (k : Nat) → asked k (bare Us) ≡ asked k (bare (others f nothing Us))
others-asked-none f []       k = refl
others-asked-none f (U@(member (tagged S nothing) g) ∷ Us)  k = by (served f nothing U)
  where
  by : (b : Bool) → asked k (bare Us) ≡ asked k (bare (others-if b U (others f nothing Us)))
  by true  = others-asked-none f Us k
  by false = others-asked-none f Us k
others-asked-none f (U@(member (tagged S (just l)) g) ∷ Us) k = by (served f nothing U) refl
  where
  by : (b : Bool) → served f nothing U ≡ b → joined (is k (just l)) (charge-of (tagged S (just l))) (asked k (bare Us)) ≡ asked k (bare (others-if b U (others f nothing Us)))
  by false e = cong (joined (is k (just l)) (charge-of (tagged S (just l)))) (others-asked-none f Us k)
  by true  e with if-kin-second (f == g) e
  ... | ()

extended-right : (M : Member A) (Ms : List (Member A)) (t : Table) → All (Akin M) Ms → Right (bare (M ∷ Ms)) t → Right (bare (others (Member.family M) (entry-of M) Ms)) (extended (entry-of M) t)
extended-right (member (tagged S nothing) f)              Ms t k (right (matches h d) s) = right (matches (λ j → trans (h j) (others-asked-none f Ms j)) d) s
extended-right (member (tagged S@(live _ _ _) (just j)) f) Ms t k R = right (matches (λ l → trans (Right.same off l) (trans (first l) (others-asked f j Ms fits l))) (Right.once off)) (Right.summed off)
  where
  T   = tagged S (just j)
  off = without-right (j ∷ []) (bare (member T f ∷ Ms)) t R
  fits = all-map (λ K e → Akin.one-family K j refl e) Ms k
  first : (l : Nat) → asked l (map (emptied (j ∷ [])) (bare (member T f ∷ Ms))) ≡ asked l (map (emptied (j ∷ [])) (bare Ms))
  first l = cong (λ b → asked l (CA30K.Pool.emptied-if (b || false) T ∷ map (emptied (j ∷ [])) (bare Ms))) (==-self j)

------------------------------------------------------------------------
-- 3. The new row has a reference for each member that is served.

-- What so many references say
so-many : Nat → Nat → Says
so-many zero    w = nothing
so-many (suc n) w = just (n , w)

private
  one-more : (n w : Nat) → joined true w (so-many n w) ≡ just (n , w)
  one-more zero    w = refl
  one-more (suc n) w = refl

for-all-is : (i n w : Nat) (rs : List Row) (t : Nat) → for-all i n w (table rs t) ≡ table (row i n w ∷ rs) (w + t)
for-all-is i zero    w rs t = refl
for-all-is i (suc n) w rs t = refl

module _ {A : Set} (f : Nat) (e : Maybe Nat) (q : Question A) (S : Bounded A (Question.width q)) (i : Nat) where

  private
    g : Member A → Member A
    g = given f e q S i

  given-asked : (Us : List (Member A)) → All (λ U → Under i (Member.session U)) Us
              → (asked i (bare (map g Us)) ≡ so-many (how-many f e Us) (Bounded.used S)) × ((k : Nat) → (k == i) ≡ false → asked k (bare (map g Us)) ≡ asked k (bare (others f e Us)))
  given-asked []       h        = refl , λ k d → refl
  given-asked (U ∷ Us) (h , hs) = by (served f e U)
    where
    w = Bounded.used S
    rest = given-asked Us hs
    not-new : (d : Maybe Nat) → ((j : Nat) → d ≡ just j → suc j ≤ i) → is i d ≡ false
    not-new nothing  u = refl
    not-new (just j) u = go (i == j) refl
      where
      go : (b : Bool) → (i == j) ≡ b → (i == j) ≡ false
      go false r = r
      go true  r = fresh-never {i = i} {j} (u j refl) r
    by : (b : Bool) → let Vs = bare (given-if b f q S i U ∷ map g Us) in
         (asked i Vs ≡ so-many (how-many-if b (how-many f e Us)) w) × ((k : Nat) → (k == i) ≡ false → asked k Vs ≡ asked k (bare (others-if b U (others f e Us))))
    by true  = trans (cong (λ b → joined b w (asked i (bare (map g Us)))) (==-self i)) (trans (cong (joined true w) (fst rest)) (one-more (how-many f e Us) w))
             , λ k d → trans (cong (λ b → joined b w (asked k (bare (map g Us)))) d) (snd rest k d)
    by false = trans (cong (λ b → joined b (charge-of (Member.session U)) (asked i (bare (map g Us)))) (not-new (entry-of U) h)) (fst rest)
             , λ k d → cong (joined (is k (entry-of U)) (charge-of (Member.session U))) (snd rest k d)

  others-all : {P : Member A → Set} (Us : List (Member A)) → All P Us → All P (others f e Us)
  others-all []       h        = tt
  others-all {P} (U ∷ Us) (h , hs) = by (served f e U)
    where
    by : (b : Bool) → All P (others-if b U (others f e Us))
    by true  = others-all Us hs
    by false = h , others-all Us hs

  for-all-right : (n : Nat) (Ms : List (Member A)) (t : Table) → All (λ U → Under i (Member.session U)) Ms → Right (bare (others f e Ms)) t
                → Right (bare (member (tagged (live n q S) (just i)) f ∷ map g Ms)) (for-all i (how-many f e Ms) (Bounded.used S) t)
  for-all-right n Ms (table rs t) u (right (matches h d) s) =
    subst (Right (bare (member (tagged (live n q S) (just i)) f ∷ map g Ms))) (sym (for-all-is i (how-many f e Ms) w rs t))
      (right (matches (λ k → by k (k == i) refl) (trans (h i) free , d)) (cong (Bounded.used S +_) s))
    where
    w = Bounded.used S
    now = given-asked Ms u
    free : asked i (bare (others f e Ms)) ≡ nothing
    free = nobody-has i (bare (others f e Ms)) (unknown i (bare (others f e Ms)) (all-bare (others f e Ms) (others-all Ms u)))
    by : (k : Nat) (b : Bool) → (k == i) ≡ b → pick b (how-many f e Ms , w) (find k rs) ≡ joined b w (asked k (bare (map g Ms)))
    by k false r = trans (h k) (sym (snd now k r))
    by k true  r with ==-reads k i r
    ... | refl = sym (trans (cong (joined true w) (fst now)) (one-more (how-many f e Ms) w))

------------------------------------------------------------------------
-- 4. One command

-- The same is told, and the table is right for the pool behind it.
Agrees : Tabled A → Told A → Set
Agrees r u = (fst r ≡ u) × Right (bare (Commons.members (snd u))) (snd r)

private
  unders : (s b x i : Nat) (M : Member A) (Ms : List (Member A)) → Asking s b x i M Ms → All (λ U → Under i (Member.session U)) Ms
  unders s b x i M Ms Q = all-map (λ F → fst (snd F)) Ms (snd (Asking.fine Q))

looked-up-same : (s b x i k : Nat) (M : Member A) (Ms : List (Member A)) (t : Table) → Asking s b x i M Ms → Right (bare (M ∷ Ms)) t
               → Agrees (looked-up-by s b x i k (M , Ms) t) (looked-up s b x i k (M , Ms))
looked-up-same s b x i k M@(member (tagged (live n q S) e) f) Ms t Q R =
  subst (λ m → One (growth w u m b) (growth w u (charge (bare (others f e Ms))) b)) (sym (total-is-charge (bare (others f e Ms)) off R′)) (by (growth w u (charge (bare (others f e Ms))) b))
  where
  w   = wants S k
  u   = Bounded.used S
  off = extended e t
  R′ : Right (bare (others f e Ms)) off
  R′ = extended-right M Ms t (fst (Asking.kin Q)) R
  One : Keeping → Keeping → Set
  One c d = Agrees (grown c i (how-many f e Ms) t off (looked-up-as s b x i k c (M , Ms))) (looked-up-as s b x i k d (M , Ms))
  by : (c : Keeping) → One c c
  by stays = refl , R
  by grows = refl , for-all-right f e q (snd (request (limited (Bounded.used S + wants S k) S) k)) i n Ms off (unders s b x i M Ms Q) R′

cleared-same : (s b x i : Nat) (bs : List Bool) (M : Member A) (Ms : List (Member A)) (t : Table) → Asking s b x i M Ms → Right (bare (M ∷ Ms)) t
             → Agrees (cleared-by s b x i bs (M , Ms) t) (cleared-in s b x i bs (M , Ms))
cleared-same s b x i bs (member (tagged (live n q S) nothing) f)       Ms t Q R = refl , R
cleared-same s b x i bs M@(member T@(tagged (live n q S) (just j)) f) Ms t Q R =
  subst (λ m → One ((Bounded.used S′ + m) ≤ᵇ b) ((Bounded.used S′ + charge (bare Ms)) ≤ᵇ b)) (sym (total-is-charge (bare Ms) off R′)) (by ((Bounded.used S′ + charge (bare Ms)) ≤ᵇ b))
  where
  S′  = evict bs S
  off = less (just j) t
  R′ : Right (bare Ms) off
  R′ = less-right T (bare Ms) t R
  One : Bool → Bool → Set
  One c d = Agrees (smaller-by s b x i c n q S′ f Ms off) (smaller s b x i d n q S′ f Ms)
  by : (c : Bool) → One c c
  by true  = refl , entered-right (live n q S′) i (bare Ms) off (all-bare Ms (unders s b x i M Ms Q)) R′
  by false = refl , right (matches (Right.same R′) (Right.once R′)) (Right.summed R′)

told-same : (s b : Nat) (c : Command A) (P : Commons A) (t : Table) → Sound s b P → Right (bare (Commons.members P)) t → Agrees (told-by c P t) (told c P)
told-same s b (open-new q@(question m ws f δ g)) (commons .s .b x i all) t (sound (kept (refl , refl) _ _ _ _) _ _ _) R = by (length all < s)
  where
  by : (d : Bool) → Agrees (on-open s b x i d all q , t) (on-open s b x i d all q)
  by true  = refl , right (matches (Right.same R) (Right.once R)) (Right.summed R)
  by false = refl , R
told-same {A} s b (fork n) (commons .s .b x i all) t Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) R = by (length all < s) (taken called n all) (taken-same s b n all Z)
  where
  by : (d : Bool) (r : Maybe (Member A × List (Member A))) → Same-bare all r → Agrees (on-fork s b x i d all r , fork-table d r t) (on-fork s b x i d all r)
  by true  nothing                                            _ = refl , R
  by false nothing                                            _ = refl , R
  by false (just _)                                           _ = refl , R
  by true  (just (M@(member (tagged (live m q S) e) f) , Ms)) g = refl , again-right (live m q S) (live x q S) e (bare Ms) t (reorder (bare all) (Member.session M) (bare Ms) t g R)
told-same {A} s b (lookup n k) (commons .s .b x i all) t Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) R = by (taken called n all) (taken-same s b n all Z) (found-asking s b x i n all Z)
  where
  by : (r : Maybe (Member A × List (Member A))) → Same-bare all r → Asks s b x i r → Agrees (lookup-by s b x i k all r t) (on-lookup s b x i k all r)
  by nothing         _ _ = refl , R
  by (just (M , Ms)) g Q = looked-up-same s b x i k M Ms t Q (reorder (bare all) (Member.session M) (bare Ms) t g R)
told-same {A} s b (release n) (commons .s .b x i all) t Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) R = by (taken called n all) (taken-same s b n all Z)
  where
  by : (r : Maybe (Member A × List (Member A))) → Same-bare all r → Agrees (on-release s b x i all r , release-table r t) (on-release s b x i all r)
  by nothing         _ = refl , R
  by (just (M , Ms)) g = refl , less-right (Member.session M) (bare Ms) t (reorder (bare all) (Member.session M) (bare Ms) t g R)
told-same {A} s b (clear n bs) (commons .s .b x i all) t Z@(sound (kept (refl , refl) _ _ _ _) _ _ _) R = by (taken called n all) (taken-same s b n all Z) (found-asking s b x i n all Z)
  where
  by : (r : Maybe (Member A × List (Member A))) → Same-bare all r → Asks s b x i r → Agrees (clear-by s b x i bs all r t) (on-clear s b x i bs all r)
  by nothing         _ _ = refl , R
  by (just (M , Ms)) g Q = cleared-same s b x i bs M Ms t Q (reorder (bare all) (Member.session M) (bare Ms) t g R)

------------------------------------------------------------------------
-- 5. Any history

Step-right : Tabled A → Set
Step-right r = Right (bare (Commons.members (snd (fst r)))) (snd r)

onward-is : (next : Commons A → Table → List (Tabled A)) (r : Tabled A) → onward next r ≡ r ∷ next (snd (fst r)) (snd r)
onward-is next ((o , P) , table rs zero)    = refl
onward-is next ((o , P) , table rs (suc n)) = refl

from-right : (s b : Nat) (cs : List (Command A)) (P : Commons A) (t : Table) → Sound s b P → Right (bare (Commons.members P)) t
           → (map fst (history-by cs P t) ≡ history cs P) × All Step-right (history-by cs P t)
from-right         s b []       P t Z R = refl , tt
from-right {A} s b (c ∷ cs) P t Z R = subst (λ H → (map fst H ≡ history (c ∷ cs) P) × All Step-right H) (sym (onward-is (history-by cs) (told-by c P t))) (by (told-by c P t) (told c P) (told-same s b c P t Z R) (fst (told-sound s b c P Z)))
  where
  by : (r : Tabled A) (u : Told A) → Agrees r u → Sound s b (snd u)
     → (map fst (r ∷ history-by cs (snd (fst r)) (snd r)) ≡ u ∷ history cs (snd u)) × All Step-right (r ∷ history-by cs (snd (fst r)) (snd r))
  by (u , t) .u (refl , R) Z = cong (u ∷_) (fst rest) , R , snd rest
    where rest = from-right s b cs (snd u) t Z R

private
  along : {E F : Set} (f : E → F) (Q : F → Set) (xs : List E) → All Q (map f xs) → All (λ x → Q (f x)) xs
  along f Q []       h        = tt
  along f Q (x ∷ xs) (h , hs) = h , along f Q xs hs

  both : {E : Set} {P Q R : E → Set} → ({x : E} → P x → Q x → R x) → (xs : List E) → All P xs → All Q xs → All R xs
  both f []       _        _        = tt
  both f (x ∷ xs) (h , hs) (g , gs) = f h g , both f xs hs gs

module _ {A : Set} (s b : Nat) (cs : List (Command A)) where

  private
    H : List (Tabled A)
    H = history-by cs (none-yet s b) no-rows

    all-right : (map fst H ≡ history cs (none-yet s b)) × All Step-right H
    all-right = from-right s b cs (none-yet s b) no-rows (none-sound s b) nothing-yet

    bounds : All (λ r → (charge (bare (Commons.members (snd (fst r)))) ≤ b) × (length (Commons.members (snd (fst r))) ≤ s)) H
    bounds = along fst (λ u → (charge (bare (Commons.members (snd u))) ≤ b) × (length (Commons.members (snd u)) ≤ s)) H (subst (All _) (sym (fst all-right)) (within s b cs))

  history-same : map fst H ≡ history cs (none-yet s b)
  history-same = fst all-right

  tables-right : All Step-right H
  tables-right = snd all-right

  total-same : All (λ r → Table.total (snd r) ≡ charge (bare (Commons.members (snd (fst r))))) H
  total-same = all-map (λ {r} R → total-is-charge (bare (Commons.members (snd (fst r)))) (snd r) R) H tables-right

  total-within : All (λ r → Table.total (snd r) ≤ b) H
  total-within = both (λ {r} e w → subst (_≤ b) (sym e) (fst w)) H total-same bounds

  rows-within : All (λ r → length (Table.rows (snd r)) ≤ s) H
  rows-within = both (λ {r} R w → few (Commons.members (snd (fst r))) (Table.rows (snd r)) (Right.rows-right R) (snd w)) H tables-right bounds
    where
    few : (Ms : List (Member A)) (rs : List Row) → Matches (bare Ms) rs → length Ms ≤ s → length rs ≤ s
    few Ms rs M l = ≤-trans (length rs) (references (bare Ms)) s (rows-few (bare Ms) rs M)
      (≤-trans (references (bare Ms)) (length (bare Ms)) s (references-few (bare Ms)) (subst (_≤ s) (sym (CA29I.Fresh.map-length Member.session Ms)) l))

------------------------------------------------------------------------
-- 6. A stale identity

-- Nobody refers to it, and it was given.
Lacks : Nat → Member A → Set
Lacks j M = is j (entry-of M) ≡ false

Gone : Nat → Commons A → Set
Gone j P = All (Lacks j) (Commons.members P) × (suc j ≤ Commons.fresh-id P)

private
  not-next : (j i : Nat) → suc j ≤ i → (j == i) ≡ false
  not-next j i l = go (j == i) refl
    where
    go : (b : Bool) → (j == i) ≡ b → (j == i) ≡ false
    go false r = r
    go true  r with ==-reads j i r
    ... | refl with never i l
    ...   | ()

told-gone : (j : Nat) (c : Command A) (P : Commons A) → Gone j P → Gone j (snd (told c P))
told-gone {A} j (open-new q@(question m ws f δ g)) (commons s b x i all) (h , l) = by (length all < s)
  where
  by : (d : Bool) → Gone j (snd (on-open s b x i d all q))
  by true  = (refl , h) , l
  by false = h , l
told-gone {A} j (fork n) (commons s b x i all) (h , l) = by (length all < s) (taken called n all) (taken-all (Lacks j) called n all h)
  where
  by : (d : Bool) (r : Maybe (Member A × List (Member A))) → All-found (Lacks j) r → Gone j (snd (on-fork s b x i d all r))
  by true  nothing                                          _        = h , l
  by false nothing                                          _        = h , l
  by false (just _)                                         _        = h , l
  by true  (just (member (tagged (live _ _ _) _) _ , Ms)) (g , gs) = (g , g , gs) , l
told-gone {A} j (lookup n k) (commons s b x i all) (h , l) = by (taken called n all) (taken-all (Lacks j) called n all h)
  where
  by : (r : Maybe (Member A × List (Member A))) → All-found (Lacks j) r → Gone j (snd (on-lookup s b x i k all r))
  by nothing                                                   _        = h , l
  by (just (M@(member (tagged (live n q S) e) f) , Ms)) (g , gs) = go (growth (wants S k) (Bounded.used S) (charge (bare (others f e Ms))) b)
    where
    S′ = snd (request (limited (Bounded.used S + wants S k) S) k)
    each : (Us : List (Member A)) → All (Lacks j) Us → All (Lacks j) (map (given f e q S′ i) Us)
    each []       a        = tt
    each (U ∷ Us) (a , as) = one (served f e U) , each Us as
      where
      one : (b : Bool) → Lacks j (given-if b f q S′ i U)
      one true  = not-next j i l
      one false = a
    go : (c : Keeping) → Gone j (snd (looked-up-as s b x i k c (M , Ms)))
    go stays = (g , gs) , l
    go grows = (not-next j i l , each Ms gs) , ≤-suc (suc j) i l
told-gone {A} j (release n) (commons s b x i all) (h , l) = by (taken called n all) (taken-all (Lacks j) called n all h)
  where
  by : (r : Maybe (Member A × List (Member A))) → All-found (Lacks j) r → Gone j (snd (on-release s b x i all r))
  by nothing  _        = h , l
  by (just _) (_ , gs) = gs , l
told-gone {A} j (clear n bs) (commons s b x i all) (h , l) = by (taken called n all) (taken-all (Lacks j) called n all h)
  where
  by : (r : Maybe (Member A × List (Member A))) → All-found (Lacks j) r → Gone j (snd (on-clear s b x i bs all r))
  by nothing                                                      _        = h , l
  by (just (member (tagged (live n q S) nothing) f , Ms))  (g , gs) = (g , gs) , l
  by (just (member (tagged (live n q S) (just o)) f , Ms)) (g , gs) = go ((Bounded.used (evict bs S) + charge (bare Ms)) ≤ᵇ b)
    where
    go : (c : Bool) → Gone j (snd (smaller s b x i c n q (evict bs S) f Ms))
    go true  = (not-next j i l , gs) , ≤-suc (suc j) i l
    go false = (refl , gs) , l

private
  lacks-all : (j : Nat) (Ms : List (Member A)) → All (Lacks j) Ms → asked j (bare Ms) ≡ nothing
  lacks-all j []       h        = refl
  lacks-all j (M ∷ Ms) (h , hs) = trans (cong (λ b → joined b (charge-of (Member.session M)) (asked j (bare Ms))) h) (lacks-all j Ms hs)

  no-row-lacks : (j : Nat) (Ms : List (Member A)) → asked j (bare Ms) ≡ nothing → All (Lacks j) Ms
  no-row-lacks j []       h = tt
  no-row-lacks j (M ∷ Ms) h = by (is j (entry-of M)) refl (asked j (bare Ms)) refl
    where
    by : (b : Bool) → is j (entry-of M) ≡ b → (r : Says) → asked j (bare Ms) ≡ r → All (Lacks j) (M ∷ Ms)
    by false e r d = e , no-row-lacks j Ms (trans (sym (cong (λ b → joined b (charge-of (Member.session M)) (asked j (bare Ms))) e)) h)
    by true  e nothing  d with trans (sym (trans (cong (λ b → joined b (charge-of (Member.session M)) (asked j (bare Ms))) e) (cong (joined true (charge-of (Member.session M))) d))) h
    ... | ()
    by true  e (just _) d with trans (sym (trans (cong (λ b → joined b (charge-of (Member.session M)) (asked j (bare Ms))) e) (cong (joined true (charge-of (Member.session M))) d))) h
    ... | ()

stale-has-no-row : (s b : Nat) (P : Commons A) (t : Table) → Sound s b P → Right (bare (Commons.members P)) t → (j : Nat) → suc j ≤ Commons.fresh-id P → find j (Table.rows t) ≡ nothing
                 → (cs : List (Command A)) → All (λ r → find j (Table.rows (snd r)) ≡ nothing) (history-by cs P t)
stale-has-no-row {A} s b P t Z R j l h cs = both (λ {r} R′ g → trans (Right.same R′ j) (lacks-all j (Commons.members (snd (fst r))) (fst g))) (history-by cs P t) (snd steps)
  (along fst (λ u → Gone j (snd u)) (history-by cs P t) (subst (All _) (sym (fst steps)) (go cs P (no-row-lacks j (Commons.members P) (trans (sym (Right.same R j)) h) , l))))
  where
  steps = from-right s b cs P t Z R
  go : (cs : List (Command A)) (P : Commons A) → Gone j P → All (λ u → Gone j (snd u)) (history cs P)
  go []       P g = tt
  go (c ∷ cs) P g = told-gone j c P g , go cs (snd (told c P)) (told-gone j c P g)
