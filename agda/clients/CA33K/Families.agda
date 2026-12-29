{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33K, the part that runs: CA32S's pool with a map from each family to the names of its
-- members. The names of a family stand in a map of their own, by the same paths as the
-- sessions. So a longer index is handed out by a walk along both maps at once: it goes only
-- where a member of the family is, needs no search, and never meets another family.
--
-- The rows of the table stand in a map as well, under their identities. In CA32S they are a
-- list, and to replace a row passes over the rows of other families.
--
-- What is decided and told is CA32S's. No proof is here.
module CA33K.Families where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA28Q.Bounded using (Bounded ; Reply ; request ; evict ; bounded-by)
open import CA30K.Pool using (Question ; question ; live ; limited ; wants ; tagged ; Keeping ; stays ; grows ; Command ; open-new ; fork ; lookup ; release ; clear
  ; Outcome ; opened ; forked ; answered ; released ; cleared ; declined ; no-slot ; no-session ; shared)
open import CA31L.Common using (Member ; member ; entry-of ; given ; growth)
open import CA32K.Named public using (Path ; path ; Index ; leaf ; node ; find ; put ; drop ; map-maybe ; of-maybe ; Named ; named ; nobody ; serves)
open import CA32L.Thrift public using (Act ; each ; together ; Clearing ; left ; frees ; clearing)
open import CA32S.Indexed public using (given-up)

private variable
  A E : Set

------------------------------------------------------------------------
-- 1. Families

-- The names of the members of one family, each by its path
Group : Set
Group = Index ⊤

or-leaf : Maybe Group → Group
or-leaf nothing  = leaf
or-leaf (just G) = G

-- The members of the family that began with session f. A family without members isn't kept.
members-of : Nat → Index Group → Group
members-of f F = or-leaf (find F (path f))

join : (family name : Nat) → Index Group → Index Group
join f n F = go (path f)
  where
  go : Path → Index Group
  go p = put p (put (path n) tt (or-leaf (find F p))) F

keep-group : Path → Group → Index Group → Index Group
keep-group p leaf           F = drop p F
keep-group p G@(node _ _ _) F = put p G F

-- The name is looked up first, so that a compiled program has the way to it up to date.
leave : (family : Nat) → Path → Index Group → Index Group
leave f n F = go (path f)
  where
  without-name : Path → Group → Maybe ⊤ → Index Group
  without-name p G nothing   = F
  without-name p G (just tt) = keep-group p (drop n G) F
  at : Path → Group → Index Group
  at p G = without-name p G (find G n)
  go : Path → Index Group
  go p = at p (or-leaf (find F p))

-- One walk along a group and the sessions. What isn't in the group isn't met. A side without
-- members is handed on as it is. If it were a call that does nothing, a compiled program would
-- put the call off, and each walk would leave one more of them there.
if-there : Maybe ⊤ → (E → E) → Maybe E → Maybe E
if-there nothing   g x = x
if-there (just tt) g x = map-maybe g x

along       : (E → E) → Group → Index E → Index E
along-name  : (E → E) → Maybe ⊤ → (a b : Group) → Index E → Maybe E → Index E → Index E
along-left  : (E → E) → (a b : Group) → Index E → Maybe E → Index E → Index E
along-right : (E → E) → Group → Index E → Maybe E → Index E → Index E
along g leaf         T              = T
along g (node a y b) leaf           = leaf
along g (node a y b) (node l x r) = along-name g y a b l x r
along-name g nothing   a b l x r = along-left g a b l x r
along-name g (just tt) a b l x r = along-left g a b l (map-maybe g x) r
along-left g leaf           b l x r = along-right g b l x r
along-left g a@(node _ _ _) b l x r = along-right g b (along g a l) x r
along-right g leaf           l x r = node l x r
along-right g b@(node _ _ _) l x r = node l x (along g b r)

if-counted : Maybe ⊤ → Nat → Nat
if-counted nothing   n = 0
if-counted (just tt) n = n

total-along : (E → Nat) → Group → Index E → Nat
total-along w leaf         T              = 0
total-along w (node a y b) leaf           = 0
total-along w (node a y b) (node l x r) = if-counted y (of-maybe w x) + (total-along w a l + total-along w b r)

------------------------------------------------------------------------
-- 2. The rows, each under its identity: how many OTHERS refer to the entry, and its places

record Ledger : Set where
  constructor ledger
  field
    rows    : Index (Nat × Nat)
    charged : Nat

no-entries : Ledger
no-entries = ledger leaf 0

-- The two cases say the same, here and below. They are apart so that a compiled program has
-- the number of references, and doesn't put it off.
one-more : Maybe Nat → Ledger → Ledger
one-more nothing  L            = L
one-more (just j) (ledger R c) = go (path j)
  where
  by : Path → Maybe (Nat × Nat) → Ledger
  by p nothing            = ledger R c
  by p (just (zero , w))  = ledger (put p (1 , w) R) c
  by p (just (suc n , w)) = ledger (put p (suc (suc n) , w) R) c
  go : Path → Ledger
  go p = by p (find R p)

one-less : Maybe Nat → Ledger → Ledger
one-less nothing  L            = L
one-less (just j) (ledger R c) = go (path j)
  where
  by : Path → Maybe (Nat × Nat) → Ledger
  by p nothing            = ledger R c
  by p (just (zero , w))  = ledger (drop p R) (c - w)
  by p (just (suc n , w)) = ledger (put p (n , w) R) c
  go : Path → Ledger
  go p = by p (find R p)

-- The row goes, with all its references.
taken-off : Maybe Nat → Ledger → Ledger
taken-off nothing  L            = L
taken-off (just j) (ledger R c) = go (path j)
  where
  by : Path → Maybe (Nat × Nat) → Ledger
  by p nothing        = ledger R c
  by p (just (n , w)) = ledger (drop p R) (c - w)
  go : Path → Ledger
  go p = by p (find R p)

new-entry : (i others width : Nat) → Ledger → Ledger
new-entry i zero    w (ledger R c) = ledger (put (path i) (zero , w) R) (w + c)
new-entry i (suc n) w (ledger R c) = ledger (put (path i) (suc n , w) R) (w + c)

others-by : Nat → Ledger → Nat
others-by j L = by (find (Ledger.rows L) (path j))
  where
  by : Maybe (Nat × Nat) → Nat
  by nothing        = 0
  by (just (n , _)) = n

------------------------------------------------------------------------
-- 3. Commands

record Grouped (A : Set) : Set where
  constructor grouped
  field
    pool   : Named A
    groups : Index Group

nobody-yet : (slots budget : Nat) → Grouped A
nobody-yet s b = grouped (nobody s b) leaf

-- What is told, and the pool and the rows behind it
Done : Set → Set
Done A = (Outcome A × Grouped A) × Ledger

module _ {A : Set} where

  -- An index goes to each member that it serves. The one that asks is one of them.
  handed-out : (s b x i m : Nat) → Outcome A → (family : Nat) → Maybe Nat → (q : Question A) → Bounded A (Question.width q) → Index (Member A) → Index Group → Ledger → Done A
  handed-out s b x i m o f e q S′ T F L = go (members-of f F)
    where
    go : Group → Done A
    go G = (o , grouped (named s b x (suc i) m (along (given f e q S′ i) G T)) F) , new-entry i (total-along (serves f e) G T - 1) (Bounded.used S′) L

  looked-up : (s b x i m k : Nat) → Index (Member A) → Index Group → Keeping → Member A → (old off : Ledger) → Done A
  looked-up s b x i m k T F stays (member (tagged (live n q S) e) f) old off = same (request (limited 0 S) k)
    where
    same : Reply A (Question.width q) → Done A
    same (a , _) = (answered (Question.width q) a , grouped (named s b x i m T) F) , old
  looked-up s b x i m k T F grows (member (tagged (live n q S) e) f) old off = longer (request (limited (Bounded.used S + wants S k) S) k)
    where
    longer : Reply A (Question.width q) → Done A
    longer (a , S′) = handed-out s b x i m (answered (Question.width q) a) f e q S′ T F off

  on-lookup : (s b x i m k : Nat) → Index (Member A) → Index Group → Maybe (Member A) → Ledger → Done A
  on-lookup s b x i m k T F nothing                                         L = (declined no-session , grouped (named s b x i m T) F) , L
  on-lookup s b x i m k T F (just M@(member (tagged (live n q S) e) f)) L = beside-others (taken-off e L)
    where
    beside-others : Ledger → Done A
    beside-others off = looked-up s b x i m k T F (growth (wants S k) (Bounded.used S) (Ledger.charged off) b) M L off

  on-fork : (s b x i m : Nat) → Index (Member A) → Index Group → Bool → Maybe (Member A) → Ledger → Done A
  on-fork s b x i m T F _     nothing                                  L = (declined no-session , grouped (named s b x i m T) F) , L
  on-fork s b x i m T F false (just _)                                 L = (declined no-slot , grouped (named s b x i m T) F) , L
  on-fork s b x i m T F true  (just (member (tagged (live n q S) e) f)) L =
    (forked x shared , grouped (named s b (suc x) i (suc m) (put (path x) (member (tagged (live x q S) e) f) T)) (join f x F)) , one-more e L

  on-open : (s b x i m : Nat) → Index (Member A) → Index Group → Bool → Question A → Ledger → Done A
  on-open s b x i m T F false q                      L = (declined no-slot , grouped (named s b x i m T) F) , L
  on-open s b x i m T F true  q@(question w ws f δ r) L =
    (opened x , grouped (named s b (suc x) i (suc m) (put (path x) (member (tagged (live x q (bounded-by 0 w ws f δ r)) nothing) x) T)) (join x x F)) , L

  on-release : (s b x i m : Nat) → Path → Index (Member A) → Index Group → Maybe (Member A) → Ledger → Done A
  on-release s b x i m p T F nothing  L = (declined no-session , grouped (named s b x i m T) F) , L
  on-release s b x i m p T F (just M) L = (released , grouped (named s b x i (m - 1) (drop p T)) (leave (Member.family M) p F)) , one-less (entry-of M) L

  -- A clear by one member for itself. It stays in its family.
  smaller : (s b x i m : Nat) → Path → Index (Member A) → Index Group → Bool → (n : Nat) (q : Question A) → Bounded A (Question.width q) → Nat → Ledger → Done A
  smaller s b x i m p T F true  n q S′ f off = (cleared , grouped (named s b x (suc i) m (put p (member (tagged (live n q S′) (just i)) f) T)) F) , new-entry i 0 (Bounded.used S′) off
  smaller s b x i m p T F false n q S′ f off = (cleared , grouped (named s b x i m (put p (member (tagged (live n q (evict [] S′)) nothing) f) T)) F) , off

  on-clear : (s b x i m : Nat) → List Bool → Path → Index (Member A) → Index Group → Maybe (Member A) → Ledger → Done A
  on-clear s b x i m bs p T F nothing                                            L = (declined no-session , grouped (named s b x i m T) F) , L
  on-clear s b x i m bs p T F (just (member (tagged (live n q S) nothing) f))  L = (cleared , grouped (named s b x i m T) F) , L
  on-clear s b x i m bs p T F (just (member (tagged (live n q S) (just j)) f)) L = go (evict bs S) (one-less (just j) L)
    where
    go : Bounded A (Question.width q) → Ledger → Done A
    go S′ off = smaller s b x i m p T F ((Bounded.used S′ + Ledger.charged off) ≤ᵇ b) n q S′ f off

  -- CA32L's clear by several
  given-back : (s b x i m : Nat) → Index (Member A) → Index Group → Clearing → (q : Question A) → Bounded A (Question.width q) → (family entry : Nat) → Ledger → Done A
  given-back s b x i m T F left  q S′ f j L = (cleared , grouped (named s b x i m T) F) , L
  given-back s b x i m T F frees q S′ f j L = handed-out s b x i m cleared f (just j) q S′ T F (taken-off (just j) L)

  on-together : (s b x i m : Nat) → List Nat → List Bool → Path → Index (Member A) → Index Group → Maybe (Member A) → Ledger → Done A
  on-together s b x i m ns bs p T F nothing                                            L = (declined no-session , grouped (named s b x i m T) F) , L
  on-together s b x i m ns bs p T F (just (member (tagged (live n q S) nothing) f))  L = (cleared , grouped (named s b x i m T) F) , L
  on-together s b x i m ns bs p T F (just (member (tagged (live n q S) (just j)) f)) L = go (evict bs S)
    where
    go : Bounded A (Question.width q) → Done A
    go S′ = given-back s b x i m T F (clearing (others-by j L - given-up j ns (drop p T)) (Bounded.used S) (Bounded.used S′)) q S′ f j L

  by-family : Act A → Grouped A → Ledger → Done A
  by-family (each (open-new q))  (grouped (named s b x i m T) F) L = on-open s b x i m T F (m < s) q L
  by-family (each (fork n))     (grouped (named s b x i m T) F) L = on-fork s b x i m T F (m < s) (find T (path n)) L
  by-family (each (lookup n k)) (grouped (named s b x i m T) F) L = on-lookup s b x i m k T F (find T (path n)) L
  by-family (each (release n))  (grouped (named s b x i m T) F) L = go (path n)
    where
    go : Path → Done A
    go p = on-release s b x i m p T F (find T p) L
  by-family (each (clear n bs)) (grouped (named s b x i m T) F) L = go (path n)
    where
    go : Path → Done A
    go p = on-clear s b x i m bs p T F (find T p) L
  by-family (together n ns bs)   (grouped (named s b x i m T) F) L = go (path n)
    where
    go : Path → Done A
    go p = on-together s b x i m ns bs p T F (find T p) L

  -- One act, and what comes after it. The cases say the same. They are apart so that a compiled
  -- program has the charge, the number of sessions and the families up to date after each act.
  -- Only a longer index reads the families. Without `with-groups`, forks and releases are put
  -- off until then.
  numbers-too : (Grouped A → Ledger → List (Done A)) → Outcome A → Named A → Index Group → Ledger → List (Done A)
  numbers-too next o (named s b x i zero T)    F (ledger R zero)    = ((o , grouped (named s b x i zero T) F) , ledger R zero) ∷ next (grouped (named s b x i zero T) F) (ledger R zero)
  numbers-too next o (named s b x i zero T)    F (ledger R (suc c)) = ((o , grouped (named s b x i zero T) F) , ledger R (suc c)) ∷ next (grouped (named s b x i zero T) F) (ledger R (suc c))
  numbers-too next o (named s b x i (suc m) T) F (ledger R zero)    = ((o , grouped (named s b x i (suc m) T) F) , ledger R zero) ∷ next (grouped (named s b x i (suc m) T) F) (ledger R zero)
  numbers-too next o (named s b x i (suc m) T) F (ledger R (suc c)) = ((o , grouped (named s b x i (suc m) T) F) , ledger R (suc c)) ∷ next (grouped (named s b x i (suc m) T) F) (ledger R (suc c))

  with-groups : (Grouped A → Ledger → List (Done A)) → Outcome A → Named A → Index Group → Ledger → List (Done A)
  with-groups next o P leaf           L = numbers-too next o P leaf L
  with-groups next o P F@(node _ _ _) L = numbers-too next o P F L

  onward : (Grouped A → Ledger → List (Done A)) → Done A → List (Done A)
  onward next ((o , grouped P F) , L) = with-groups next o P F L

  families : List (Act A) → Grouped A → Ledger → List (Done A)
  families []       P L = []
  families (a ∷ as) P L = onward (families as) (by-family a P L)
