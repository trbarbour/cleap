{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31L, the part that runs: CA30K's sessions, in families. A family is a session that was
-- opened, and all that were forked from it, directly or not. When a session needs a longer
-- index, the new one is for the whole family: every member that has the old index, or none,
-- refers to the new one from then on. A member that has another index keeps it. So no request
-- is ever compared with another one: who belongs together is known by who was forked from whom.
--
-- Commands, refusals, entries, identities and the charge are CA30K's. Nobody gives up places
-- for another family. No proof is here.
module CA31L.Common where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _==_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; Reply ; request ; evict ; bounded-by)
open import CA30K.Pool using (Question ; question ; Live ; live ; taken ; limited ; wants ; Tagged ; tagged ; Pool ; pool ; name-of ; charge-of ; charge
  ; Keeping ; stays ; grows ; keeping-if ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; opened ; forked ; answered ; released ; cleared ; declined
  ; no-slot ; no-session ; shared)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Members of families

record Member (A : Set) : Set where
  constructor member
  field
    session : Tagged A
    family  : Nat        -- the name of the session that was opened; no name is given twice

record Commons (A : Set) : Set where
  constructor commons
  field
    slots    : Nat
    budget   : Nat
    next     : Nat
    fresh-id : Nat
    members  : List (Member A)  -- the one that was used last comes first

none-yet : (slots budget : Nat) → Commons A
none-yet s b = commons s b 0 0 []

called : Member A → Nat
called M = name-of (Member.session M)

entry-of : Member A → Maybe Nat
entry-of M = Tagged.entry (Member.session M)

-- As CA30K's pool, without the families
bare : List (Member A) → List (Tagged A)
bare Ms = map Member.session Ms

as-pool : Commons A → Pool A
as-pool (commons s b x i Ms) = pool s b x i (bare Ms)

------------------------------------------------------------------------
-- 2. Whom a longer index serves

-- The first is the entry of the session that asks. Another one has the same places, or none.
no-other : Maybe Nat → Maybe Nat → Bool
no-other e        nothing  = true
no-other nothing  (just _) = false
no-other (just j) (just i) = j == i

if-kin : Bool → Bool → Bool
if-kin true  b = b
if-kin false b = false

served : (family : Nat) → Maybe Nat → Member A → Bool
served f e U = if-kin (f == Member.family U) (no-other e (entry-of U))

given-if : Bool → Nat → (q : Question A) → Bounded A (Question.width q) → Nat → Member A → Member A
given-if true  f q S i U = member (tagged (live (called U) q S) (just i)) f
given-if false f q S i U = U

given : Nat → Maybe Nat → (q : Question A) → Bounded A (Question.width q) → Nat → Member A → Member A
given f e q S i U = given-if (served f e U) f q S i U

-- The members that keep what they have
others    : Nat → Maybe Nat → List (Member A) → List (Member A)
others-if : Bool → Member A → List (Member A) → List (Member A)
others f e []       = []
others f e (U ∷ Us) = others-if (served f e U) U (others f e Us)
others-if true  U Us = Us
others-if false U Us = U ∷ Us

-- So many new places, so many that the session has, and what the others keep
growth : (new used kept budget : Nat) → Keeping
growth zero    u o b = stays
growth (suc n) u o b = keeping-if (((u + suc n) + o) ≤ᵇ b)

------------------------------------------------------------------------
-- 3. Commands

Told : Set → Set
Told A = Outcome A × Commons A

module _ {A : Set} where

  private
    Found : Set
    Found = Member A × List (Member A)

  looked-up-as : (s b x i k : Nat) → Keeping → Found → Told A
  looked-up-as s b x i k stays (M@(member (tagged (live n q S) e) f) , Ms) = same (request (limited 0 S) k)
    where
    same : Reply A (Question.width q) → Told A
    same (a , _) = answered (Question.width q) a , commons s b x i (M ∷ Ms)
  looked-up-as s b x i k grows (member (tagged (live n q S) e) f , Ms) = longer (request (limited (Bounded.used S + wants S k) S) k)
    where
    longer : Reply A (Question.width q) → Told A
    longer (a , S′) = answered (Question.width q) a , commons s b x (suc i) (member (tagged (live n q S′) (just i)) f ∷ map (given f e q S′ i) Ms)

  looked-up : (s b x i k : Nat) → Found → Told A
  looked-up s b x i k (M@(member T f) , Ms) = looked-up-as s b x i k (growth (wants (Live.held (Tagged.on T)) k) (charge-of T) (charge (bare (others f (Tagged.entry T) Ms))) b) (M , Ms)

  on-lookup : (s b x i k : Nat) → List (Member A) → Maybe Found → Told A
  on-lookup s b x i k all nothing  = declined no-session , commons s b x i all
  on-lookup s b x i k all (just F) = looked-up s b x i k F

  on-fork : (s b x i : Nat) → Bool → List (Member A) → Maybe Found → Told A
  on-fork s b x i _     all nothing                                          = declined no-session , commons s b x i all
  on-fork s b x i false all (just _)                                         = declined no-slot , commons s b x i all
  on-fork s b x i true  all (just (M@(member (tagged (live n q S) e) f) , Ms)) = forked x shared , commons s b (suc x) i (member (tagged (live x q S) e) f ∷ M ∷ Ms)

  on-open : (s b x i : Nat) → Bool → List (Member A) → Question A → Told A
  on-open s b x i false all q                      = declined no-slot , commons s b x i all
  on-open s b x i true  all q@(question m ws f δ t) = opened x , commons s b (suc x) i (member (tagged (live x q (bounded-by 0 m ws f δ t)) nothing) x ∷ all)

  on-release : (s b x i : Nat) → List (Member A) → Maybe Found → Told A
  on-release s b x i all nothing         = declined no-session , commons s b x i all
  on-release s b x i all (just (_ , Ms)) = released , commons s b x i Ms

  -- One member clears for itself, and the others keep the whole index.
  smaller : (s b x i : Nat) → Bool → (n : Nat) (q : Question A) (S′ : Bounded A (Question.width q)) → Nat → List (Member A) → Told A
  smaller s b x i true  n q S′ f Ms = cleared , commons s b x (suc i) (member (tagged (live n q S′) (just i)) f ∷ Ms)
  smaller s b x i false n q S′ f Ms = cleared , commons s b x i (member (tagged (live n q (evict [] S′)) nothing) f ∷ Ms)

  cleared-in : (s b x i : Nat) → List Bool → Found → Told A
  cleared-in s b x i bs (M@(member (tagged (live n q S) nothing) f) , Ms) = cleared , commons s b x i (M ∷ Ms)
  cleared-in s b x i bs (member (tagged (live n q S) (just j)) f , Ms)    = go (evict bs S)
    where
    go : Bounded A (Question.width q) → Told A
    go S′ = smaller s b x i ((Bounded.used S′ + charge (bare Ms)) ≤ᵇ b) n q S′ f Ms

  on-clear : (s b x i : Nat) → List Bool → List (Member A) → Maybe Found → Told A
  on-clear s b x i bs all nothing  = declined no-session , commons s b x i all
  on-clear s b x i bs all (just F) = cleared-in s b x i bs F

  told : Command A → Commons A → Told A
  told (open-new q)  (commons s b x i all) = on-open s b x i (length all < s) all q
  told (fork n)     (commons s b x i all) = on-fork s b x i (length all < s) all (taken called n all)
  told (lookup n k) (commons s b x i all) = on-lookup s b x i k all (taken called n all)
  told (release n)  (commons s b x i all) = on-release s b x i all (taken called n all)
  told (clear n bs) (commons s b x i all) = on-clear s b x i bs all (taken called n all)

  history : List (Command A) → Commons A → List (Told A)
  history []       P = []
  history (c ∷ cs) P = go (told c P)
    where
    go : Told A → List (Told A)
    go (o , P′) = (o , P′) ∷ history cs P′
