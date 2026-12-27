{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a letter and then numbers:
--   b    the replies of the tree of steps, with the limit
--   u    the places of the session behind each step, then what the account says is made
--   n    the control: the same tree with CA27G's own sessions, which have no limit
--   f    the control: the search once, and then CA25F's `pick` from the start for each number
--   w    wrong on purpose: a part that is dropped gets all paths back, not only its own
-- the limit, the tree of steps, fuel, how many keys are requested, the keys, how many are
-- decided, each with its key and 0 or 1, and the tree of the program: 0 and a number for an
-- answer, 1 for a failure, and 2, a key and the two sides for a draw. The tree of steps is 0
-- for none, 1 and a number, or 2, how many bits and the bits for a drop, and after either one
-- the steps below and the steps beside. `n` passes over drops.
module CA28Q.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA22H.Index using (start)
open import CA23P.Select using (from-index)
open import CA25F.Select using (Path ; Won ; pick)
open import CA27G.Index using (Session ; session ; Held ; Place ; same ; split ; unread ; read ; ready ; seat ; opened ; ask ; winning)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import CA28Q.Bounded
open import CA28Q.Forks
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

private variable
  A : Set
  m : Nat

record Request : Set where
  constructor request′
  field
    limit : Nat
    asked : Forks
    fuel  : Nat
    width : Nat
    keys  : Keys width
    given : Decisions
    plan  : Tree Nat

private
  Reader : Set → Set
  Reader B = List Nat → Maybe (B × List Nat)

  -- One reader, and then another that may depend on what was read
  infixl 1 _then-read_
  _then-read_ : {B C : Set} → Reader B → (B → Reader C) → Reader C
  (p then-read q) ns with p ns
  ... | nothing        = nothing
  ... | just (x , ns′) = q x ns′

  done : {B : Set} → B → Reader B
  done x ns = just (x , ns)

  one : Reader Nat
  one []       = nothing
  one (n ∷ ns) = just (n , ns)

  repeatedly : {B : Set} → Nat → Reader B → Reader (List B)
  repeatedly zero    p = done []
  repeatedly (suc n) p = p then-read λ x → repeatedly n p then-read λ xs → done (x ∷ xs)

  wanted : (m : Nat) → Reader (Keys m)
  wanted zero    = done tt
  wanted (suc m) = one then-read λ n → wanted m then-read λ ks → done (key n , ks)

  decision : Reader (ID × Bool)
  decision = one then-read λ n → one then-read λ b → done (key n , bit b)

  -- The first argument bounds the depth.
  program-tree : Nat → Reader (Tree Nat)
  program-node : Nat → Nat → Reader (Tree Nat)
  program-tree zero    ns = nothing
  program-tree (suc d) ns = (one then-read program-node d) ns
  program-node d 0 = one then-read λ v → done (ret v)
  program-node d 1 = done fail
  program-node d 2 = one then-read λ n → program-tree d then-read λ l → program-tree d then-read λ r → done (choice (key n) l r)
  program-node d _ = λ _ → nothing

  forks : Nat → Reader Forks
  fork  : Nat → Nat → Reader Forks
  forks zero    ns = nothing
  forks (suc d) ns = (one then-read fork d) ns
  fork d 0 = done none
  fork d 1 = one then-read λ k → forks d then-read λ below → forks d then-read λ beside → done (number k then below beside beside)
  fork d 2 = one then-read λ n → repeatedly n one then-read λ bs → forks d then-read λ below → forks d then-read λ beside → done (drop (map bit bs) then below beside beside)
  fork d _ = λ _ → nothing

  whole : Nat → Reader Request
  whole d = one then-read λ l → forks d then-read λ F → one then-read λ f → one then-read λ m → wanted m then-read λ ws →
    one then-read λ p → repeatedly p decision then-read λ δ → program-tree d then-read λ t → done (request′ l F f m ws δ t)

  length : {B : Set} → List B → Nat
  length []       = 0
  length (_ ∷ xs) = suc (length xs)

  parsed : List Char → Maybe Request
  parsed cs with numbers (suc (length cs)) cs
  ... | nothing = nothing
  ... | just ns with whole (suc (length ns)) ns
  ...   | just (q , []) = just q
  ...   | _             = nothing

begun : (q : Request) → Bounded Nat (Request.width q)
begun (request′ l F f m ws δ t) = bounded-by l m ws f δ t

------------------------------------------------------------------------
-- The controls

unlimited : Forks → Session A m → List (Maybe (Won m A))
unlimited none                              i = []
unlimited {A = A} {m = m} (number k then below beside rest) i = go (ask i k)
  where
  go : Maybe (Won m A) × Session A m → List (Maybe (Won m A))
  go (a , i′) = a ∷ (unlimited below i′ ++ unlimited rest i)
unlimited (drop _ then below beside rest)   i = unlimited below i ++ unlimited rest i

each-anew : (m : Nat) → Keys m → Decisions → List (Path A) → Forks → List (Maybe (Won m A))
each-anew m ws δ cs none                              = []
each-anew m ws δ cs (number k then below beside rest) = pick m δ ws cs k ∷ (each-anew m ws δ cs below ++ each-anew m ws δ cs rest)
each-anew m ws δ cs (drop _ then below beside rest)   = each-anew m ws δ cs below ++ each-anew m ws δ cs rest

carelessly    : (m : Nat) (fs : Bits m) → List Bool → List (Path A) → Held A m fs → Held A m fs
carelessly-at : (m : Nat) (fs : Bits m) → Bool → List Bool → List (Path A) → Place (Held A m fs) → Place (Held A m fs)
carelessly m       fs           []       cs t          = seat m fs (ready cs)
carelessly zero    _            (_ ∷ _)  cs c          = c
carelessly (suc m) (false , fs) (b ∷ bs) cs t          = carelessly m fs (b ∷ bs) cs t
carelessly (suc m) (true , fs)  (b ∷ bs) cs (unread c) = unread c
carelessly (suc m) (true , fs)  (b ∷ bs) cs (read p)   = read (carelessly-at m fs b bs cs p)
carelessly-at m fs b     bs cs (same s t)    = same s (carelessly m fs bs cs t)
carelessly-at m fs false bs cs (split s l r) = split s (carelessly m fs bs cs l) r
carelessly-at m fs true  bs cs (split s l r) = split s l (carelessly m fs bs cs r)

wrong-replies : Forks → Bounded A m → List (Maybe (Won m A))
wrong-replies none                              S = []
wrong-replies {A = A} {m = m} (number k then below beside rest) S = go (request S k)
  where
  go : Reply A m → List (Maybe (Won m A))
  go (a , S′) = a ∷ (wrong-replies below S′ ++ wrong-replies rest S)
wrong-replies {m = m} (drop bs then below beside rest) S@(bounded l cs s u (session ws δ fs t)) =
  wrong-replies below (bounded l cs s u (session ws δ fs (carelessly m fs bs cs t))) ++ wrong-replies rest S

------------------------------------------------------------------------

counts : List (Bounded Nat m) → Nat → String
counts []       n = "/ " & primShowNat n & "\n"
counts (S ∷ Ss) n = primShowNat (places (Bounded.index S)) & " " & counts Ss n

served : Char → Request → String
served 'b' q = shown _ (replies (Request.asked q) (begun q))
served 'u' q = counts (sessions (Request.asked q) (begun q)) (built (Request.asked q) (begun q))
served 'n' (request′ l F f m ws δ t) = shown m (unlimited F (opened m ws f δ t))
served 'f' (request′ l F f m ws δ t) = shown m (each-anew m ws δ (winning (from-index f δ (start m ws δ) t)) F)
served 'w' q = shown _ (wrong-replies (Request.asked q) (begun q))
served _   _ = "not a request\n"

line-of : List Char → String
line-of []       = ""
line-of (e ∷ cs) with parsed cs
... | nothing = "not a request\n"
... | just q  = served e q

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line-of l & each ls

------------------------------------------------------------------------
-- For the measurement of what is shared: all sessions behind the steps of each line

record Sessions : Set where
  constructor all-of
  field
    {width} : Nat
    held    : List (Bounded Nat width)

kept-sessions : String → List Sessions
kept-sessions input = each (lines (primStringToList input))
  where
  each : List (List Char) → List Sessions
  each []             = []
  each ([] ∷ ls)      = each ls
  each ((_ ∷ cs) ∷ ls) with parsed cs
  ... | nothing = all-of {zero} [] ∷ each ls
  ... | just q  = all-of (sessions (Request.asked q) (begun q)) ∷ each ls
