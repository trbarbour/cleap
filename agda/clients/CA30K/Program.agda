{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30K, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a letter and then numbers:
--   k    what a pool tells after each command, if nobody gives up places
--   o    the same, if the entries that weren't used for the longest time are given up
--   p q  for k and o: the charge after each command, and how many references there are
--   a b  the control: as k and o, with CA29I's pool, which charges each session by itself
--   c d  for a and b: the charge after each command, and how many sessions there are
--   f    the control: names and requests only, and a selection from the start for each number
--   w    wrong on purpose, as p: a longer index is written into the entry that is shared
-- the slots, the budget, how many requests, the requests, how many commands, the commands. A
-- request is the fuel, how many keys, the keys, how many are decided, each with its key and 0
-- or 1, and the tree: 0 and a number for an answer, 1 for a failure, and 2, a key and the two
-- sides for a draw. A command is 0 and which request for a new session, 1 and a name for a
-- fork, 2, a name and a number for a lookup, 3 and a name for a release, and 4, a name, how
-- many bits and the bits for a part to clear.
module CA30K.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import CA29I.Fresh as F using (Seen ; expected ; account)
import CA29I.Pool as Each
open import CA30K.Pool
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Asked : Set where
  constructor asked
  field
    slots    : Nat
    budget   : Nat
    commands : List (Command Nat)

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

  wrong : {B : Set} → Reader B
  wrong _ = nothing

  one : Reader Nat
  one []       = nothing
  one (n ∷ ns) = just (n , ns)

  repeatedly : {B : Set} → Nat → Reader B → Reader (List B)
  repeatedly zero    p = done []
  repeatedly (suc n) p = p then-read λ x → repeatedly n p then-read λ xs → done (x ∷ xs)

  many : {B : Set} → Reader B → Reader (List B)
  many p = one then-read λ n → repeatedly n p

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
  program-node d _ = wrong

  request-with : Nat → Reader (Question Nat)
  request-with d = one then-read λ f → one then-read λ m → wanted m then-read λ ws → many decision then-read λ δ → program-tree d then-read λ t → done (question m ws f δ t)

  number-in : List (Question Nat) → Nat → Reader (Command Nat)
  number-in []       _       = wrong
  number-in (q ∷ _)  zero    = done (open-new q)
  number-in (_ ∷ qs) (suc n) = number-in qs n

  command : List (Question Nat) → Nat → Reader (Command Nat)
  command qs 0 = one then-read number-in qs
  command qs 1 = one then-read λ n → done (fork n)
  command qs 2 = one then-read λ n → one then-read λ k → done (lookup n k)
  command qs 3 = one then-read λ n → done (release n)
  command qs 4 = one then-read λ n → many one then-read λ bs → done (clear n (map bit bs))
  command qs _ = wrong

  whole : Nat → Reader Asked
  whole d = one then-read λ s → one then-read λ b → many (request-with d) then-read λ qs → many (one then-read command qs) then-read λ cs → done (asked s b cs)

  parsed : List Char → Maybe Asked
  parsed cs with numbers (suc (length cs)) cs
  ... | nothing = nothing
  ... | just ns with whole (suc (length ns)) ns
  ...   | just (q , []) = just q
  ...   | _             = nothing

------------------------------------------------------------------------

private
  refusal : Refusal → String
  refusal no-slot    = "no slot"
  refusal no-session = "no session"

  -- `shown` ends with a new line.
  reply : (m : Nat) → Maybe (Won m Nat) → String
  reply m a = shown m (a ∷ [])

  said : Outcome Nat → String
  said (opened x)        = "new " & primShowNat x & "\n"
  said (forked x shared) = "shared " & primShowNat x & "\n"
  said (forked x cold)   = "cold " & primShowNat x & "\n"
  said (answered m a)    = reply m a
  said released          = "released\n"
  said cleared           = "cleared\n"
  said (declined r)      = refusal r & "\n"

  said-of : Seen Nat → String
  said-of (F.opened x)     = "new " & primShowNat x & "\n"
  said-of (F.forked x)     = "fork " & primShowNat x & "\n"
  said-of (F.answered m a) = reply m a
  said-of F.released       = "released\n"
  said-of F.cleared        = "cleared\n"
  said-of (F.declined r)   = refusal r & "\n"

  all-said : {B : Set} → (B → String) → List B → String
  all-said f []       = "end\n"
  all-said f (x ∷ xs) = f x & all-said f xs

  told-all : Policy → Asked → List (Told Nat)
  told-all p (asked s b cs) = history p cs (empty s b)

  told-each : Policy → Asked → List (Each.Told Nat)
  told-each p (asked s b cs) = Each.history p cs (Each.empty s b)

------------------------------------------------------------------------
-- The wrong pool: an entry gets new places under its old identity.

  written : Pool Nat → Told Nat → Pool Nat
  written before (answered _ _ , pool s b x i (tagged S e ∷ Ts)) = pool s b x i (tagged S (old (taken name-of (Live.name S) (Pool.sessions before))) ∷ Ts)
    where
    old : Maybe (Tagged Nat × List (Tagged Nat)) → Maybe Nat
    old (just (tagged _ (just j) , _)) = just j
    old _                              = e
  written _ (_ , P) = P

  wrong-pools : List (Command Nat) → Pool Nat → List (Pool Nat)
  wrong-pools []       P = []
  wrong-pools (c ∷ cs) P = go (written P (told keep-all c P))
    where
    go : Pool Nat → List (Pool Nat)
    go P′ = P′ ∷ wrong-pools cs P′

------------------------------------------------------------------------

  charge-in : Pool Nat → String
  charge-in P = primShowNat (charge (Pool.sessions P)) & " " & primShowNat (references (Pool.sessions P)) & "\n"

  each-charge-in : Each.Pool Nat → String
  each-charge-in P = primShowNat (Each.charge (Each.Pool.sessions P)) & " " & primShowNat (length (Each.Pool.sessions P)) & "\n"

  served : Char → Asked → String
  served 'k' q = all-said (λ r → said (fst r)) (told-all keep-all q)
  served 'o' q = all-said (λ r → said (fst r)) (told-all oldest-first q)
  served 'p' q = all-said (λ r → charge-in (snd r)) (told-all keep-all q)
  served 'q' q = all-said (λ r → charge-in (snd r)) (told-all oldest-first q)
  served 'a' q = all-said (λ r → said (fst r)) (told-each keep-all q)
  served 'b' q = all-said (λ r → said (fst r)) (told-each oldest-first q)
  served 'c' q = all-said (λ r → each-charge-in (snd r)) (told-each keep-all q)
  served 'd' q = all-said (λ r → each-charge-in (snd r)) (told-each oldest-first q)
  served 'f' (asked s b cs) = all-said said-of (expected cs (account s 0 []))
  served 'w' (asked s b cs) = all-said charge-in (wrong-pools cs (empty s b))
  served _   _ = "not a request\nend\n"

  line-of : List Char → String
  line-of []       = ""
  line-of (e ∷ cs) with parsed cs
  ... | nothing = "not a request\nend\n"
  ... | just q  = served e q

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line-of l & each ls

------------------------------------------------------------------------
-- For the measurement of what is in memory: the last pool of each line

data Last : Set where
  shares : Pool Nat → Last
  each   : Each.Pool Nat → Last
  none   : Last

last-pools : String → List Last
last-pools input = every (lines (primStringToList input))
  where
  last : {B : Set} → Last → (B → Last) → List B → Last
  last L f []       = L
  last _ f (r ∷ rs) = last (f r) f rs
  behind : Char → Asked → Last
  behind 'k' q = last none (λ r → shares (snd r)) (told-all keep-all q)
  behind 'o' q = last none (λ r → shares (snd r)) (told-all oldest-first q)
  behind 'a' q = last none (λ r → each (snd r)) (told-each keep-all q)
  behind 'b' q = last none (λ r → each (snd r)) (told-each oldest-first q)
  behind _   q = none
  every : List (List Char) → List Last
  every []             = []
  every ([] ∷ ls)      = every ls
  every ((e ∷ cs) ∷ ls) with parsed cs
  ... | nothing = none ∷ every ls
  ... | just q  = behind e q ∷ every ls
