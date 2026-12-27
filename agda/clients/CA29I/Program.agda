{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29I, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a letter and then numbers:
--   k    what a pool tells after each command, if nobody gives up places
--   o    the same, if the ones that weren't used for the longest time give them up
--   p q  for k and o: how many places all sessions hold after each command
--   f    the control: names and requests only, and a selection from the start for each number
--   w    wrong on purpose, as p: a fork isn't charged for the places that it shares
-- the slots, the budget, how many requests, the requests, how many commands, the commands. A
-- request is the fuel, how many keys, the keys, how many are decided, each with its key and 0
-- or 1, and the tree: 0 and a number for an answer, 1 for a failure, and 2, a key and the two
-- sides for a draw. A command is 0 and which request for a new session, 1 and a name for a
-- fork, 2, a name and a number for a lookup, 3 and a name for a release, and 4, a name, how
-- many bits and the bits for a part to clear.
module CA29I.Program where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import CA28Q.Bounded
open import CA29I.Fresh as F using (Seen ; expected ; account)
open import CA29I.Pool
open import CA29I.Within using (held-in)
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

------------------------------------------------------------------------
-- The wrong pool

  uncharged : {m : Nat} → Bounded Nat m → Bounded Nat m
  uncharged (bounded l cs z u i) = bounded l cs z 0 i

  free-fork : (s b x : Nat) → List (Live Nat) → Bool → Maybe (Live Nat × List (Live Nat)) → Pool Nat
  free-fork s b x all true (just (live n q S , Ss)) = pool s b (suc x) (live x q (uncharged S) ∷ live n q S ∷ Ss)
  free-fork s b x all _    _                       = pool s b x all

  wrongly : Command Nat → Pool Nat → Pool Nat
  wrongly (fork n) (pool s b x all) = free-fork s b x all (length all < s) (taken Live.name n all)
  wrongly c        P                = snd (told keep-all c P)

  wrong-pools : List (Command Nat) → Pool Nat → List (Pool Nat)
  wrong-pools []       P = []
  wrong-pools (c ∷ cs) P = go (wrongly c P)
    where
    go : Pool Nat → List (Pool Nat)
    go P′ = P′ ∷ wrong-pools cs P′

------------------------------------------------------------------------

  places-of : Pool Nat → String
  places-of P = primShowNat (held-in (Pool.sessions P)) & "\n"

  served : Char → Asked → String
  served 'k' q = all-said (λ r → said (fst r)) (told-all keep-all q)
  served 'o' q = all-said (λ r → said (fst r)) (told-all oldest-first q)
  served 'p' q = all-said (λ r → places-of (snd r)) (told-all keep-all q)
  served 'q' q = all-said (λ r → places-of (snd r)) (told-all oldest-first q)
  served 'f' (asked s b cs) = all-said said-of (expected cs (account s 0 []))
  served 'w' (asked s b cs) = all-said places-of (wrong-pools cs (empty s b))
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

last-pools : String → List (Pool Nat)
last-pools input = each (lines (primStringToList input))
  where
  last : Pool Nat → List (Told Nat) → Pool Nat
  last P []             = P
  last _ ((_ , P) ∷ rs) = last P rs
  behind : Char → Asked → Pool Nat
  behind 'k' q = last (empty 0 0) (told-all keep-all q)
  behind _   q = last (empty 0 0) (told-all oldest-first q)
  each : List (List Char) → List (Pool Nat)
  each []             = []
  each ([] ∷ ls)      = each ls
  each ((e ∷ cs) ∷ ls) with parsed cs
  ... | nothing = empty 0 0 ∷ each ls
  ... | just q  = behind e q ∷ each ls
