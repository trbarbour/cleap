{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32K, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a letter and then numbers:
--   k    what the sessions under their names tell after each command
--   p    for k: the total after each command, and each row with its references and places
--   m    for k: how many sessions and nodes there are after each command, and each session with
--        its family, entry and places, in the order of the map
--   a    the control: as k, with CA31S's list of sessions
--   b    the control: as p, with CA31S's list
--   r    for k: the total before each word that is told
--   e    for a: the total before each word that is told
--   w    wrong on purpose, as p: a new row counts the session that asked as well
-- The numbers are CA30K's: the slots, the budget, how many requests, the requests, how many
-- commands, the commands. A request is the fuel, how many keys, the keys, how many are decided,
-- each with its key and 0 or 1, and the tree: 0 and a number for an answer, 1 for a failure, and
-- 2, a key and the two sides for a draw. A command is 0 and which request for a new session, 1
-- and a name for a fork, 2, a name and a number for a lookup, 3 and a name for a release, and
-- 4, a name, how many bits and the bits for a part to clear.
module CA32K.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import Agda.Builtin.Nat using (_<_)
open import CA30K.Pool using (Question ; question ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; opened ; forked ; shared ; cold ; answered ; released ; cleared ; declined ; Refusal ; no-slot ; no-session ; charge-of)
open import CA31L.Common using (Member ; called ; entry-of ; Commons ; none-yet)
open import CA31S.Counted using (Row ; row ; Table ; table ; no-rows ; Tabled ; history-by)
open import CA32K.Laws using (nodes)
open import CA32K.Named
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

  all-said : {B : Set} → (B → String) → List B → String
  all-said f []       = "end\n"
  all-said f (x ∷ xs) = f x & all-said f xs

  listed-all : Asked → List (Tabled Nat)
  listed-all (asked s b cs) = history-by cs (none-yet s b) no-rows

  steps-all : Asked → List (Step Nat)
  steps-all (asked s b cs) = steps cs (nobody s b) no-rows

  -- Wrong: a new row, which comes first, has one reference more.
  one-more : Bool → Table → Table
  one-more true (table (row i n w ∷ rs) t) = table (row i (suc n) w ∷ rs) t
  one-more _    t                          = t

  wrong-tables : List (Command Nat) → Named Nat → Table → List Table
  wrong-tables []       P t = []
  wrong-tables (c ∷ cs) P t = go (step c P t)
    where
    go : Step Nat → List Table
    go ((_ , P′) , t′) = after (one-more (Named.fresh-id P < Named.fresh-id P′) t′)
      where
      after : Table → List Table
      after t″ = t″ ∷ wrong-tables cs P′ t″

------------------------------------------------------------------------

  row-in : Row → String
  row-in (row i n w) = " " & primShowNat i & ":" & primShowNat (suc n) & ":" & primShowNat w

  table-in : Table → String
  table-in (table rs t) = primShowNat t & every rs
    where
    every : List Row → String
    every []       = "\n"
    every (r ∷ rs) = row-in r & every rs

  entry-in : Maybe Nat → String
  entry-in nothing  = "-"
  entry-in (just i) = primShowNat i

  member-in : Member Nat → String
  member-in M = " " & primShowNat (called M) & ":" & primShowNat (Member.family M) & ":" & entry-in (entry-of M) & ":" & primShowNat (charge-of (Member.session M))

  -- What comes after a map is handed on.
  members-in : Index (Member Nat) → String → String
  members-in leaf                  z = z
  members-in (node l nothing r)  z = members-in l (members-in r z)
  members-in (node l (just M) r) z = member-in M & members-in l (members-in r z)

  named-in : Named Nat → String
  named-in P = primShowNat (Named.count P) & " " & primShowNat (nodes (Named.sessions P)) & members-in (Named.sessions P) "\n"

  with-total : {X : Set} → (Outcome Nat × X) × Table → String
  with-total ((o , _) , t) = primShowNat (Table.total t) & " " & said o

  served-as : Char → Asked → String
  served-as 'k' q = all-said (λ r → said (fst (fst r))) (steps-all q)
  served-as 'p' q = all-said (λ r → table-in (snd r)) (steps-all q)
  served-as 'm' q = all-said (λ r → named-in (snd (fst r))) (steps-all q)
  served-as 'a' q = all-said (λ r → said (fst (fst r))) (listed-all q)
  served-as 'b' q = all-said (λ r → table-in (snd r)) (listed-all q)
  served-as 'r' q = all-said with-total (steps-all q)
  served-as 'e' q = all-said with-total (listed-all q)
  served-as 'w' (asked s b cs) = all-said table-in (wrong-tables cs (nobody s b) no-rows)
  served-as _   _ = "not a request\nend\n"

  line-of : List Char → String
  line-of []       = ""
  line-of (e ∷ cs) with parsed cs
  ... | nothing = "not a request\nend\n"
  ... | just q  = served-as e q

program : String → String
program input = all-lines (lines (primStringToList input))
  where
  all-lines : List (List Char) → String
  all-lines []       = ""
  all-lines (l ∷ ls) = line-of l & all-lines ls
