{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31S, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a letter and then numbers:
--   k    what the families with a table tell after each command
--   p    for k: the total after each command, and each row with its references and places
--   a    the control: as k, with CA31L's pool, which looks at all pairs of sessions
--   c    for a: the charge after each command, and each session with its family, entry and places
--   r    for k: the total before each word that is told
--   e    for a: the charge before each word that is told
--   w    wrong on purpose, as p: a new row has a reference for the session that asked only
-- The numbers are CA30K's: the slots, the budget, how many requests, the requests, how many
-- commands, the commands. A request is the fuel, how many keys, the keys, how many are decided,
-- each with its key and 0 or 1, and the tree: 0 and a number for an answer, 1 for a failure, and
-- 2, a key and the two sides for a draw. A command is 0 and which request for a new session, 1
-- and a name for a fork, 2, a name and a number for a lookup, 3 and a name for a release, and
-- 4, a name, how many bits and the bits for a part to clear.
module CA31S.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import Agda.Builtin.Nat using (_<_)
open import CA30K.Pool using (Question ; question ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; opened ; forked ; shared ; cold ; answered ; released ; cleared ; declined ; Refusal ; no-slot ; no-session ; Tagged ; charge ; charge-of)
open import CA31S.Counted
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

  told-all : Asked → List (Told Nat)
  told-all (asked s b cs) = history cs (none-yet s b)

  tabled-all : Asked → List (Tabled Nat)
  tabled-all (asked s b cs) = history-by cs (none-yet s b) no-rows

  -- Wrong: a new row, which comes first, has no reference for the siblings.
  alone : Bool → Table → Table
  alone true (table (row i _ w ∷ rs) t) = table (row i 0 w ∷ rs) t
  alone _    t                          = t

  wrong-tables : List (Command Nat) → Commons Nat → Table → List Table
  wrong-tables []       P t = []
  wrong-tables (c ∷ cs) P t = go (told-by c P t)
    where
    go : Tabled Nat → List Table
    go ((_ , P′) , t′) = after (alone (Commons.fresh-id P < Commons.fresh-id P′) t′)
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

  members-in : List (Member Nat) → String
  members-in []       = "\n"
  members-in (M ∷ Ms) = " " & primShowNat (called M) & ":" & primShowNat (Member.family M) & ":" & entry-in (entry-of M) & ":" & primShowNat (charge-of (Member.session M)) & members-in Ms

  commons-in : Commons Nat → String
  commons-in P = primShowNat (charge (bare (Commons.members P))) & members-in (Commons.members P)

  with-total : Tabled Nat → String
  with-total ((o , _) , t) = primShowNat (Table.total t) & " " & said o

  with-charge : Told Nat → String
  with-charge (o , P) = primShowNat (charge (bare (Commons.members P))) & " " & said o

  served-as : Char → Asked → String
  served-as 'k' q = all-said (λ r → said (fst (fst r))) (tabled-all q)
  served-as 'p' q = all-said (λ r → table-in (snd r)) (tabled-all q)
  served-as 'a' q = all-said (λ r → said (fst r)) (told-all q)
  served-as 'c' q = all-said (λ r → commons-in (snd r)) (told-all q)
  served-as 'r' q = all-said with-total (tabled-all q)
  served-as 'e' q = all-said with-charge (told-all q)
  served-as 'w' (asked s b cs) = all-said table-in (wrong-tables cs (none-yet s b) no-rows)
  served-as _   _ = "not a request\nend\n"

  line-of : List Char → String
  line-of []       = ""
  line-of (e ∷ cs) with parsed cs
  ... | nothing = "not a request\nend\n"
  ... | just q  = served-as e q

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line-of l & each ls
