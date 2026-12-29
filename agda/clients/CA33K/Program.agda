{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33K, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a letter and then numbers:
--   k    what is told after each act, with the map of families
--   p    for k: the charge after each act, and each row with its references and places
--   m    for k: how many sessions and nodes there are after each act, and each session with its
--        family, entry and places, in the order of the map
--   g    for k: the families after each act, each with its members
--   a    the control: as k, by CA32S's passes over all sessions
--   r    for k: the charge before each word that is told
--   e    for a: the charge before each word that is told
--   w    wrong on purpose, as m: a fork joins a family of the session that it was forked from
-- The numbers are CA30K's: the slots, the budget, how many requests, the requests, how many
-- commands, the commands. A request is the fuel, how many keys, the keys, how many are decided,
-- each with its key and 0 or 1, and the tree: 0 and a number for an answer, 1 for a failure, and
-- 2, a key and the two sides for a draw. A command is 0 and which request for a new session, 1
-- and a name for a fork, 2, a name and a number for a lookup, 3 and a name for a release, and
-- 4, a name, how many bits and the bits for a part to clear, as in CA31L. A 5 is a clear by
-- several: a name, how many others, their names, how many bits and the bits.
module CA33K.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import CA30K.Pool using (Question ; question ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; opened ; forked ; shared ; cold ; answered ; released ; cleared ; declined ; Refusal ; no-slot ; no-session ; charge-of)
open import CA31L.Common using (Member ; called ; entry-of)
open import CA31S.Counted using (Table ; no-rows)
open import CA32K.Laws using (nodes ; back)
open import CA32K.Named using (Step)
open import CA32S.Indexed using (acts-by)
open import CA33K.Families
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Asked : Set where
  constructor asked
  field
    slots    : Nat
    budget   : Nat
    commands : List (Act Nat)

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

  one-act : List (Question Nat) → Nat → Reader (Act Nat)
  one-act qs 5 = one then-read λ n → many one then-read λ ns → many one then-read λ bs → done (together n ns (map bit bs))
  one-act qs k = command qs k then-read λ c → done (each c)

  whole : Nat → Reader Asked
  whole d = one then-read λ s → one then-read λ b → many (request-with d) then-read λ qs → many (one then-read one-act qs) then-read λ cs → done (asked s b cs)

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

  passed-all : Asked → List (Step Nat)
  passed-all (asked s b as) = acts-by as (nobody s b) no-rows

  steps-all : Asked → List (Done Nat)
  steps-all (asked s b as) = families as (nobody-yet s b) no-entries

  -- Wrong: a fork joins the family that has the name of the session that it was forked from.
  wrong-act : Act Nat → Grouped Nat → Ledger → Done Nat
  wrong-act a@(each (fork n)) P L = again (by-family a P L)
    where
    again : Done Nat → Done Nat
    again ((forked x h , grouped P′ F′) , L′) = (forked x h , grouped P′ (join n x (Grouped.groups P))) , L′
    again r                                   = r
  wrong-act a                 P L = by-family a P L

  wrong-steps : List (Act Nat) → Grouped Nat → Ledger → List (Done Nat)
  wrong-steps []       P L = []
  wrong-steps (a ∷ as) P L = onward (wrong-steps as) (wrong-act a P L)

------------------------------------------------------------------------

  -- Each entry of a map with the name that its path stands for. What comes after is handed on.
  written : {E : Set} → (Nat → E → String) → Index E → String → String
  written {E} f = go (λ p → p)
    where
    here : Maybe E → Nat → String → String
    here nothing  n z = z
    here (just e) n z = f n e & z
    go : (Path → Path) → Index E → String → String
    go to leaf         z = z
    go to (node l x r) z = here x (back (to [])) (go (λ p → to (false ∷ p)) l (go (λ p → to (true ∷ p)) r z))

  rows-in : Ledger → String
  rows-in (ledger R c) = primShowNat c & written (λ { i (n , w) → " " & primShowNat i & ":" & primShowNat (suc n) & ":" & primShowNat w }) R "\n"

  groups-in : Index Group → String
  groups-in F = "families" & written (λ f G → " " & primShowNat f & written (λ n _ → ":" & primShowNat n) G "") F "\n"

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

  with-total : Step Nat → String
  with-total ((o , _) , t) = primShowNat (Table.total t) & " " & said o

  with-charge : Done Nat → String
  with-charge ((o , _) , L) = primShowNat (Ledger.charged L) & " " & said o

  served-as : Char → Asked → String
  served-as 'k' q = all-said (λ r → said (fst (fst r))) (steps-all q)
  served-as 'p' q = all-said (λ r → rows-in (snd r)) (steps-all q)
  served-as 'm' q = all-said (λ r → named-in (Grouped.pool (snd (fst r)))) (steps-all q)
  served-as 'g' q = all-said (λ r → groups-in (Grouped.groups (snd (fst r)))) (steps-all q)
  served-as 'a' q = all-said (λ r → said (fst (fst r))) (passed-all q)
  served-as 'r' q = all-said with-charge (steps-all q)
  served-as 'e' q = all-said with-total (passed-all q)
  served-as 'w' (asked s b as) = all-said (λ r → named-in (Grouped.pool (snd (fst r)))) (wrong-steps as (nobody-yet s b) no-entries)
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
