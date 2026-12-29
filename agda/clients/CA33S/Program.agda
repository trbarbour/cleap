{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33S, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is two letters and then numbers. The first
-- letter says who answers:
--   i    the map of families with its map of wishes
--   s    CA33L's scan of all sessions and wishes
--   t    CA33K's map of families with CA32L's thrifty clears, which remember nothing
--   x    wrong on purpose, as i: a second wish of a session counts beside its first one
-- The second letter says what is told after each command:
--   k    the reply
--   r    the charge and the reply
--   c    the charge; each session with its family, entry and places; the wishes, each with its
--        session, version and part; and for the maps each version with how many sessions have
--        it, its places, and how many wish. All of them stand in the order of the maps.
--   n    how many wishes are remembered, and how many nodes they take in the maps (not for s)
--   q    only the last charge, once all is done, so that nothing but the last state is kept
-- The numbers are CA30K's: the slots, the budget, how many requests, the requests, how many
-- commands, the commands. A request is the fuel, how many keys, the keys, how many are decided,
-- each with its key and 0 or 1, and the tree: 0 and a number for an answer, 1 for a failure, and
-- 2, a key and the two sides for a draw. A command is 0 and which request for a new session, 1
-- and a name for a fork, 2, a name and a number for a lookup, 3 and a name for a release, and
-- 4, a name, how many bits and the bits for a part to clear.
module CA33S.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import CA30K.Pool using (Question ; question ; live ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; opened ; forked ; shared ; cold ; answered ; released ; cleared ; declined ; Refusal ; no-slot ; no-session ; charge ; charge-of)
open import CA31L.Common using (Member ; member ; called ; entry-of ; bare ; Commons)
open import CA32K.Laws using (back ; nodes)
open import CA32K.Named using (total)
open import CA32L.Thrift using (thrifty)
import CA33K.Families as Families
open import CA33L.Wishes using (Wish ; wish ; Wishing ; wishing ; no-wishes ; steps)
open import CA33S.Wished
open import Agda.Builtin.Char using (Char ; primCharEquality)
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

  -- Without wishes
  plain : List (Done Nat) → List (Said Nat)
  plain = map (with-these leaf)

  by-commands : Asked → List (Said Nat)
  by-commands (asked s b cs) = wished cs (nobody-asks s b) no-entries

  by-list : Asked → List (Outcome Nat × Wishing Nat)
  by-list (asked s b cs) = steps cs (no-wishes s b)

  by-thrift : Asked → List (Said Nat)
  by-thrift (asked s b cs) = plain (Families.families (map thrifty cs) (nobody-yet s b) no-entries)

  -- Wrong: the earlier wish isn't taken away.
  wrong-step : Command Nat → Heeding Nat → Ledger → Said Nat
  wrong-step (clear n bs) V@(heeding P W) L = go (find (Named.sessions (Grouped.pool P)) (path n))
    where
    go : Maybe (Member Nat) → Said Nat
    go (just (member (tagged (live _ q S) (just j)) f)) = settle cleared j q S f P L (remember j (path n) bs W)
    go _                                                = by-wish (clear n bs) V L
  wrong-step c            V               L = by-wish c V L

  wrong-steps : List (Command Nat) → Heeding Nat → Ledger → List (Said Nat)
  wrong-steps []       V L = []
  wrong-steps (c ∷ cs) V L = onward (wrong-steps cs) (wrong-step c V L)

------------------------------------------------------------------------

  -- Each entry of a map with the name that its path stands for. What comes after is handed on.
  written : {E : Set} → (Nat → E → String → String) → Index E → String → String
  written {E} f = go (λ p → p)
    where
    here : Maybe E → Nat → String → String
    here nothing  n z = z
    here (just e) n z = f n e z
    go : (Path → Path) → Index E → String → String
    go to leaf         z = z
    go to (node l x r) z = here x (back (to [])) (go (λ p → to (false ∷ p)) l (go (λ p → to (true ∷ p)) r z))

  entry-in : Maybe Nat → String
  entry-in nothing  = "-"
  entry-in (just i) = primShowNat i

  member-in : Member Nat → String → String
  member-in M z = " " & primShowNat (called M) & ":" & primShowNat (Member.family M) & ":" & entry-in (entry-of M) & ":" & primShowNat (charge-of (Member.session M)) & z

  way : List Bool → String
  way []           = ""
  way (true ∷ bs)  = "1" & way bs
  way (false ∷ bs) = "0" & way bs

  wish-in : Nat → Nat → List Bool → String → String
  wish-in n j bs z = " " & primShowNat n & "@" & primShowNat j & "/" & way bs & z

  row-in : Wishes → Nat → Nat × Nat → String → String
  row-in W j (n , w) z = " " & primShowNat j & ":" & primShowNat (suc n) & ":" & primShowNat w & ":" & primShowNat (Asks.many (asks-of j W)) & z

  state-in : Said Nat → String
  state-in ((_ , heeding P W) , ledger R c) = primShowNat c & written (λ _ → member-in) (Named.sessions (Grouped.pool P)) (" |" & written (λ j K → written (λ n → wish-in n j) (Asks.parts K)) W (" |" & written (row-in W) R "\n"))

  -- The nodes of the map of versions and of each version's parts
  room-in : Wishes → Nat
  room-in W = nodes W + total (λ K → nodes (Asks.parts K)) W

  wishes-in : Said Nat → String
  wishes-in ((_ , heeding P W) , L) = primShowNat (total Asks.many W) & " " & primShowNat (room-in W) & "\n"

  -- What the last one says
  at-last : {B : Set} → (B → Nat) → List B → String
  at-last f []       = "end\n"
  at-last {B} f (x ∷ xs) = go x xs
    where
    go : B → List B → String
    go x []       = primShowNat (f x) & "\nend\n"
    go x (y ∷ ys) = go y ys

  charge-by : Outcome Nat × Wishing Nat → Nat
  charge-by (_ , wishing _ P) = charge (bare (Commons.members P))

  listed-in : Outcome Nat × Wishing Nat → String
  listed-in r@(_ , wishing ws P) = primShowNat (charge-by r) & each-member (Commons.members P) (" |" & each-wish ws "\n")
    where
    each-member : List (Member Nat) → String → String
    each-member []       z = z
    each-member (M ∷ Ms) z = member-in M (each-member Ms z)
    each-wish : List Wish → String → String
    each-wish []                 z = z
    each-wish (wish n j bs ∷ vs) z = wish-in n j bs (each-wish vs z)

  demanded : Char → List (Said Nat) → String
  demanded 'k' = all-said (λ r → said (fst (fst r)))
  demanded 'r' = all-said (λ r → primShowNat (Ledger.charged (snd r)) & " " & said (fst (fst r)))
  demanded 'n' = all-said wishes-in
  demanded 'q' = at-last (λ r → Ledger.charged (snd r))
  demanded _   = all-said state-in

  of-list : Char → List (Outcome Nat × Wishing Nat) → String
  of-list 'k' = all-said (λ r → said (fst r))
  of-list 'r' = all-said (λ r → primShowNat (charge-by r) & " " & said (fst r))
  of-list 'q' = at-last charge-by
  of-list _   = all-said listed-in

  told-by : Char → Char → Asked → String
  told-by 'i' d q                = demanded d (by-commands q)
  told-by 's' d q                = of-list d (by-list q)
  told-by 't' d q                = demanded d (by-thrift q)
  told-by _   d (asked s b cs) = demanded d (wrong-steps cs (nobody-asks s b) no-entries)

  one-of : Char → List Char → Bool
  one-of c []       = false
  one-of c (d ∷ ds) = primCharEquality c d || one-of c ds

  served-as : Char → Char → Asked → String
  served-as p d q = if-known (one-of p ('i' ∷ 's' ∷ 't' ∷ 'x' ∷ []) , one-of d ('k' ∷ 'r' ∷ 'c' ∷ 'n' ∷ 'q' ∷ []))
    where
    if-known : Bool × Bool → String
    if-known (true , true) = told-by p d q
    if-known _             = "not a request\nend\n"

  line-of : List Char → String
  line-of []       = ""
  line-of (_ ∷ []) = "not a request\nend\n"
  line-of (p ∷ d ∷ cs) with parsed cs
  ... | nothing = "not a request\nend\n"
  ... | just q  = served-as p d q

program : String → String
program input = all-lines (lines (primStringToList input))
  where
  all-lines : List (List Char) → String
  all-lines []       = ""
  all-lines (l ∷ ls) = line-of l & all-lines ls
