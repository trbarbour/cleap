{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35L, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is two letters and then numbers. The first
-- letter says who answers:
--   a    the pool that carries wishes to a longer index, and notes each way at once
--   d    the same pool, but it notes the ways when all others with the version have wished
--   n    CA34L's pool, where a wish ends with its version
--   x    wrong on purpose, as a: what is noted is CA34L's normal form, which stops at an unread place
-- The second letter says what is told after each command:
--   k    the reply
--   r    the charge and the reply
--   c    the charge; each session with its family, entry and places; the wishes, each with its
--        session, version and part; and each version with how many sessions have it, its places,
--        and how many wish. All of them stand in the order of the maps.
--   w    for each way that is noted (for n: for each clear) the places that its walk passes
--   q    only the last charge, once all is done, so that nothing but the last state is kept
-- The numbers are CA33S's: the slots, the budget, how many requests, the requests, how many
-- commands, the commands. A request is the fuel, how many keys, the keys, how many are decided,
-- each with its key and 0 or 1, and the tree: 0 and a number for an answer, 1 for a failure, and
-- 2, a key and the two sides for a draw. A command is 0 and which request for a new session, 1
-- and a name for a fork, 2, a name and a number for a lookup, 3 and a name for a release, and
-- 4, a name, how many bits and the bits for a part to clear.
module CA35L.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import CA30K.Pool using (Question ; question ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; opened ; forked ; shared ; cold ; answered ; released ; cleared ; declined ; Refusal ; no-slot ; no-session ; charge-of)
open import CA31L.Common using (Member ; called ; entry-of)
open import CA32K.Laws using (back)
open import CA33S.Wished
open import CA34L.Tidy
open import CA35L.Carry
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

  by-forms : Asked → List (Said Nat)
  by-forms (asked s b cs) = tidy cs (nobody-asks s b) no-entries

  in-time : When → Asked → List (Said Nat)
  in-time w (asked s b cs) = carried-pool w s b cs

  -- Wrong: the way is put into normal form first, so that what it said below an unread place is lost.
  too-short : List (Command Nat) → Heeding Nat → Marks → Ledger → List (Said Nat)
  too-short []       V K L = []
  too-short (c ∷ cs) V K L = onward-marked (too-short cs) (carry-step at-once (tidied c V) V K L)

  -- Each list is made before the next command, so that no state is kept.
  made-first : List Nat → List (List Nat) → List (List Nat)
  made-first []       nss = [] ∷ nss
  made-first (n ∷ ns) nss = up n ns nss
    where
    up : Nat → List Nat → List (List Nat) → List (List Nat)
    up zero    ns nss = (zero ∷ ns) ∷ nss
    up (suc n) ns nss = (suc n ∷ ns) ∷ nss

  walked : When → List (Command Nat) → Heeding Nat → Marks → Ledger → List (List Nat)
  walked w []       V K L = []
  walked w (c ∷ cs) V K L = by (carry-step w c V K L)
    where
    by : Said Nat × Marks → List (List Nat)
    by (((_ , V′) , L′) , K′) = made-first (walks w c V V′ K L) (walked w cs V′ K′ L′)

  walked-before : List (Command Nat) → Heeding Nat → Ledger → List (List Nat)
  walked-before []       V L = []
  walked-before (c ∷ cs) V L = by (tidy-step c V L)
    where
    by : Said Nat → List (List Nat)
    by ((_ , V′) , L′) = made-first (walk-of c V ∷ []) (walked-before cs V′ L′)

------------------------------------------------------------------------

  -- Each entry of a map with the name that its path stands for. What comes after is handed on.
  each-in : {E : Set} → (Nat → E → String → String) → Index E → String → String
  each-in {E} f = go (λ p → p)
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
  state-in ((_ , heeding P W) , ledger R c) = primShowNat c & each-in (λ _ → member-in) (Named.sessions (Grouped.pool P)) (" |" & each-in (λ j K → each-in (λ n → wish-in n j) (Asks.parts K)) W (" |" & each-in (row-in W) R "\n"))

  -- What the last one says
  at-last : {B : Set} → (B → Nat) → List B → String
  at-last f []       = "end\n"
  at-last {B} f (x ∷ xs) = go x xs
    where
    go : B → List B → String
    go x []       = primShowNat (f x) & "\nend\n"
    go x (y ∷ ys) = go y ys

  demanded : Char → List (Said Nat) → String
  demanded 'k' = all-said (λ r → said (fst (fst r)))
  demanded 'r' = all-said (λ r → primShowNat (Ledger.charged (snd r)) & " " & said (fst (fst r)))
  demanded 'q' = at-last (λ r → Ledger.charged (snd r))
  demanded _   = all-said state-in

  row-of : List Nat → String
  row-of []       = "\n"
  row-of (n ∷ ns) = primShowNat n & " " & row-of ns

  walks-by : Char → Asked → List (List Nat)
  walks-by 'a' (asked s b cs) = walked at-once cs (nobody-asks s b) leaf no-entries
  walks-by 'd' (asked s b cs) = walked when-asked cs (nobody-asks s b) leaf no-entries
  walks-by _   (asked s b cs) = walked-before cs (nobody-asks s b) no-entries

  pool-by : Char → Asked → List (Said Nat)
  pool-by 'a' q              = in-time at-once q
  pool-by 'd' q              = in-time when-asked q
  pool-by 'n' q              = by-forms q
  pool-by _   (asked s b cs) = too-short cs (nobody-asks s b) leaf no-entries

  told-of : Char → Char → Asked → String
  told-of p 'w' q = all-said row-of (walks-by p q)
  told-of p d   q = demanded d (pool-by p q)

  one-of : Char → List Char → Bool
  one-of c []       = false
  one-of c (d ∷ ds) = primCharEquality c d || one-of c ds

  served-as : Char → Char → Asked → String
  served-as p d q = if-known (one-of p ('a' ∷ 'd' ∷ 'n' ∷ 'x' ∷ []) , one-of d ('k' ∷ 'r' ∷ 'c' ∷ 'w' ∷ 'q' ∷ []))
    where
    if-known : Bool × Bool → String
    if-known (true , true) = told-of p d q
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
