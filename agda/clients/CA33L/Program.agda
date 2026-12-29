{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33L, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is two letters and then numbers. The first
-- letter says which clear is made:
--   o    CA31L's own, for the session that asks
--   t    CA32L's, if nobody else keeps the index
--   w    the one that is remembered
--   x    wrong on purpose: a remembered one that knows its session, but not its version
-- The second letter says what is told after each command:
--   k    the reply
--   r    the charge and the reply
--   c    the charge, each session with its family, entry and places, and the wishes
-- The numbers are CA30K's: the slots, the budget, how many requests, the requests, how many
-- commands, the commands. A request is the fuel, how many keys, the keys, how many are decided,
-- each with its key and 0 or 1, and the tree: 0 and a number for an answer, 1 for a failure, and
-- 2, a key and the two sides for a draw. A command is 0 and which request for a new session, 1
-- and a name for a fork, 2, a name and a number for a lookup, 3 and a name for a release, and
-- 4, a name, how many bits and the bits for a part to clear.
module CA33L.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA27G.Program using (_&_ ; numbers ; key ; bit ; shown)
open import CA30K.Pool using (Question ; question ; taken ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; opened ; forked ; shared ; cold ; answered ; released ; cleared ; declined ; Refusal ; no-slot ; no-session ; charge ; charge-of)
open import CA32L.Thrift using (thrifty ; acts)
open import CA33L.Wishes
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

  -- What is told of each policy: the reply, the pool, and what is remembered
  Line : Set
  Line = Outcome Nat × Wishing Nat

  plain : List (Told Nat) → List Line
  plain = map (λ (o , P) → o , wishing [] P)

  -- Wrong: each wish is taken for one about the version that its session has now, and none ends
  -- by a use or a replacement.
  any-version : Commons Nat → Wish → Wish
  any-version P (wish n _ bs) = by (taken called n (Commons.members P))
    where
    by : Maybe (Member Nat × List (Member Nat)) → Wish
    by (just (member (tagged _ (just j)) _ , _)) = wish n j bs
    by _                                         = wish n 0 bs

  wrong-step : Command Nat → Wishing Nat → Line
  wrong-step c@(lookup _ _) (wishing ws P) = go (told c P)
    where
    go : Told Nat → Line
    go (o , P′) = o , wishing (map (any-version P′) ws) P′
  wrong-step c W = step c W

  wrong-steps : List (Command Nat) → Wishing Nat → List Line
  wrong-steps []       W = []
  wrong-steps (c ∷ cs) W = go (wrong-step c W)
    where
    go : Line → List Line
    go (o , W′) = (o , W′) ∷ wrong-steps cs W′

  told-by : Char → Asked → List Line
  told-by 'o' (asked s b cs) = plain (history cs (none-yet s b))
  told-by 't' (asked s b cs) = plain (acts (map thrifty cs) (none-yet s b))
  told-by 'w' (asked s b cs) = steps cs (no-wishes s b)
  told-by 'x' (asked s b cs) = wrong-steps cs (no-wishes s b)
  told-by _   _              = []

------------------------------------------------------------------------

  entry-in : Maybe Nat → String
  entry-in nothing  = "-"
  entry-in (just i) = primShowNat i

  members-in : List (Member Nat) → String
  members-in []       = ""
  members-in (M ∷ Ms) = " " & primShowNat (called M) & ":" & primShowNat (Member.family M) & ":" & entry-in (entry-of M) & ":" & primShowNat (charge-of (Member.session M)) & members-in Ms

  way : List Bool → String
  way []           = ""
  way (true ∷ bs)  = "1" & way bs
  way (false ∷ bs) = "0" & way bs

  wishes-in : List Wish → String
  wishes-in []                 = "\n"
  wishes-in (wish n j bs ∷ ws) = " " & primShowNat n & "@" & primShowNat j & "/" & way bs & wishes-in ws

  charge-in : Line → Nat
  charge-in (_ , wishing _ P) = charge (bare (Commons.members P))

  demanded : Char → Line → String
  demanded 'k' (o , _)                = said o
  demanded 'r' r@(o , _)              = primShowNat (charge-in r) & " " & said o
  demanded _   r@(_ , wishing ws P)   = primShowNat (charge-in r) & members-in (Commons.members P) & " |" & wishes-in ws

  one-of : Char → List Char → Bool
  one-of c []       = false
  one-of c (d ∷ ds) = primCharEquality c d || one-of c ds

  served-as : Char → Char → Asked → String
  served-as p d q = if-known (one-of p ('o' ∷ 't' ∷ 'w' ∷ 'x' ∷ []) , one-of d ('k' ∷ 'r' ∷ 'c' ∷ []))
    where
    if-known : Bool × Bool → String
    if-known (true , true) = all-said (demanded d) (told-by p q)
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
