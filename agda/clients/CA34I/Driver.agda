{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34I, the part that runs: one driver for the saved searches of any `Queries`. A user
-- gives a `Client`: the queries, how many numbers a query has, and how an answer is written.
-- The driver has the rest: it reads a request, has it answered by CA34I.Replies, and writes what
-- is shown, the text to store, or why a text was refused.
--
-- How a request is written on a line is a `Form`. The two landed programs differ only there: the
-- coins' has the store and both limits on the line, the guide's fixes them.
--
-- What Saved.Program has for all queries is taken from there, and isn't copied: letters,
-- symbols, the words for each refusal.
module CA34I.Driver where

open import Kics.Base
open import Asking using (number; _&_)
open import CA10F.Program using (showStatus)
open import CA11J.RoundsStores using (Keeping; list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Event; Shown; answered; there; missing; no-such-number)
open import CA22M.Program using (store; events; only; words)
open import Saved.Header using (First; as-stored)
open import Saved.Opening using (Queries)
open import Saved.Program using (letters; symbols; reason; verdict; wanted; none)
open import CA34I.Replies
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

------------------------------------------------------------------------
-- What the user gives

record Client : Set₁ where
  field
    queries : Queries
  open Queries queries public
  field
    width : Nat
    fits  : (q : Query) → length (numbers q) ≡ width   -- so each query can be asked for
    parts : Answer → List String                       -- an answer, in pieces

-- For answers that are pairs of numbers
pair : Nat × Nat → List String
pair (x , y) = primShowNat x ∷ "," ∷ primShowNat y ∷ []

------------------------------------------------------------------------
-- Replies as text

module _ (C : Client) where
  open Client C

  before : List String → String → String
  before []       s = s
  before (p ∷ ps) s = p & before ps s

  values : List Answer → String
  values []       = ""
  values (v ∷ vs) = before (parts v) (" " & values vs)

  line : Shown Answer → String
  line (answered vs T st) = values vs & "| " & primShowNat T & " " & showStatus st & "\n"
  line there              = "there\n"
  line (missing m)        = "missing " & primShowNat m & "\n"
  line no-such-number     = "no such number\n"

  stored : Maybe (List Symbol) → String
  stored (just s) = primStringFromList (letters s) & "\n"
  stored nothing  = "no text\n"

  -- One line for each event, and then the text to store.
  all-told : Told queries → String
  all-told (ends-with s) = stored s
  all-told (o then t)    = line o & all-told t

  written : Reply queries → String
  written (refused why) = reason why
  written (told t)      = all-told t
  written (judged a)    = verdict a

------------------------------------------------------------------------
-- Reading: something from the front of the words, and the words that are left

Words : Set
Words = List (List Char)

Reader : Set → Set
Reader A = Words → Maybe (A × Words)

-- Always this, and nothing is read.
fixed : {A : Set} → A → Reader A
fixed a ws = just (a , ws)

word : {A : Set} → (List Char → Maybe A) → Reader A
word f []       = nothing
word f (w ∷ ws) with f w
... | just a  = just (a , ws)
... | nothing = nothing

infixl 1 _then-with_
_then-with_ : {A B : Set} → Maybe (A × Words) → (A → Words → Maybe B) → Maybe B
just (a , ws) then-with f = f a ws
nothing       then-with f = nothing

natural : List Char → Maybe Nat
natural cs = only (number cs)

a-store : List Char → Maybe Keeping
a-store (c ∷ []) = store c
a-store _        = nothing

naturals : Nat → Reader (List Nat)
naturals zero    ws       = just ([] , ws)
naturals (suc k) []       = nothing
naturals (suc k) (w ∷ ws) with natural w | naturals k ws
... | just n | just (ns , rest) = just (n ∷ ns , rest)
... | _      | _                = nothing

record Form : Set where
  field
    store-of       : Reader Keeping
    first-of-new   : Reader Nat
    limit-of-text  : Reader Nat
    first-of-text  : Reader First
    verdicts-asked : Bool               -- whether `a` is a request

-- n store query first event ... / o store limit first query text event ... / a limit first query text
whole-form : Form
whole-form = record { store-of = word a-store ; first-of-new = word natural ; limit-of-text = word natural ; first-of-text = word wanted ; verdicts-asked = true }

-- n query event ... / o query text event ...
short-form : (limit : Nat) → Form
short-form limit = record { store-of = fixed list ; first-of-new = fixed 0 ; limit-of-text = fixed limit ; first-of-text = fixed as-stored ; verdicts-asked = false }

turned : List Char → List Char → List Char
turned []       ds = ds
turned (c ∷ cs) ds = turned cs (c ∷ ds)

-- The function is an argument here, so that the reply to a line is made before the next line is read.
-- With `perform` written out, the compiled program kept all lines of a batch (REPORT-CA34I, section 5).
each-line : (Words → String) → List Char → List Char → String
each-line f so-far []          = ""
each-line f so-far ('\n' ∷ cs) = f (words (turned so-far [])) & each-line f [] cs
each-line f so-far (c ∷ cs)    = each-line f (c ∷ so-far) cs

module _ (F : Form) (C : Client) where
  open Form F
  open Client C

  a-query : Reader Query
  a-query ws = naturals width ws then-with λ ns rest → named (query ns) rest
    where
    named : Maybe Query → Words → Maybe (Query × Words)
    named (just q) rest = just (q , rest)
    named nothing  rest = nothing

  with-events : (List Event → Asked queries) → Words → Maybe (Asked queries)
  with-events f ws with events ws
  ... | just es = just (f es)
  ... | nothing = nothing

  no-more : Asked queries → Words → Maybe (Asked queries)
  no-more a []      = just a
  no-more a (_ ∷ _) = nothing

  new old verdict-on : Words → Maybe (Asked queries)
  new ws = store-of ws then-with λ h ws → a-query ws then-with λ q ws → first-of-new ws then-with λ first ws → with-events (begin h first q) ws
  old ws = store-of ws then-with λ h ws → limit-of-text ws then-with λ limit ws → first-of-text ws then-with λ w ws → a-query ws then-with λ q ws → word symbols ws then-with λ s ws →
    with-events (go-on h limit w q s) ws
  verdict-on ws = limit-of-text ws then-with λ limit ws → first-of-text ws then-with λ w ws → a-query ws then-with λ q ws → word symbols ws then-with λ s ws → no-more (judge limit w q s) ws

  if-asked : Bool → Maybe (Asked queries) → Maybe (Asked queries)
  if-asked true  a = a
  if-asked false _ = nothing

  asked : Words → Maybe (Asked queries)
  asked (('n' ∷ []) ∷ ws) = new ws
  asked (('o' ∷ []) ∷ ws) = old ws
  asked (('a' ∷ []) ∷ ws) = if-asked verdicts-asked (verdict-on ws)
  asked _                 = nothing

  answer : Maybe (Asked queries) → String
  answer (just a) = written C (reply queries a)
  answer nothing  = none

  perform : Words → String
  perform ws = answer (asked ws)

  -- The first line of the input is the request.
  one-line : String → String
  one-line input = perform (words (primStringToList input))

  -- Each line that is ended is a request.
  every-line : String → String
  every-line input = each-line perform [] (primStringToList input)
