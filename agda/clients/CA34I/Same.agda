{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34I: the driver replies as the two programs written before it, for all requests of each kind and
-- all words after the first. The theorems are about strings, so what is printed is the same byte
-- for byte.
--
--   `begins-same`, `goes-on-same`, `judges-same`   CA34I.Before.perform, the coins
--   `guide-begins`, `guide-goes-on`                CA34I.Guide.perform, the connector problem
--   `each-query`   for any client: a query is read from the words of its numbers
--
-- A line that begins with another word isn't covered: Agda doesn't reduce a match on a letter
-- that isn't known, and then nothing can be compared. ca34i/run.py tests such lines.
module CA34I.Same where

open import Kics.Base
open import Kics.Bag using (cong; sym)
open import Asking using (number; _&_)
open import CA11J.RoundsStores using (list)
open import CA22M.Client using (Event)
open import CA22M.Program using (store; events; only)
open import Saved.Header using (as-stored)
open import Saved.Coins using (Coins; coins; coins-of)
open import Saved.Opening
open import Saved.Program using (coin-client; query-of)
import Saved.Program
import CA34I.Before as P
import CA22M.Client
import CA34I.Guide as G
open import Saved.Replies hiding (refused)
open import Saved.Driver
open import CA34I.Connector
open import Agda.Builtin.Char using (Char)

------------------------------------------------------------------------
-- Answers and events

values-same : (vs : List (Nat × Nat)) → values coin-client vs ≡ P.values vs
values-same []             = refl
values-same ((x , y) ∷ vs) rewrite values-same vs = refl

line-same : (o : _) → line coin-client o ≡ P.line o
line-same (CA22M.Client.answered vs T st) = cong (_& _) (values-same vs)
line-same CA22M.Client.there              = refl
line-same (CA22M.Client.missing m)        = refl
line-same CA22M.Client.no-such-number     = refl

run-on-same : {q : Coins} (es : List Event) (r : Running coins q) → all-told coin-client (run-on coins es r) ≡ P.run-on es r
run-on-same []       r with text-of coins r
... | just s  = refl
... | nothing = refl
run-on-same (e ∷ es) r with handle coins e r
... | o and r′ rewrite line-same o | run-on-same es r′ = refl

opened-same : {q : Coins} (es : List Event) (o : Opened coins q) → written coin-client (opened-as coins es o) ≡ P.opened-as es o
opened-same es (refused why) = refl
opened-same es (opened r)    = run-on-same es r

------------------------------------------------------------------------
-- The coins. The words are taken apart as far as the landed program does it.

private
  whole : Words → _
  whole = perform whole-form coin-client

  -- Fewer words than a query has numbers
  Short : Nat → Words → Set
  Short zero    _        = ⊥
  Short (suc k) []       = ⊤
  Short (suc k) (_ ∷ ws) = Short k ws

  few : (k : Nat) (ws : Words) → Short k ws → naturals k ws ≡ nothing
  few zero    _        ()
  few (suc k) []       _ = refl
  few (suc k) (w ∷ ws) p rewrite few k ws p with natural w
  ... | just _  = refl
  ... | nothing = refl

  no-query : (F : Form) (C : Client) (ws : Words) → Short (Client.width C) ws → a-query F C ws ≡ nothing
  no-query F C ws p rewrite few (Client.width C) ws p = refl

  with-rest : {A : Set} → Maybe A → Words → Maybe (A × Words)
  with-rest (just a) ws = just (a , ws)
  with-rest nothing  ws = nothing

  coin-query : (k t b c : List Char) (ws : Words) → a-query whole-form coin-client (k ∷ t ∷ b ∷ c ∷ ws) ≡ with-rest (query-of k t b c) ws
  coin-query k t b c ws with only (number k)
  ... | nothing = refl
  ... | just k with only (number t)
  ...   | nothing = refl
  ...   | just t with only (number b)
  ...     | nothing = refl
  ...     | just b with only (number c)
  ...       | nothing = refl
  ...       | just c with coins-of (k ∷ t ∷ b ∷ c ∷ [])
  ...         | just q  = refl
  ...         | nothing = refl

begins-same : (ws : Words) → whole (('n' ∷ []) ∷ ws) ≡ P.perform (('n' ∷ []) ∷ ws)
begins-same [] = refl
begins-same ([] ∷ _) = refl
begins-same ((_ ∷ _ ∷ _) ∷ _) = refl
begins-same ((h ∷ []) ∷ []) with store h
... | nothing = refl
... | just _ = refl
begins-same ((h ∷ []) ∷ k ∷ []) with store h
... | nothing = refl
... | just _ rewrite no-query whole-form coin-client (k ∷ []) tt = refl
begins-same ((h ∷ []) ∷ k ∷ t ∷ []) with store h
... | nothing = refl
... | just _ rewrite no-query whole-form coin-client (k ∷ t ∷ []) tt = refl
begins-same ((h ∷ []) ∷ k ∷ t ∷ b ∷ []) with store h
... | nothing = refl
... | just _ rewrite no-query whole-form coin-client (k ∷ t ∷ b ∷ []) tt = refl
begins-same ((h ∷ []) ∷ k ∷ t ∷ b ∷ c ∷ []) with store h
... | nothing = refl
... | just _ rewrite coin-query k t b c [] with query-of k t b c
...   | nothing = refl
...   | just _ = refl
begins-same ((h ∷ []) ∷ k ∷ t ∷ b ∷ c ∷ f ∷ es) with store h
... | nothing = refl
... | just h rewrite coin-query k t b c (f ∷ es) with query-of k t b c
...   | nothing = refl
...   | just q with only (number f)
...     | nothing = refl
...     | just f with events es
...       | nothing = refl
...       | just es = run-on-same es (from-the-start coins q f h)

goes-on-same : (ws : Words) → whole (('o' ∷ []) ∷ ws) ≡ P.perform (('o' ∷ []) ∷ ws)
goes-on-same [] = refl
goes-on-same ([] ∷ _) = refl
goes-on-same ((_ ∷ _ ∷ _) ∷ _) = refl
goes-on-same ((h ∷ []) ∷ []) with store h
... | nothing = refl
... | just _ = refl
goes-on-same ((h ∷ []) ∷ l ∷ []) with store h
... | nothing = refl
... | just _ with only (number l)
...   | nothing = refl
...   | just _ = refl
goes-on-same ((h ∷ []) ∷ l ∷ w ∷ []) with store h
... | nothing = refl
... | just _ with only (number l)
...   | nothing = refl
...   | just _ with wanted w
...     | nothing = refl
...     | just _ = refl
goes-on-same ((h ∷ []) ∷ l ∷ w ∷ k ∷ []) with store h
... | nothing = refl
... | just _ with only (number l)
...   | nothing = refl
...   | just _ with wanted w
...     | nothing = refl
...     | just _ rewrite no-query whole-form coin-client (k ∷ []) tt = refl
goes-on-same ((h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ []) with store h
... | nothing = refl
... | just _ with only (number l)
...   | nothing = refl
...   | just _ with wanted w
...     | nothing = refl
...     | just _ rewrite no-query whole-form coin-client (k ∷ t ∷ []) tt = refl
goes-on-same ((h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ []) with store h
... | nothing = refl
... | just _ with only (number l)
...   | nothing = refl
...   | just _ with wanted w
...     | nothing = refl
...     | just _ rewrite no-query whole-form coin-client (k ∷ t ∷ b ∷ []) tt = refl
goes-on-same ((h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ []) with store h
... | nothing = refl
... | just _ with only (number l)
...   | nothing = refl
...   | just _ with wanted w
...     | nothing = refl
...     | just _ rewrite coin-query k t b c [] with query-of k t b c
...       | nothing = refl
...       | just _ = refl
goes-on-same ((h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with store h
... | nothing = refl
... | just h with only (number l)
...   | nothing = refl
...   | just l with wanted w
...     | nothing = refl
...     | just w rewrite coin-query k t b c (s ∷ es) with query-of k t b c
...       | nothing = refl
...       | just q with symbols s
...         | nothing = refl
...         | just s with events es
...           | nothing = refl
...           | just es = opened-same es (open-text coins l w q h s)

judges-same : (ws : Words) → whole (('a' ∷ []) ∷ ws) ≡ P.perform (('a' ∷ []) ∷ ws)
judges-same [] = refl
judges-same (l ∷ []) with only (number l)
... | nothing = refl
... | just _ = refl
judges-same (l ∷ w ∷ []) with only (number l)
... | nothing = refl
... | just _ with wanted w
...   | nothing = refl
...   | just _ = refl
judges-same (l ∷ w ∷ k ∷ []) with only (number l)
... | nothing = refl
... | just _ with wanted w
...   | nothing = refl
...   | just _ rewrite no-query whole-form coin-client (k ∷ []) tt = refl
judges-same (l ∷ w ∷ k ∷ t ∷ []) with only (number l)
... | nothing = refl
... | just _ with wanted w
...   | nothing = refl
...   | just _ rewrite no-query whole-form coin-client (k ∷ t ∷ []) tt = refl
judges-same (l ∷ w ∷ k ∷ t ∷ b ∷ []) with only (number l)
... | nothing = refl
... | just _ with wanted w
...   | nothing = refl
...   | just _ rewrite no-query whole-form coin-client (k ∷ t ∷ b ∷ []) tt = refl
judges-same (l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ []) with only (number l)
... | nothing = refl
... | just _ with wanted w
...   | nothing = refl
...   | just _ rewrite coin-query k t b c [] with query-of k t b c
...     | nothing = refl
...     | just _ = refl
judges-same (l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ []) with only (number l)
... | nothing = refl
... | just _ with wanted w
...   | nothing = refl
...   | just _ rewrite coin-query k t b c (s ∷ []) with query-of k t b c
...     | nothing = refl
...     | just _ with symbols s
...       | nothing = refl
...       | just _ = refl
judges-same (l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ x ∷ ws) with only (number l)
... | nothing = refl
... | just _ with wanted w
...   | nothing = refl
...   | just _ rewrite coin-query k t b c (s ∷ x ∷ ws) with query-of k t b c
...     | nothing = refl
...     | just _ with symbols s
...       | nothing = refl
...       | just _ = refl

------------------------------------------------------------------------
-- The connector problem

private
  guide-values : (vs : List (Nat × Nat)) → values fill-client vs ≡ Saved.Program.values vs
  guide-values []             = refl
  guide-values ((x , y) ∷ vs) rewrite guide-values vs = refl
  guide-line : (o : _) → line fill-client o ≡ Saved.Program.line o
  guide-line (CA22M.Client.answered vs T st) = cong (_& _) (guide-values vs)
  guide-line CA22M.Client.there              = refl
  guide-line (CA22M.Client.missing m)        = refl
  guide-line CA22M.Client.no-such-number     = refl

guide-run-on : {q : Fill} (es : List Event) (r : Running fills q) → all-told fill-client (run-on fills es r) ≡ G.run-on es r
guide-run-on []       r with text-of fills r
... | just s  = refl
... | nothing = refl
guide-run-on (e ∷ es) r with handle fills e r
... | o and r′ rewrite guide-line o | guide-run-on es r′ = refl

private
  short : Words → _
  short = perform (short-form 90) fill-client

  fill-query : (t b c : List Char) (ws : Words) → a-query (short-form 90) fill-client (t ∷ b ∷ c ∷ ws) ≡ with-rest (G.query t b c) ws
  fill-query t b c ws with only (number t)
  ... | nothing = refl
  ... | just t with only (number b)
  ...   | nothing = refl
  ...   | just b with only (number c)
  ...     | nothing = refl
  ...     | just c = refl

guide-begins : (ws : Words) → short (('n' ∷ []) ∷ ws) ≡ G.perform (('n' ∷ []) ∷ ws)
guide-begins []          = refl
guide-begins (t ∷ [])     rewrite no-query (short-form 90) fill-client (t ∷ []) tt = refl
guide-begins (t ∷ b ∷ []) rewrite no-query (short-form 90) fill-client (t ∷ b ∷ []) tt = refl
guide-begins (t ∷ b ∷ c ∷ es) rewrite fill-query t b c es with G.query t b c
... | nothing = refl
... | just q with events es
...   | nothing = refl
...   | just es = guide-run-on es (from-the-start fills q 0 list)

guide-goes-on : (ws : Words) → short (('o' ∷ []) ∷ ws) ≡ G.perform (('o' ∷ []) ∷ ws)
guide-goes-on []          = refl
guide-goes-on (t ∷ [])     rewrite no-query (short-form 90) fill-client (t ∷ []) tt = refl
guide-goes-on (t ∷ b ∷ []) rewrite no-query (short-form 90) fill-client (t ∷ b ∷ []) tt = refl
guide-goes-on (t ∷ b ∷ c ∷ []) rewrite fill-query t b c [] with G.query t b c
... | nothing = refl
... | just q  = refl
guide-goes-on (t ∷ b ∷ c ∷ s ∷ es) rewrite fill-query t b c (s ∷ es) with G.query t b c
... | nothing = refl
... | just q with symbols s
...   | nothing = refl
...   | just s with events es
...     | nothing = refl
...     | just es with open-text fills 90 as-stored q list s
...       | refused why = refl
...       | opened r    = guide-run-on es r

------------------------------------------------------------------------
-- Reading a query, for any client. That a word reads as its number is a premise, since Agda knows
-- nothing of how primShowNat writes one.

Reads : Words → List Nat → Set
Reads []       []       = ⊤
Reads (w ∷ ws) (n ∷ ns) = (natural w ≡ just n) × Reads ws ns
Reads _        _        = ⊥

all-read : (ws : Words) (ns : List Nat) (rest : Words) → Reads ws ns → naturals (length ns) (ws ++ rest) ≡ just (ns , rest)
all-read []       []       rest _       = refl
all-read []       (_ ∷ _)  rest ()
all-read (_ ∷ _)  []       rest ()
all-read (w ∷ ws) (n ∷ ns) rest (e , p) rewrite e | all-read ws ns rest p = refl

each-query : (F : Form) (C : Client) (q : Client.Query C) (ws rest : Words) → Reads ws (Client.numbers C q) → a-query F C (ws ++ rest) ≡ just (q , rest)
each-query F C q ws rest p rewrite sym (Client.fits C q) | all-read ws (Client.numbers C q) rest p | Client.back C q = refl
