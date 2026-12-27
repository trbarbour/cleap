{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27S, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task> <e> <m> <t> <b> <c> <fuel> <g> <k>`: the worths less 1, the target, the bounds, a
-- first fuel, and k grants of g each.
--
--   u  a session: the rows for the first fuel, and what is sent for each grant
--   d  the same for the search that draws the second coin first
--   f  the client's rows after all grants, u's; g  the same for d
--   n  a session: only how many new rows each grant brings
--   a  the same, but the line is prepared again for each grant
--   r  all rows for the first fuel and after each grant, made again from a new line
--   s  the rows of the generated search at each of these fuels, for coins of 2 and 3 only
--   t  the same with the coin of 3 drawn first
--
-- The text is a list of small pieces, printed one after the other. Joined into one text, every
-- row would copy all that follows it, and that would hide the cost of a session.
module CA27S.Program where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA12D.Program using (numbers)
open import CA26L.Query using (Form; small-first; large-first; result)
open import CA26S.Line using (Found; prepare; listed)
open import CA27S.State
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Text : Set
Text = List String

pairs : Rows → Text → Text
pairs []             rest = rest
pairs ((x , y) ∷ vs) rest = primShowNat x ∷ "," ∷ primShowNat y ∷ " " ∷ pairs vs rest

told : Delivery → Text → Text
told (three (a , b) (c , d) (e , f)) rest = pairs a ("/" ∷ pairs b ("/" ∷ pairs c ("/" ∷ pairs d ("/" ∷ pairs e ("/" ∷ pairs f (";" ∷ rest))))))

shown-parts : Three Rows → Text → Text
shown-parts (three us vs ws) rest = pairs us ("/" ∷ pairs vs ("/" ∷ pairs ws (";" ∷ rest)))

line-end : Text
line-end = "\n" ∷ []

grants : Reading → (k g : Nat) → Session → Text
grants r zero    g s = line-end
grants r (suc k) g s = with-sent (extend r g s)
  where
  with-sent : Session × Delivery → Text
  with-sent (s′ , d) = told d (grants r k g s′)

session-told : Reading → (k g : Nat) → Session → Text
session-told r k g s = shown-parts (shown r (line s) (runs s)) (grants r k g s)

new-of : Span → Span → Nat
new-of s s′ = with-growth (grown s s′)
  where
  with-growth : Growth → Nat
  with-growth (growth u v) = count u + count v

new-count : Held → Held → Nat
new-count (held p q r) (held p′ q′ r′) = new-of p p′ + (new-of q q′ + new-of r r′)

-- The runs alone, with the line at hand
counts : (b c g k fuel : Nat) → Found → Held → Text
counts b c g zero    fuel f h = line-end
counts b c g (suc k) fuel f h = with-runs (holding b c (fuel + g) f)
  where
  with-runs : Held → Text
  with-runs h′ = primShowNat (new-count h h′) ∷ " " ∷ counts b c g k (fuel + g) f h′

counts-of : (b c g k fuel : Nat) → Found → Text
counts-of b c g k fuel f = counts b c g k fuel f (holding b c fuel f)

-- `again` prepares the line at every grant.
counts-again : (e m t b c g k fuel : Nat) → Held → Text
counts-again e m t b c g zero    fuel h = line-end
counts-again e m t b c g (suc k) fuel h = with-runs (holding b c (fuel + g) (prepare e m t b c))
  where
  with-runs : Held → Text
  with-runs h′ = primShowNat (new-count h h′) ∷ " " ∷ counts-again e m t b c g k (fuel + g) h′

same : (k g : Nat) → List Nat
same zero    g = []
same (suc k) g = g ∷ same k g

at-end : Reading → (b c fuel g k : Nat) → Found → Text
at-end r b c fuel g k f = by (opened b c fuel f)
  where
  by : Session → Text
  by s = pairs (flat (snd (follow r (same k g) (s , shown r f (runs s))))) line-end

all-again : (e m t b c fuel g k : Nat) → Text
all-again e m t b c fuel g zero    = pairs (listed b c fuel (prepare e m t b c)) line-end
all-again e m t b c fuel g (suc k) = pairs (listed b c fuel (prepare e m t b c)) (";" ∷ all-again e m t b c (fuel + g) g k)

searched : Form → (t b c fuel g k : Nat) → Text
searched form t b c fuel g zero    = pairs (answers (result form t b c fuel)) line-end
searched form t b c fuel g (suc k) = pairs (answers (result form t b c fuel)) (";" ∷ searched form t b c (fuel + g) g k)

respond : Char → Maybe (List Nat) → Text
respond 'u' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = session-told up k g (opened b c fuel (prepare e m t b c))
respond 'd' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = session-told down k g (opened b c fuel (prepare e m t b c))
respond 'f' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = at-end up b c fuel g k (prepare e m t b c)
respond 'g' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = at-end down b c fuel g k (prepare e m t b c)
respond 'n' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = counts-of b c g k fuel (prepare e m t b c)
respond 'a' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = counts-again e m t b c g k fuel (holding b c fuel (prepare e m t b c))
respond 'r' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = all-again e m t b c fuel g k
respond 's' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ 2 ∷ 1 ∷ [])) = searched small-first t b c fuel g k
respond 't' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ 2 ∷ 1 ∷ [])) = searched large-first t b c fuel g k
respond _   _                                              = "not a request\n" ∷ []

-- The numbers arrive with the last one first.
program : String → Text
program line = read (primStringToList line)
  where
  read : List Char → Text
  read (task ∷ cs) = respond task (numbers 8 cs [])
  read []          = "not a request\n" ∷ []
