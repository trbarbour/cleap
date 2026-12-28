{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a question, a way, perhaps some
-- decisions, a slash, perhaps the decisions of a path, and seven numbers: t, b and c of the
-- question, the solver's budget and the fuel, the number of probes, and how many keys are
-- decided at once. An empty line says nothing.
--
--   the questions of CA30Q.Program, and CA30B's   p both-after   o one-after
--
--   s   this step's client, settled by the original search
--   h   its reply before that, where u is unknown
--   f   the hunt alone: p for a path, n for none, s for stopped, and the probes it needed
--   F   the same, and the path that is found: a digit for each key, 1 or 2 for its side
--   c, a, i, o, C, A, I   as in CA30Q.Program
--
-- The path is the guide of a hunt, and for i and I the one that is tried.
module CA31C.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; ID; Decisions)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA20F.Judge using (Verdict; it-is; unknown)
open import CA22O.Right using (same-sum-keys)
open import CA22O.Use using (sum-keys)
open import CA28O.Preset using (route-after)
open import CA29Q.Program using (letter; listed; decide-by; keys-in; bad)
open import CA30B.Controls using (args)
open import CA30B.Queries using (both-after-offer; one-after-offer)
open import CA30C.Path using (bits; follow)
open import CA30Q.Desk
open import CA30Q.Program using (settled-text; first-text; policy; question)
open import CA31C.Hunt using (Reply; a-path; none; stopped)
open import CA31C.Look using (look)
open import CA31C.Use using (ask-hunted; settle-hunted)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

record Wanted : Set₁ where
  constructor wanted
  field
    asked       : Posed
    budget fuel : Nat
    probes few  : Nat
    decided     : Decisions
    path        : Decisions

keys-of : Posed → List ID
keys-of Q = keys-in (route (Posed.offer Q) [] (Posed.args Q)) (Posed.its-tree Q)

hunt-text : (path-too : Bool) → Wanted → String
hunt-text path-too (wanted Q k m n r δ ρ) = on (route-after δ (route (Posed.offer Q) [] (Posed.args Q)))
  where
  digits : Assignment → List ID → String
  digits e []       = ""
  digits e (i ∷ is) = digit (e i) & digits e is
    where
    digit : Bool → String
    digit false = "1"
    digit true  = "2"
  its-path : Bool → Assignment → String
  its-path true  e = " " & digits e (keys-of Q)
  its-path false e = ""
  by : {P : Assignment → Set} → Reply (Σ Assignment P) → String
  by (a-path (e , _) l) = "p " & primShowNat (n - l) & its-path path-too e & "\n"
  by (none _ l)         = "n " & primShowNat (n - l) & "\n"
  by stopped            = "s\n"
  on : Route → String
  on plain           = "h\n"
  on (hints-for t P) = by (look r (follow (bits ρ)) t P (sum-keys true P) (same-sum-keys true P) [] n)

respond : Char → Wanted → String
respond 's' (wanted Q k m n r δ ρ) = settled-text (settle-hunted k m n r (follow (bits ρ)) (Posed.offer Q) [] (Posed.args Q) δ)
respond 'h' (wanted Q k m n r δ ρ) = by (ask-hunted k m n r (follow (bits ρ)) (Posed.offer Q) [] (Posed.args Q) δ)
  where
  by : List (Nat × Nat) × Verdict → String
  by (xs , it-is s)   = first-text (xs , told-is s)
  by (xs , unknown _) = first-text (xs , not-known)
respond 'f' x = hunt-text false x
respond 'F' x = hunt-text true x
respond 'C' (wanted Q k m n r δ ρ) = first-text (first-reply Q k m certified δ ρ)
respond 'A' (wanted Q k m n r δ ρ) = first-text (first-reply Q k m asking δ ρ)
respond 'I' (wanted Q k m n r δ ρ) = first-text (first-reply Q k m indexed δ ρ)
respond w   (wanted Q k m n r δ ρ) = by (policy w)
  where
  by : Maybe Policy → String
  by (just p) = settled-text (answer Q k m p δ ρ)
  by nothing  = bad

------------------------------------------------------------------------
-- Reading

posed-by : Char → Nat → Nat → Nat → Maybe Posed
posed-by 'p' t b c = just (posed both-after-offer (args t b c) nothing)
posed-by 'o' t b c = just (posed one-after-offer (args t b c) nothing)
posed-by q   t b c = by (question q t b c)
  where
  by : Maybe Question → Maybe Posed
  by (just q) = just (pose q)
  by nothing  = nothing

-- What is printed for a question and a way with these digits. The numbers arrive with the
-- last one first.
answered : Char → Char → List Char → List Char → Maybe (List Nat) → String
answered q w ds ps (just (r ∷ n ∷ m ∷ k ∷ c ∷ b ∷ t ∷ [])) = with-question (posed-by q t b c)
  where
  with-question : Maybe Posed → String
  with-question nothing  = bad
  with-question (just Q) = by-digits ds ps
    where
    made : Maybe Decisions → Maybe Decisions → String
    made (just δ) (just ρ) = respond w (wanted Q k m n r δ ρ)
    made _        _        = bad
    -- Without digits nobody needs the keys.
    by-digits : List Char → List Char → String
    by-digits [] [] = respond w (wanted Q k m n r [] [])
    by-digits ds ps = on (keys-of Q)
      where
      on : List ID → String
      on ks = made (decide-by ds ks) (decide-by ps ks)
answered _ _ _ _ _ = bad

request : List Char → String
request (q ∷ w ∷ cs) = decisions cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  path : List Char → List Char → List Char → String
  path []         ds ps = bad
  path (' ' ∷ cs) ds ps = answered q w ds (back ps []) (numbers 7 (' ' ∷ cs) [])
  path (c ∷ cs)   ds ps = path cs ds (c ∷ ps)
  decisions : List Char → List Char → String
  decisions []         ds = bad
  decisions ('/' ∷ cs) ds = path cs (back ds []) []
  decisions (c ∷ cs)   ds = decisions cs (c ∷ ds)
request _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = request l & each ls
