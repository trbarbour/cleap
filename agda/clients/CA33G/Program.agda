{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. A request is a letter and then numbers:
--   m    the masses of all terms added: of the single blocks, the edges, all pairs, and the triples of the forest's parts,
--        and then the lower and the upper limit
--   l    only the lower and the upper limit of these: all terms in one walk
--   t    the lower and the upper limit, for each term on its own as in CA32G, and then added
--   k    the limits of `l` from lists of tuples
--   e    the mass of the union, from a list of its tuples
--   w    wrong on purpose: as k, but a tuple weighs its largest term, as in a union
--   q    one table, and behind it two positions, 0 for the last one: the limits of `l` where the two bits are equal, and the mass of the union as in `e`
-- The numbers are CA32G's: positions, blocks, and each block with its parent in the forest. Then come the number of
-- terms (not for q), and for each term two weights for each position, the last position first.
module CA33G.Program where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA12D.Program using (lines)
open import CA13H.Language using (Val ; Var)
open import CA14C.Project using (size)
open import CA18H.Lists using (total)
open import CA23F.Program using (one ; several ; numbers ; _>>=_)
open import CA27E.Program using (position)
open import CA27F.Union using (Block ; joint)
open import CA29D.Forest using (Family ; Forest ; module Sums)
open import CA29D.OfBlocks using (union-of)
open import CA29F.Weights using (Table)
open import CA30D.Triples using (prefixes ; module Corrected)
open import CA31G.OfBlocks using (mass)
open import CA31G.Program using (a-block ; a-family ; finished ; or-refused ; shown-numbers)
open import CA32G.Product using (weigh)
open import CA32G.Program using (a-table ; limits-by)
open import CA33G.Sum
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

masses : Forest n → Family (Block j) n → Terms j → String
masses F as Ps = shown-numbers (S.singles as ∷ S.edges F as ∷ S.pairs as ∷ C.triples (prefixes F) as ∷ lower-limit Ps F as ∷ upper-limit Ps F as ∷ [])
  where
  module S = Sums joint (sum-mass Ps)
  module C = Corrected joint (sum-mass Ps)

largest : List Nat → Nat
largest []       = 0
largest (k ∷ ks) = by (k < rest)
  where
  rest = largest ks
  by : Bool → Nat
  by true  = rest
  by false = k

in-union : (j : Nat) → Terms j → Val j → Nat
in-union j Ps v = largest (map (λ P → weigh j P v) Ps)

listed-union : Terms j → Family (Block j) n → Nat
listed-union {j} Ps as = total (weighs j Ps) (fst (union-of as))

request : ((j n : Nat) → Forest n → Family (Block j) n → Terms j → String) → List Nat → String
request f ns = or-refused (one ns >>= λ (j , ns) → one ns >>= λ (n , ns) → a-family (a-block j) n ns >>= λ ((F , as) , ns) → one ns >>= λ (t , ns) → finished (several (a-table j) t ns) >>= λ Ps → just (f j n F as Ps))

equal-bits : List Nat → String
equal-bits ns = or-refused (one ns >>= λ (j , ns) → one ns >>= λ (n , ns) → a-family (a-block j) n ns >>= λ ((F , as) , ns) → a-table j ns >>= λ (P , ns) →
  one ns >>= λ (x , ns) → finished (one ns) >>= λ y → position j x >>= λ x → position j y >>= λ y → just (by F as (where-equal x y P)))
  where
  by : Forest n → Family (Block j) n → Terms j → String
  by F as Ps = shown-numbers (lower-limit Ps F as ∷ upper-limit Ps F as ∷ listed-union Ps as ∷ [])

served : Char → List Nat → String
served 'm' = request λ j n F as Ps → masses F as Ps
served 'l' = request λ j n F as Ps → shown-numbers (lower-limit Ps F as ∷ upper-limit Ps F as ∷ [])
served 't' = request λ j n F as Ps → shown-numbers (lower-by-terms Ps F as ∷ upper-by-terms Ps F as ∷ [])
served 'k' = request λ j n F as Ps → limits-by (mass (weighs j Ps)) F as
served 'e' = request λ j n F as Ps → shown-numbers (listed-union Ps as ∷ [])
served 'w' = request λ j n F as Ps → limits-by (mass (in-union j Ps)) F as
served 'q' = equal-bits
served _   = λ _ → "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = served e ns

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
    where open import Asking using (_&_)
