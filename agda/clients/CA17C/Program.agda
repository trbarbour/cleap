{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17C, EXECUTABLE SUPPORT: the measured program, as a function from a request to
-- what is printed. It imports Agda.Builtin.Strict, so no module of the verified core may
-- import it. A request is `<engine><member><demand> <p> <h> <n> <θ> <k> <q>`. The members,
-- demands and the numbers p, h, n, k and q are CA14G's, and so are the trees, the loop and
-- the engines d, k, r and b, which ignore θ. Each limit is one above the last. New here:
--
--   s   the switching search with threshold θ; its seed is the root, which it holds
--   w   the same, but its seed is the number p, from which the tree is built anew
--
-- `mark` notes the end of a round and the beginning of the next one, and each call of
-- `resume`. The timed driver gives it nothing to do. No proof is imported.
module CA17C.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; Val)
open import Asking using (_&_)
open import CA11F.Machine using (length)
open import CA14G.Machine using (module Keep; module Again)
open import CA14G.Program using (Engine; Now; going; over; ended; module Loops; many; numbers; works; Work; work) renaming (begin to begin-landed)
open import CA17C.Switch renaming (going to more; over to boundary; ended to end)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Mark : Set₁
Mark = {B : Set} → String → B → B

module _ (mark : Mark) {S A : Set} (build : S → Tree A) (θ : Nat) where

  -- The parts that run are evaluated at each step, as CA14G's engines do.
  settled : State S A → State S A
  settled (state n x (keeping σ))   = primForce n λ n → primForce σ λ σ → state n x (keeping σ)
  settled (state n x (repeating σ)) = primForce n λ n → primForce σ λ σ → state n x (repeating σ)

  private
    kind : Mode A → String
    kind (keeping _)   = "keeps"
    kind (repeating _) = "root"

    waiting : Mode A → Nat
    waiting (keeping σ)   = length (Keep.later σ)
    waiting (repeating _) = 0

    -- The first mark is met while all that waited is still held, and the second when the
    -- new round is there.
    noted : State S A → State S A → State S A
    noted s s′ = mark ("over " & primShowNat (limit s) & " " & primShowNat (waiting (mode s)) & " " & kind (mode s))
                   (mark ("next " & primShowNat (limit s′) & " " & kind (mode s′)) s′)

    now-of : State S A → Now
    now-of s with look build [] s | status-of build [] s
    ... | more     | _ = going
    ... | boundary | _ = over
    ... | end      | p = ended p

    holds : Mode A → Nat
    holds (keeping σ)   = length (Keep.now σ) + length (Keep.later σ)
    holds (repeating σ) = length (Again.frontier σ)

  switches : Engine A
  switches = record
    { State   = State S A
    ; resume  = λ q s → mark "resume" (settled (resume build [] q s))
    ; collect = collect build []
    ; now     = now-of
    ; next    = λ s → noted s (settled (next build [] θ s))
    ; held    = λ s → holds (mode s) }

begin : Mark → Char → Char → (τ : Ty) → (Nat → Nat → Tree (Val τ)) → (p h n θ k q : Nat) → String
begin mark 's' d τ t p h n θ k q = Loops.perform τ (switches mark (λ x → x) θ) k q d (start (λ x → x) [] n (t p h))
begin mark 'w' d τ t p h n θ k q = Loops.perform τ (switches mark (λ p′ → t p′ h) θ) k q d (start (λ p′ → t p′ h) [] n p)
begin mark e   d τ t p h n θ k q = begin-landed e false d τ t p h n 0 k q

program : Mark → String → String
program mark input = read (primStringToList input)
  where
  -- A slice of zero transitions would never end.
  go : Char → Char → Char → Maybe (List Nat) → String
  go e m d (just (p ∷ h ∷ n ∷ θ ∷ k ∷ suc q ∷ [])) with works m
  ... | just (work τ t) = begin mark e d τ t p h n θ k (suc q)
  ... | nothing         = "not a request\n"
  go _ _ _ _ = "not a request\n"

  read : List Char → String
  read (e ∷ m ∷ d ∷ ' ' ∷ cs) = go e m d (numbers 5 cs)
  read _                      = "not a request\n"
