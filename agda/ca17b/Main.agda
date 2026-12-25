{-# OPTIONS --cubical-compatible #-}

-- Step CA17B, the isolated driver: what each transition of a raise really looks at. Each
-- cell of the waiting list, and each transition when it is through, leaves a line on the
-- error output at the moment when it is first evaluated. After a transition only the
-- phase is asked for, so whatever is put off shows up under a later one. The postulates
-- are that line and the command's arguments. No proof is imported.
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Kics.Base using (List; []; _∷_)
open import Kics.Runtime
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA17B.Machine
import CA17B.Late as Late

{-# FOREIGN GHC
import qualified Debug.Trace
import qualified System.Environment

runs :: (Integer -> Integer -> Integer) -> IO ()
runs f = do
  [engine, m] <- System.Environment.getArgs
  print (f (read engine) (read m))
#-}

postulate
  cell passed : {A : Set} → A → A
  arguments   : (Nat → Nat → Nat) → IO ⊤
{-# COMPILE GHC cell      = \ _ x -> Debug.Trace.trace "cell" x #-}
{-# COMPILE GHC passed    = \ _ x -> Debug.Trace.trace "passed" x #-}
{-# COMPILE GHC arguments = runs #-}

-- m choices that wait, each with two failing sides. The end of the list leaves no line.
waiting : Nat → List (Waiting Nat)
waiting zero    = []
waiting (suc m) = cell (waits [] [] fail fail ∷ waiting m)

-- The transitions until nothing is pending. The first argument only bounds the recursion.
walk : {S : Set} → (S → Phase) → (S → S) → Nat → S → Nat
walkP : {S : Set} → (S → Phase) → (S → S) → Nat → S → Phase → Nat
walk ph next zero    σ = zero
walk ph next (suc b) σ = walkP ph next b σ (ph σ)
walkP ph next b σ (over _)  = passed zero
walkP ph next b σ running   = passed (suc (walk ph next b (next σ)))
walkP ph next b σ preparing = passed (suc (walk ph next b (next σ)))

-- 0: this step's raise, 1: CA14G's, 2: the one that puts all off.
engine : Nat → Nat → Nat
engine zero          m = walk phase step (4 * m + 4) (raise 0 (searching [] [] (waiting m)))
engine (suc zero)    m = walk phase step (4 * m + 4) (lift (Keep.raise 0 (Keep.state [] [] (waiting m))))
engine (suc (suc _)) m = walk Late.phase′ Late.next (4 * m + 4) (Late.begin 0 [] (m - 1) (waiting m))

main : IO ⊤
main = arguments engine
