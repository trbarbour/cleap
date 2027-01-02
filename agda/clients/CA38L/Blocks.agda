{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L, the theorems, for blocks with any conditions and hidden names, and for any credit, budget, pace, policy, parts and looks:
--
-- * without what is carried, all is as in CA37S: client, queues, credit, and everything that is published (`same-publishing`). So CA37S's theorems hold here;
-- * after each look the carried test has the number that a fresh test of this ledger has, or neither has one (`Fresh-at.whole`), unless the client's own limits
--   meet and nobody reads it. The limits that are read are CA37D's, from the whole ledger and by region (`Fresh-at.limits-too`, `reading`);
-- * so what is published holds the number of the union and never gets wider (`published-around`, `Always.never-wider`).
module CA38L.Blocks where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; Limits ; fresh)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros-empty) renaming (module Around to Zero)
open import CA32R.Combined using (many-bounds)
open import CA33D.Classes using (all-singles)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; in-round)
open import CA34H.Cliques using (names)
open import CA35D.Triples using (Verdict ; number-is ; uncovered ; lacking ; verdict ; closed-by)
open import CA35K.Record as Record using (all-orders)
open import CA35S.Spent using (module Kept)
open import CA36H.Carried hiding (left)
open import CA36H.FollowRight using (parts)
open import CA36H.Right using (module Around⁗)
open import CA37D.Client using (module Regional)
open import CA37D.Turns using (Policy ; opening-turns ; ask-by-region)
open import CA37H.Paced using (Force ; Pace)
open import CA37H.Right using (Lawful)
open import CA37S.Queues using (by-queues)
open import CA37S.Right using (module Alike)
import CA37S.Published as P
open import CA37D.Right using (Between-at ; between ; union-between)
open import CA38L.Client

open import CA38L.Right

private variable
  j n : Nat

------------------------------------------------------------------------
-- 2. CA27F's blocks
module _ (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) (way : Way j) (as : Family (Block j) n) (tried : Hints n)
         (steps : List Step) (period : Maybe Nat) (b : Nat) (pace : Pace) where
  open Carrying force which policy last joint tuples as (each tuples as) steps period

  -- With any list of the union's rows. There always is one (`D.union-of`).
  private
    module With (us : List (Val j)) (U : Lists (D.Some as) us) (how : How) (gs : List (Nat × How)) where
      publish-the-same : Fresh.As-in-CA37S force which policy last joint tuples as (each tuples as) steps period pace (Zeros.proved way as tried) b how gs
      publish-the-same = Around.publishes-the-same (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U (Zeros.proved way as tried) (zeros-empty way as tried) force law which policy last steps period b pace how gs

      fresh-too : Fresh.Always-fresh force which policy last joint tuples as (each tuples as) steps period pace (Zeros.proved way as tried) b how gs
      fresh-too = Around.fresh-after-each (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U (Zeros.proved way as tried) (zeros-empty way as tried) force law which policy last steps period b pace how gs

  blocks-publish-the-same : (how : How) (gs : List (Nat × How)) → Fresh.As-in-CA37S force which policy last joint tuples as (each tuples as) steps period pace (Zeros.proved way as tried) b how gs
  blocks-publish-the-same how gs = With.publish-the-same (fst (D.union-of as)) (snd (D.union-of as)) how gs

  blocks-fresh : (how : How) (gs : List (Nat × How)) → Fresh.Always-fresh force which policy last joint tuples as (each tuples as) steps period pace (Zeros.proved way as tried) b how gs
  blocks-fresh how gs = With.fresh-too (fst (D.union-of as)) (snd (D.union-of as)) how gs

  -- What is published by any such client
  record Holds (x : Carrying) (u : Nat) : Set where
    constructor holds
    field
      it-is : P.Inside (published (without-it x)) u

  record Reads (x : Carrying) (k : Limits) : Set where
    constructor reads
    field
      is-so : published (without-it x) ≡ k

  private
    module C = Regional which policy last joint tuples as (each tuples as) steps period
    module W = Fresh force which policy last joint tuples as (each tuples as) steps period

    read-too : {x : Carrying} {y : Publishing} {k : Limits} → W.Without x y → published y ≡ k → Reads x k
    read-too (W.as-in e) f = reads (trans (cong published e) f)
    into : {x : Carrying} {k : Limits} {u : Nat} → Reads x k → P.Inside k u → Holds x u
    into {u = u} (reads e) i = holds (subst (λ k → P.Inside k u) (sym e) i)

    from : {w : C.State × Nat} {u : Nat} → Between-at which policy last joint tuples as steps period w u → P.Inside (C.regional (fst w)) u
    from (between h i) = h , i

  -- Everything that is published is the cut of fresh readings: of the whole ledger and the regions, at each of these looks.
  reading : (how : How) (gs : List (Nat × How)) → Reads (grants gs (begin-carrying how pace (Zeros.proved way as tried) b)) (P.Cuts.cuts which policy last joint tuples as (each tuples as) steps period (parts gs) (C.opening (Zeros.proved way as tried) b , 0) (C.regional (C.opening (Zeros.proved way as tried) b)))
  reading how gs = read-too (blocks-publish-the-same how gs) (P.Publishes.same-published force law which policy last joint tuples as (each tuples as) steps period pace (Zeros.proved way as tried) b (parts gs))

  published-around : (vs : List (Val j)) → Lists (D.Some as) vs → (how : How) (gs : List (Nat × How)) → Holds (grants gs (begin-carrying how pace (Zeros.proved way as tried) b)) (size vs)
  published-around vs V how gs = into (reading how gs) (P.Cuts.cuts-inside which policy last joint tuples as (each tuples as) steps period (size vs) (parts gs) (C.opening (Zeros.proved way as tried) b , 0) _ each-time (each-time []))
    where
    each-time : (cs : List Nat) → P.Inside (C.regional (fst (C.spend-all cs (C.opening (Zeros.proved way as tried) b , 0)))) (size vs)
    each-time cs = from {w = C.spend-all cs (C.opening (Zeros.proved way as tried) b , 0)} (union-between which policy last way as tried steps period b vs V cs)
