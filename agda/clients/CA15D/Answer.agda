{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15D, the part that runs: an answer that still has open unknowns, and what a
-- caller can do with it. No operation here lists a row. No proof is here.
module CA15D.Answer where

open import Kics.Base
open import CA13H.Language
open import CA13H.Store
open import CA15D.Rows using (Row; Program; program; Next; next; read)

-- The visible bits as forms over private unknowns, and all that is known of those. A
-- store always has a model, so an answer is never empty. If there is none, there is no
-- answer: `nothing`.
record Answer (k : Nat) : Set where
  constructor answer
  field
    private′ : Nat
    residue  : Store private′
    shown    : Row private′ k
open Answer public

record Continue (j k : Nat) : Set where
  constructor continue
  field
    private″ : Nat
    residue″ : Store (private″ + j)
    shown″   : Row (private″ + j) k
open Continue public

------------------------------------------------------------------------
-- Putting forms in the place of unknowns

at : {n k : Nat} → Row n k → Var k → Form n
at {k = suc k} (r , f) (inl _) = f
at {k = suc k} (r , f) (inr x) = at r x

put : {n k : Nat} → Row n k → Form k → Form n
put r (p , nothing) = p , nothing
put r (p , just x)  = negated p (at r x)

put-all : {n j : Nat} (k : Nat) → Row n j → Row j k → Row n k
put-all zero    r s       = tt
put-all (suc k) r (s , f) = put-all k r s , put r f

older : {n : Nat} → Form n → Form (suc n)
older (p , nothing) = p , nothing
older (p , just x)  = p , just (inr x)

older-all : {n : Nat} (k : Nat) → Row n k → Row (suc n) k
older-all zero    r       = tt
older-all (suc k) (r , f) = older-all k r , older f

-- Under m fresh unknowns, which stand for themselves.
under : (m : Nat) {n j : Nat} → Row n j → Row (m + n) (m + j)
under zero    r = r
under (suc m) {j = j} r = older-all (m + j) (under m r) , (false , just (inl tt))

------------------------------------------------------------------------
-- From a program: the only place where a problem is solved

with-row : {k : Nat} (n : Nat) → Row n k → Maybe (Store n) → Maybe (Answer k)
with-row n r nothing  = nothing
with-row n r (just σ) = just (answer n σ r)

run : {k : Nat} → Program k → Maybe (Answer k)
run (program n cs r) = with-row n r (solve n cs)

with-row″ : {j k : Nat} (m : Nat) → Row (m + j) k → Maybe (Store (m + j)) → Maybe (Continue j k)
with-row″ m r nothing  = nothing
with-row″ m r (just σ) = just (continue m σ r)

prepare : {j k : Nat} → Next j k → Maybe (Continue j k)
prepare {j} (next m cs r) = with-row″ m r (solve (m + j) cs)

------------------------------------------------------------------------
-- The caller narrows the answer by a constraint on what it sees

refine : {k : Nat} → Atom k → Answer k → Maybe (Answer k)
refine c (answer n σ r) = with-row n r (meet n σ (put r (fst (sides c))) (put r (snd (sides c))))

------------------------------------------------------------------------
-- The caller goes on. What the continuation knows of the bits given is told to the old
-- store, and its fresh unknowns go on top. So they are new by their place, and the bits
-- given are shared and not copied.

into : {n j : Nat} → Row n j → Maybe (Form j) → Maybe (Form n)
into r nothing  = nothing
into r (just h) = just (put r h)

pour      : (j : Nat) {n : Nat} → Store j → Row n j → Store n → Maybe (Store n)
pour-rest : {n : Nat} → Maybe (Form n) → Form n → Maybe (Store n) → Maybe (Store n)
pour zero    β       r       σ = just σ
pour (suc j) (β , d) (r , f) σ = pour-rest (into r d) f (pour j β r σ)
pour-rest d       f nothing  = nothing
pour-rest nothing f (just τ) = just τ
pour-rest {n} (just h) f (just τ) = meet n τ f h

graft : (m : Nat) {n j : Nat} → Store (m + j) → Row n j → Store n → Store (m + n)
graft zero    β       r τ = τ
graft (suc m) (β , d) r τ = graft m β r τ , into (under m r) d

given-part : (m j : Nat) → Store (m + j) → Store j
given-part zero    j β       = β
given-part (suc m) j (β , _) = given-part m j β

on-top : {j k : Nat} (n : Nat) → Row n j → Continue j k → Maybe (Store n) → Maybe (Answer k)
on-top     n r (continue m β s) nothing  = nothing
on-top {k = k} n r (continue m β s) (just τ) = just (answer (m + n) (graft m β r τ) (put-all k (under m r) s))

andThen : {j k : Nat} → Answer j → Continue j k → Maybe (Answer k)
andThen {j} (answer n σ r) N@(continue m β s) = on-top n r N (pour j (given-part m j β) r σ)

------------------------------------------------------------------------
-- The caller drops components, or computes with them bit by bit. The private unknowns
-- stay, and with them what they say of the other components.

view : {j k : Nat} → Row j k → Answer j → Answer k
view {k = k} s (answer n σ r) = answer n σ (put-all k r s)

-- A private unknown can go when nothing visible needs it: the newest one, if it is
-- defined, or open and not mentioned. Older ones never refer to it. Else nothing changes.
together : {A B C : Set} → Maybe A → B ⊎ C → Maybe (A × C)
together nothing  _       = nothing
together (just s) (inl _) = nothing
together (just s) (inr g) = just (s , g)

without : {n : Nat} (k : Nat) → Row (suc n) k → Maybe (Row n k)
without     zero    r       = just tt
without {n} (suc k) (r , f) = together (without k r) (top n f)

replaced : {n : Nat} (k : Nat) → Form n → Row (suc n) k → Row n k
replaced     zero    h r       = tt
replaced {n} (suc k) h (r , f) = replaced k h r , lower n h (top n f)

drop : {k : Nat} → Answer k → Answer k
drop (answer zero σ r)                    = answer zero σ r
drop {k} (answer (suc n) (σ , just h) r)  = answer n σ (replaced k h r)
drop {k} a@(answer (suc n) (σ , nothing) r) with without k r
... | nothing = a
... | just s  = answer n σ s

------------------------------------------------------------------------
-- Two ways to stop being symbolic: one instance, or a bounded number of constraints

one : {k : Nat} → Answer k → Val k
one {k} (answer n σ r) = read n k r (model n σ)

-- What is certain about the visible bits: the opposite can't be told.
opposite : {k : Nat} → Atom k → Atom k
opposite (x is b) = x is not b
opposite (x ≐ y)  = x ≢ y
opposite (x ≢ y)  = x ≐ y

is-nothing : {A : Set} → Maybe A → Bool
is-nothing nothing  = true
is-nothing (just _) = false

sure : {k : Nat} → Atom k → Answer k → Bool
sure c a = is-nothing (refine (opposite c) a)

data Narrowed (k : Nat) : Set where
  done       : Answer k → Narrowed k
  impossible : Narrowed k
  owing      : Answer k → Atom k → Problem k → Narrowed k      -- what is still to be told: at least one

narrow      : {k : Nat} → Nat → Problem k → Answer k → Narrowed k
narrow-rest : {k : Nat} → Nat → Problem k → Maybe (Answer k) → Narrowed k
narrow q       []       a = done a
narrow zero    (c ∷ cs) a = owing a c cs
narrow (suc q) (c ∷ cs) a = narrow-rest q cs (refine c a)
narrow-rest q cs nothing  = impossible
narrow-rest q cs (just a) = narrow q cs a

resume : {k : Nat} → Nat → Narrowed k → Narrowed k
resume q (done a)       = done a
resume q impossible     = impossible
resume q (owing a c cs) = narrow q (c ∷ cs) a
