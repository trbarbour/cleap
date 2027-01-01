{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, the theorems for CA27F's blocks and CA37G's count. A block's number is its place in the family, the oldest one 0. Blocks that show nothing
-- have no member, but the others keep their numbers.
--   `paid-log as g` is what the first g solves of the family as are for. It doesn't ask which limits were known before.
--   Two entries always differ in a block (`paid-once`), each number is right for its choice (`paid-numbers`), and the landed program pays exactly the
--   first entries of this log, whatever turns it gets (`turns-pay`).
module CA38G.OfBlocks where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Val)
open import CA15C.Finite using (Once ; size)
open import CA13H.Language using (_⇔_)
open import CA23F.Numbers using (+-zero ; +-comm ; ≤-refl ; ≤-trans ; ≤-more)
open import CA27F.Exact using (Shows ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA29D.OfBlocks using (Some)
open import CA35F.Solved using (solve-block)
open import CA37G.OfBlocks using (shows? ; shows-is ; laws ; as-shown ; from-unknown)
open import CA37G.Packed renaming (turns to turns-before)
open import CA37G.Right using (module Counting)
import CA37G.Right as R
open import CA37G.Turns using (same-paid ; Narrower ; next-need)
open import CA38G.Labelled
open import CA38G.Labels
open import CA38G.Meaning
open import CA38G.Turns
open import CA38G.Unique

private variable
  j n : Nat

module _ {j : Nat} where
  open Tagged (meet-blocks {j}) public
  open Once-each (meet-blocks {j}) public

  named : Family (Block j) n → List T.Member
  named {zero}  _        = []
  named {suc n} (as , a) = with-one (with-tag (single n) (counted (solve-block a))) (named as)

  -- They are the members of the landed program.
  named-bare : (as : Family (Block j) n) → bares (named as) ≡ members as
  named-bare {zero}  _        = refl
  named-bare {suc n} (as , a) = by (counted (solve-block a))
    where
    by : (r : Maybe (Block j × Nat)) → bares (with-one (with-tag (single n) r) (named as)) ≡ with-one r (members as)
    by nothing  = named-bare as
    by (just c) = cong (c ∷_) (named-bare as)

  paid-log : Family (Block j) n → Nat → List Entry
  paid-log as g = log g (T.next 0 (named as))

  ------------------------------------------------------------------------
  -- 1. Nothing twice

  private
    one-less : (a b : Nat) → suc a ≤ b → suc a ≤ suc b
    one-less a b l = ≤-trans a (suc a) b (subst (a ≤_) (+-comm a 1) (≤-more a 1)) l

    not-less : (a : Nat) → suc a ≤ a → ⊥
    not-less zero    ()
    not-less (suc a) l = not-less a l

  -- Each of them is one block alone, and older ones have smaller numbers.
  named-single : (as : Family (Block j) n) (x : T.Member) → x ∈ named as → (suc (own-of x) ≤ n) × (tag-of x ≡ single (own-of x))
  named-single {zero}  _        x ()
  named-single {suc n} (as , a) x = by (counted (solve-block a))
    where
    older : x ∈ named as → (suc (own-of x) ≤ suc n) × (tag-of x ≡ single (own-of x))
    older i = one-less (own-of x) n (fst (named-single as x i)) , snd (named-single as x i)
    by : (r : Maybe (Block j × Nat)) → x ∈ with-one (with-tag (single n) r) (named as) → (suc (own-of x) ≤ suc n) × (tag-of x ≡ single (own-of x))
    by nothing  i          = older i
    by (just c) (inl refl) = ≤-refl n , refl
    by (just c) (inr i)    = older i

  named-good : (as : Family (Block j) n) → Good (named as)
  named-good {n} as = record { clean = record { has-own = own-in ; alone = not-in } ; unlike = all-unlike as }
    where
    own-in : (x : T.Member) → x ∈ named as → at (own-of x) (set-of x) ≡ true
    own-in x i = trans (cong (λ t → at (own-of x) (made t)) (snd (named-single as x i))) (at-only (own-of x))
    not-in : (x y : T.Member) → x ∈ named as → y ∈ named as → Other x y → at (own-of x) (set-of y) ≡ false
    not-in x y _ i o = trans (cong (λ t → at (own-of x) (made t)) (snd (named-single as y i))) (only-one (own-of x) (own-of y) o)
    all-unlike : {n : Nat} (as : Family (Block j) n) → Unlike (named as)
    all-unlike {zero}  _        = tt
    all-unlike {suc n} (as , a) = by (counted (solve-block a))
      where
      by : (r : Maybe (Block j × Nat)) → Unlike (with-one (with-tag (single n) r) (named as))
      by nothing  = all-unlike as
      by (just c) = (λ x i e → not-less n (subst (λ k → suc k ≤ n) (sym e) (fst (named-single as x i)))) , all-unlike as

  -- No choice of blocks is paid for twice, with any budget.
  paid-once : (as : Family (Block j) n) (g : Nat) → All-differ (paid-log as g)
  paid-once as g = log-unlike g (T.next 0 (named as)) (fst (next-fits 0 (named as) (named-good as)))

  -- Each choice has two blocks or more, and only blocks that have a member.
  paid-chosen : (as : Family (Block j) n) (g : Nat) (e : Entry) → e ∈ paid-log as g → Chosen (named as) (fst e)
  paid-chosen as g = log-chosen g 0 (named as) (named-good as)

  ------------------------------------------------------------------------
  -- 2. The landed program pays for the first entries of the log.

  same-turns : (gs : List Nat) (S : State {j}) → turns-before gs S ≡ turns (meet-blocks {j}) gs S
  same-turns []       S = refl
  same-turns (g ∷ gs) S = same-turns gs (turn g S)

  record First-entries (as : Family (Block j) n) (c : Nat) (S : State {j}) : Set where
    field
      entries : Nat
      bounded : entries ≤ c
      pays    : paid S ≡ size (paid-log as entries)
  open First-entries public

  -- From any limits that were known before, and with any turns
  turns-pay : (as : Family (Block j) n) (l h : Nat) (gs : List Nat) → First-entries as (credit gs) (turns-before gs (started l h as))
  turns-pay as l h gs = record { entries = used O ; bounded = no-more O ; pays = trans (cong paid (same-turns gs S)) (trans (same-paid (as-budget O)) counted-by) }
    where
    S = started l h as
    O = as-one meet-blocks gs S
    counted-by : paid (on-from meet-blocks (used O) S) ≡ size (paid-log as (used O))
    counted-by = trans (cong (λ W → paid (go (used O) W (low S) (high S) 0 0)) (sym (trans (bare-next 0 (named as)) (cong (next 0) (named-bare as)))))
      (trans (bare-paid (used O) (T.next 0 (named as)) (low S) (high S) 0 0) (+-zero (size (paid-log as (used O)))))

  -- Turns cost no more than one turn with the same credit.
  turns-not-dearer : (as : Family (Block j) n) (l h : Nat) (gs : List Nat) → paid (turns-before gs (started l h as)) ≤ paid (turn (credit gs) (started l h as))
  turns-not-dearer as l h gs = subst (λ T → paid T ≤ paid (turn (credit gs) S)) (sym (same-turns gs S)) (never-dearer meet-blocks gs S)
    where S = started l h as

  ------------------------------------------------------------------------
  -- 3. The numbers

  -- Does the block with this number show the tuple?
  shown-by : Family (Block j) n → Nat → Val j → Bool
  shown-by {zero}  _        k v = false
  shown-by {suc n} (as , a) k v = by (same-number? k n)
    where
    by : (k ≡ n) ⊎ (k ≡ n → ⊥) → Bool
    by (inl _) = shows? a v
    by (inr _) = shown-by as k v

  module _ (as : Family (Block j) n) (us : List (Val j)) (U : Lists (Some as) us) where
    open Counting us (shows? {j})

    private
      module M = Meaning (shown-by as)
      L = laws us (fst U)

      yes-no : (p q : Bool) → (p ≡ true → q ≡ true) → (q ≡ true → p ≡ true) → p ≡ q
      yes-no true  true  f g = refl
      yes-no true  false f g = sym (f refl)
      yes-no false true  f g = g refl
      yes-no false false f g = refl

      fit : {m : Nat} (bs : Family (Block j) m) → ((v : Val j) → Some bs v → v ∈ us) → ((k : Nat) (v : Val j) → suc k ≤ m → shown-by as k v ≡ shown-by bs k v) →
            M.Each-tagged us shows? meet-blocks L (named bs)
      fit {zero}  _        i s = tt
      fit {suc m} (bs , b) i s = by (counted (solve-block b)) refl
        where
        before : (k : Nat) (v : Val j) → suc k ≤ m → shown-by as k v ≡ shown-by bs k v
        before k v l = trans (s k v (one-less k m l)) (older (same-number? k m) refl)
          where
          older : (r : (k ≡ m) ⊎ (k ≡ m → ⊥)) → same-number? k m ≡ r → shown-by (bs , b) k v ≡ shown-by bs k v
          older (inl refl) e = ⊥-elim (not-less m l)
          older (inr _)    e rewrite e = refl
        newest : (v : Val j) → shown-by as m v ≡ shows? b v
        newest v = trans (s m v (≤-refl m)) (itself (same-number? m m) refl)
          where
          itself : (r : (m ≡ m) ⊎ (m ≡ m → ⊥)) → same-number? m m ≡ r → shown-by (bs , b) m v ≡ shows? b v
          itself (inl _) e rewrite e = refl
          itself (inr x) e = ⊥-elim (x refl)
        rest = fit bs (λ v p → i v (inl p)) before
        by : (r : Maybe (Block j × Nat)) → counted (solve-block b) ≡ r → M.Each-tagged us shows? meet-blocks L (with-one (with-tag (single m) r) (named bs))
        by nothing  e = rest
        by (just (c , k)) e = ((trans (snd S) (sym c-same) , λ v p → i v (inr (fst (fst S v) p))) , λ v → trans (c-shows v) (trans (sym (newest v)) (sym (M.show-only 0 m v)))) , rest
          where
          S = as-shown b (c , k) e
          c-shows : (v : Val j) → shows? c v ≡ shows? b v
          c-shows v = yes-no _ _ (λ p → snd (shows-is b v) (fst (fst S v) (fst (shows-is c v) p))) (λ p → snd (shows-is c v) (snd (fst S v) (fst (shows-is b v) p)))
          c-same : tuples c ≡ tuples b
          c-same = trans (sym (tuples-right c (shown c) (shown-lists c))) (tuples-right b (shown c) (fst (shown-lists c) , λ v →
            (λ m → fst (fst S v) (fst (snd (shown-lists c) v) m)) , λ s → snd (snd (shown-lists c) v) (snd (fst S v) s)))

    -- Each member shows what its one block shows, and only tuples of the union.
    named-fits : M.Each-tagged us shows? meet-blocks L (named as)
    named-fits = fit as (λ v p → snd (snd U v) p) (λ k v _ → refl)

    -- Each number is how many tuples of the union all blocks of the choice show. `Meaning.all-show-means` and `means-all-show` say what `all-show` is.
    paid-numbers : (g : Nat) (e : Entry) → e ∈ paid-log as g → snd e ≡ count (M.all-show (fst e))
    paid-numbers g = M.log-numbers us shows? meet-blocks L g (T.next 0 (named as)) _
      (M.next-holds-tagged us shows? meet-blocks L 0 (named as) _ named-fits refl)

    ------------------------------------------------------------------------
    -- 4. The limits of turns

    private
      open R.Theorems us shows? meet-blocks L

      bare-each : (ms : List T.Member) → M.Each-tagged us shows? meet-blocks L ms → Each (bares ms)
      bare-each []       e              = tt
      bare-each (m ∷ ms) ((f , _) , es) = f , bare-each ms es

      each : Each (members as)
      each = subst Each (named-bare as) (bare-each (named as) named-fits)

    -- The members of the landed program show as many tuples as the union has.
    union-is : union (members as) ≡ size us
    union-is = trans (sym (fst (exact g (union (members as)) (unknown as) (begin-sound 0 (total (members as)) (members as) each tt (total-above (members as) each)) (next-need meet-blocks 0 (members as)))))
      (fst (from-unknown as us U g (≤-refl g)))
      where g = choices {j} (size (members as))

    -- From safe limits the limits after turns are at least as narrow as those after one turn with the same credit.
    turns-not-wider : (l h : Nat) → l ≤ size us → size us ≤ h → (gs : List Nat) → Narrower meet-blocks (turn (credit gs) (started l h as)) (turns-before gs (started l h as))
    turns-not-wider l h b a gs = subst (Narrower meet-blocks (turn (credit gs) S)) (sym (same-turns gs S))
      (Never.wider meet-blocks us shows? L gs S (union (members as)) (look-looked meet-blocks (next 0 (members as)) l h 0 0)
        (begin-sound l h (members as) each (subst (l ≤_) (sym union-is) b) (subst (_≤ h) (sym union-is) a)))
      where S = started l h as
