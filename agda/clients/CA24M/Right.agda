{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24M: whichever landed client is asked, and however its status is settled, the
-- answers and the status are those of the ordinary search. So the clients agree with each
-- other, and only their work can differ. An unknown verdict owes at least one search of a
-- skipped subtree, and `exhausted` owes none.
module CA24M.Right where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Skip; Report; walked; skipped; Told; it-is; not-known)
open import CA18B.Hints using (size; key)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree; ask-quick)
import CA19F.Right as F
open import CA20F.Judge using (Verdict; unknown; Why; why; Priced; ends; all-end; says; judge) renaming (it-is to is-it; Right to Right′)
import CA20F.Right as T
open import CA24M.Settle

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  private
    r = route o s γ
    tr = tree o s γ
    reference = search m [] tr

  ----------------------------------------------------------------------
  -- 1. The landed functions, for each client

  answers-of : (c : Client) → fst (ask-quick-of k m c o s γ) ≡ answers reference
  answers-of as-19F     = F.answers-right k m o s γ
  answers-of (as-20F v) = T.answers-right k m v o s γ

  verdict-of : (c : Client) → Right′ (snd (ask-quick-of k m c o s γ)) reference
  verdict-of as-19F     = told (snd (ask-quick k m o s γ)) (F.told-right k m o s γ)
    where
    told : (w : Told) → F.Right w reference → Right′ (from-told w) reference
    told (it-is _) h = h
    told not-known h = tt
  verdict-of (as-20F v) = T.verdict-right k m v o s γ

  outcome-of : (c : Client) → ask-of k m c o s γ ≡ reference
  outcome-of as-19F     = F.outcome-right k m o s γ
  outcome-of (as-20F v) = T.outcome-right k m v o s γ

  -- So two clients have the same answers and the same outcome, and never two different verdicts.
  same-answers : (c d : Client) → fst (ask-quick-of k m c o s γ) ≡ fst (ask-quick-of k m d o s γ)
  same-answers c d = trans (answers-of c) (sym (answers-of d))

  same-outcome : (c d : Client) → ask-of k m c o s γ ≡ ask-of k m d o s γ
  same-outcome c d = trans (outcome-of c) (sym (outcome-of d))

  no-contradiction : (c d : Client) (a b : Status) → snd (ask-quick-of k m c o s γ) ≡ is-it a → snd (ask-quick-of k m d o s γ) ≡ is-it b → a ≡ b
  no-contradiction c d a b p q = trans (says-so c a p) (sym (says-so d b q))
    where
    says-so : (c : Client) (a : Status) → snd (ask-quick-of k m c o s γ) ≡ is-it a → a ≡ status reference
    says-so c a p = by (snd (ask-quick-of k m c o s γ)) p (verdict-of c)
      where
      by : (w : Verdict) → w ≡ is-it a → Right′ w reference → a ≡ status reference
      by _ refl h = h

  ----------------------------------------------------------------------
  -- 2. The two ways to settle the status

  again-verdict : (c : Client) → fst (snd (ask-again k m c o s γ)) ≡ snd (ask-quick-of k m c o s γ)
  again-verdict c = refl

  again-status : (c : Client) → snd (snd (ask-again k m c o s γ)) ≡ status reference
  again-status c = by (snd (ask-quick-of k m c o s γ)) (verdict-of c)
    where
    by : (w : Verdict) → Right′ w reference → final w (status (ask-of k m c o s γ)) ≡ status reference
    by (is-it _)   h = h
    by (unknown _) h = cong status (outcome-of c)

  one-the-same : (c : Client) → (fst (ask-one-report k m c o s γ) , fst (snd (ask-one-report k m c o s γ))) ≡ ask-quick-of k m c o s γ
  one-the-same c = by c r
    where
    by : (c : Client) (r : Route) → (fst (one-report k m c r tr) , fst (snd (one-report k m c r tr))) ≡ quick-of k m c r tr
    by as-19F     (hints-for _ _) = refl
    by as-19F     plain           = refl
    by (as-20F _) (hints-for _ _) = refl
    by (as-20F _) plain           = refl

  one-status : (c : Client) → snd (snd (ask-one-report k m c o s γ)) ≡ status reference
  one-status c = trans (by c r) (again-status c)
    where
    by : (c : Client) (r : Route) → snd (snd (one-report k m c r tr)) ≡ snd (snd (asks-again k m c r tr))
    by as-19F     (hints-for _ _) = refl
    by as-19F     plain           = refl
    by (as-20F _) (hints-for _ _) = refl
    by (as-20F _) plain           = refl

------------------------------------------------------------------------
-- 3. What a verdict owes. `ends` is CA20F's test, and CA19F's is the same one with the
-- solver's keys.

module _ {n : Nat} {A : Set} (js : Priced) where

  owes-none : (us : List (Skip n A)) → all-end js us ≡ true → owed (ends js) us ≡ 0
  owes-none []       e = refl
  owes-none (u ∷ us) e with ends js u
  ... | true  = owes-none us e
  ... | false = no e
    where
    no : false ≡ true → suc (owed (ends js) us) ≡ 0
    no ()

  owes-some : (us : List (Skip n A)) → all-end js us ≡ false → 1 ≤ owed (ends js) us
  owes-some []       ()
  owes-some (u ∷ us) e with ends js u
  ... | true  = owes-some us e
  ... | false = tt

  -- By the verdict
  exhausted-owes-none : (R : Report n A) → judge js R ≡ is-it exhausted → owed (ends js) (skipped R) ≡ 0
  exhausted-owes-none R e = by (walked R) (all-end js (skipped R)) refl e
    where
    by : (w : Status) (b : Bool) → all-end js (skipped R) ≡ b → says {n} {A} w b (why js) ≡ is-it exhausted → owed (ends js) (skipped R) ≡ 0
    by cut       _     h ()
    by exhausted true  h _ = owes-none (skipped R) h
    by exhausted false h ()

  unknown-owes-some : (R : Report n A) (y : Why) → judge js R ≡ unknown y → 1 ≤ owed (ends js) (skipped R)
  unknown-owes-some R y e = by (walked R) (all-end js (skipped R)) refl e
    where
    by : (w : Status) (b : Bool) → all-end js (skipped R) ≡ b → says {n} {A} w b (why js) ≡ unknown y → 1 ≤ owed (ends js) (skipped R)
    by cut       _     h ()
    by exhausted true  h ()
    by exhausted false h _ = owes-some (skipped R) h
