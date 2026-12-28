{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32I, what the text of a saved place fixes. It is read back as what was written, and no part of it
-- and nothing longer is read (1). Another plan, fuel or decision is refused (2). The reader's own text gives
-- its state back, and whatever text is accepted, the state is one where the reader comes by (3). That is
-- all that is known then. `own` holds for every number of answers, so no text says that its caller had
-- read so many: CA32I.Controls has a place that was written by hand and is accepted.
module CA32I.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (Decisions ; answers ; search)
open import CA19B.Plan using (tree)
open import CA22B.Text using (Symbol ; write ; read ; same ; written ; read-back ; same-text ; same-itself ; same-number ; itself)
open import CA23G.Cursor using (ask ; firsts ; without ; later-on)
open import CA30I.Exact using (reads-on)
open import CA30I.Reader using (At ; shown ; after)
open import CA30J.Exact using () renaming (same-means to same-list-is ; same-itself to list-itself)
open import CA31I.Exact using (Whenever ; state-at ; comes-back ; only-its-own ; Rightly ; own-slip ; no-other)
open import CA31I.Place using (Place ; place ; Slip ; slip ; written-out ; admit ; back ; save)
open import CA32I.Codec
open import CA32I.Saved

------------------------------------------------------------------------
-- 1. One text for each saved place

private
  taken : (s : Saved) → get format (read (encode s)) ≡ just (s , [])
  taken s = trans (cong (get format) (read-back (put format s []))) (right format s [])

decoded : (s : Saved) → decode (encode s) ≡ just s
decoded s = trans (cong (_then alone (encode s)) (taken s)) (cong (if-written s) (same-itself (encode s)))

only-its-text : (s : Saved) (text : List Symbol) → decode text ≡ just s → text ≡ encode s
only-its-text s text = from (get format (read text))
  where
  if-so : (s′ : Saved) (b : Bool) → same (encode s′) text ≡ b → if-written s′ b ≡ just s → text ≡ encode s
  if-so s′ true  h e = trans (sym (same-text (encode s′) text h)) (cong encode (once e))
  from : (m : Maybe (Saved × List Nat)) → (m then alone text) ≡ just s → text ≡ encode s
  from (just (s′ , [])) e = if-so s′ (same (encode s′) text) refl e

private
  cancel : {A : Set} (xs ys : List A) → xs ++ ys ≡ xs → ys ≡ []
  cancel []       ys e = e
  cancel (x ∷ xs) ys e = cancel xs ys (cong (λ { [] → [] ; (_ ∷ zs) → zs }) e)

-- No text continues another one.
no-longer : (s t : Saved) (more : List Symbol) → encode s ++ more ≡ encode t → (s ≡ t) × (more ≡ [])
no-longer s t more e = fst both , cancel (encode s) more (trans e (cong encode (sym (fst both))))
  where
  both = no-two format {s} {t} (trans (front format s (read more)) (trans (sym (written (put format s []) more)) (trans (cong read e) (read-back (put format t [])))))

no-text : (text : List Symbol) → ((s : Saved) → text ≡ encode s → ⊥) → decode text ≡ nothing
no-text text none = by (decode text) refl
  where
  by : (r : Maybe Saved) → decode text ≡ r → decode text ≡ nothing
  by nothing  e = e
  by (just s) e = ⊥-elim (none s (only-its-text s text e))

private
  no-cons : {A : Set} {x : A} {xs : List A} → x ∷ xs ≡ [] → ⊥
  no-cons ()

cut-off : (s : Saved) (text : List Symbol) (c : Symbol) (cs : List Symbol) → text ++ (c ∷ cs) ≡ encode s → decode text ≡ nothing
cut-off s text c cs e = no-text text λ t e′ → no-cons (snd (no-longer t s (c ∷ cs) (trans (cong (_++ (c ∷ cs)) (sym e′)) e)))

continued : (s : Saved) (c : Symbol) (cs : List Symbol) → decode (encode s ++ (c ∷ cs)) ≡ nothing
continued s c cs = no-text (encode s ++ (c ∷ cs)) λ t e → no-cons (snd (no-longer s t (c ∷ cs) e))

------------------------------------------------------------------------
-- 2. Another request

plan-itself : (c : Code) → same-plan c c ≡ true
plan-itself c = list-itself (put code c [])

same-plan-is : (c d : Code) → same-plan c d ≡ true → c ≡ d
same-plan-is c d e = fst (no-two code (same-list-is (put code c []) (put code d []) e))

private
  no-more : {b : Bool} → (b ≡ true → ⊥) → b ≡ false
  no-more {true}  h = ⊥-elim (h refl)
  no-more {false} h = refl

module _ (c : Code) (f : Nat) (δ : Decisions) where

  private
    judged : (s : Saved) → restore c f δ (encode s) ≡ known c f δ (just s)
    judged s = cong (known c f δ) (decoded s)

  another-version : (v : Nat) (d : Code) (z : Slip) → (v ≡ this-version → ⊥) → restore c f δ (encode (saved v d z)) ≡ inl other-version
  another-version v d z no = trans (judged (saved v d z)) (cong (λ b → compared c f δ b (same-plan c d) z) (no-more λ e → no (same-number v this-version e)))

  -- Whatever the place, and also if the first row, or all rows, are the same
  another-plan : (d : Code) (z : Slip) → (c ≡ d → ⊥) → restore c f δ (encode (saved this-version d z)) ≡ inl other-plan
  another-plan d z no = trans (judged (saved this-version d z)) (cong (λ b → compared c f δ true b z) (no-more λ e → no (same-plan-is c d e)))

  private
    own-plan : (z : Slip) → restore c f δ (encode (saved this-version c z)) ≡ arrived c f δ (admit f δ (meaning c) z)
    own-plan z = trans (judged (saved this-version c z)) (cong (λ b → compared c f δ true b z) (plan-itself c))

  another-run : (z : Slip) → ((Slip.for-fuel z ≡ f) × (Slip.for-given z ≡ δ) → ⊥) → restore c f δ (encode (saved this-version c z)) ≡ inl other-run
  another-run z no = trans (own-plan z) (by (admit f δ (meaning c) z) (no-other f δ (meaning c) z))
    where
    by : (m : Maybe (Place f δ (meaning c))) → Whenever (λ x → (Slip.for-fuel z ≡ f) × ((Slip.for-given z ≡ δ) × (written-out f δ x ≡ z))) m → arrived c f δ m ≡ inl other-run
    by nothing  _                 = refl
    by (just _) (same , (as , _)) = ⊥-elim (no (same , as))

  ----------------------------------------------------------------------
  -- 3. The same request

  -- The reader's own text gives its state back, after any number of answers.
  own : (q : Nat) → Whenever (λ s → restore c f δ (store c f δ s) ≡ inr s) (state-at f δ (meaning c) q)
  own q = by (state-at f δ (meaning c) q) (comes-back f δ (meaning c) q)
    where
    by : (m : Maybe (Here c f δ)) → Whenever (λ s → back f δ (meaning c) (save f δ (meaning c) s) ≡ just s) m → Whenever (λ s → restore c f δ (store c f δ s) ≡ inr s) m
    by nothing  _ = tt
    by (just s) h = trans (own-plan (written-out f δ (save f δ (meaning c) s))) (trans (cong (arrived c f δ) (own-slip f δ (meaning c) (save f δ (meaning c) s))) (cong (standing c f δ) h))

  If-restored : (Here c f δ → Set) → Refusal ⊎ Here c f δ → Set
  If-restored P (inl _) = ⊤
  If-restored P (inr s) = P s

  -- What the reader has from here on is what the search has after q answers.
  Goes-on : Here c f δ → Set
  Goes-on s = Σ Nat λ q → (state-at f δ (meaning c) q ≡ just s) × ((k : Nat) → ask (shown f) (after f) k (just s) ≡ firsts k (without q (answers (search f δ (tree (meaning c))))))

  -- WHATEVER TEXT IS ACCEPTED: it is of this version, plan, fuel and decisions, and the state is one that the reader has after some number of answers.
  reachable : (text : List Symbol) → If-restored Goes-on (restore c f δ text)
  reachable text = by (decode text)
    where
    stood : (x : Place f δ (meaning c)) → If-restored Goes-on (standing c f δ (back f δ (meaning c) x))
    stood x = here (back f δ (meaning c) x) (only-its-own f δ (meaning c) x)
      where
      here : (m : Maybe (Here c f δ)) → Whenever (Rightly f δ (meaning c) x) m → If-restored Goes-on (standing c f δ m)
      here nothing  _             = tt
      here (just s) (_ , (q , h)) = q , (h , λ k → trans (cong (ask (shown f) (after f) k) (sym h)) (reads-on f δ (meaning c) q k))
    arrives : (m : Maybe (Place f δ (meaning c))) → If-restored Goes-on (arrived c f δ m)
    arrives nothing  = tt
    arrives (just x) = stood x
    compares : (a b : Bool) (z : Slip) → If-restored Goes-on (compared c f δ a b z)
    compares false _     z = tt
    compares true  false z = tt
    compares true  true  z = arrives (admit f δ (meaning c) z)
    by : (m : Maybe Saved) → If-restored Goes-on (known c f δ m)
    by nothing              = tt
    by (just (saved v d z)) = compares (v == this-version) (same-plan c d) z

  only-this-request : (text : List Symbol) → If-restored (λ _ → Σ (Place f δ (meaning c)) λ x → text ≡ encode (saved this-version c (written-out f δ x))) (restore c f δ text)
  only-this-request text = by (decode text) refl
    where
    P : Here c f δ → Set
    P _ = Σ (Place f δ (meaning c)) λ x → text ≡ encode (saved this-version c (written-out f δ x))
    stood : (x : Place f δ (meaning c)) → text ≡ encode (saved this-version c (written-out f δ x)) → If-restored P (standing c f δ (back f δ (meaning c) x))
    stood x e = here (back f δ (meaning c) x)
      where
      here : (m : Maybe (Here c f δ)) → If-restored P (standing c f δ m)
      here nothing  = tt
      here (just s) = x , e
    compares : (v : Nat) (d : Code) (z : Slip) → text ≡ encode (saved v d z) → (a b : Bool) → (v == this-version) ≡ a → same-plan c d ≡ b → If-restored P (compared c f δ a b z)
    compares v d z e false _     _ _ = tt
    compares v d z e true  false _ _ = tt
    compares v d z e true  true  g h = arrives (admit f δ (meaning c) z) (no-other f δ (meaning c) z)
      where
      arrives : (m : Maybe (Place f δ (meaning c))) → Whenever (λ x → (Slip.for-fuel z ≡ f) × ((Slip.for-given z ≡ δ) × (written-out f δ x ≡ z))) m → If-restored P (arrived c f δ m)
      arrives nothing  _             = tt
      arrives (just x) (_ , (_ , w)) = stood x (trans e (cong encode (trans (cong (λ v → saved v d z) (same-number v this-version g)) (trans (cong (λ d → saved this-version d z) (sym (same-plan-is c d h))) (cong (saved this-version c) (sym w))))))
    by : (m : Maybe Saved) → decode text ≡ m → If-restored P (known c f δ m)
    by nothing              _ = tt
    by (just (saved v d z)) e = compares v d z (only-its-text (saved v d z) text e) (v == this-version) (same-plan c d) refl refl
