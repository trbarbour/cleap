{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19I, which occurrence each answer is, with either store. CA18A says it of the
-- search by rounds with the runtime's list: at each place the certificate reads the
-- derivation that stands at the same place of CA17A's order. CA11J.RoundsStoresCertified has
-- an equation of outcomes between the stores, and makes the certificate of the compressed
-- one by transport along it. Such a transport moves three things together: a position, its
-- place, and what the certificate reads there (`moved`). So the statement of CA18A moves too
-- (`certified-in`). Nothing about the order is proved here again.
--
-- Then a place has one origin, whatever the store and however the requests are split
-- (`same-origin`, `same-origin-on-pages`).
module CA19I.Stores where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Outcome using (Outcome; answers)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import CA10A.Answers
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11F.Meaning using (++-assoc)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsCertified using (by-rounds-given; answers-by-rounds)
open import CA11J.RoundsStores
open import CA11J.RoundsStoresCertified
open import CA17A.Sorting using (map)
open import CA18A.Occurrences using (_‼_; place; in-order; in-source; certified-source)

private variable
  A : Set
  v : A

------------------------------------------------------------------------
-- A certificate moved along an equation of outcomes

-- A position of the new outcome is one of the old, at the same place, and the moved
-- certificate reads at it what the old one reads there.
moved : {τ : Ty} {e : Exp ∅ τ} {r r′ : Outcome (Val τ)} (q : r ≡ r′) (c : Answers {τ} e r) {v : Val τ} (m : v ∈ answers r′)
      → Σ (v ∈ answers r) λ m′ → (place (answers r) m′ ≡ place (answers r′) m) × (founded c m′ ≡ founded (subst (Answers {τ} e) q c) m)
moved refl c m = m , refl , refl

------------------------------------------------------------------------
-- Every answer of a session, with either store

-- An answer's origin: its value with its derivation in the source program.
Origin : Linked → Set
Origin p = Σ (Val (ty p)) (_yields_ {ty p} (source p))

-- All of them, in CA17A's order for this first limit. No store and no request is in it.
origins : (p : Linked) (first : Nat) → List (Origin p)
origins p first = map (in-source p first []) (in-order first (shape p))

-- What the certificate reads at a position.
origin : (s : Keeping) (p : Linked) (first : Nat) (rs : List Request) {v : Val (ty p)} → v ∈ answers (by-rounds-given-in s p first rs) → Origin p
origin s p first rs {v} m = v , founded (answers-by-rounds-in s p first rs) m

certified-in : (s : Keeping) (p : Linked) (first : Nat) (rs : List Request) {v : Val (ty p)} (m : v ∈ answers (by-rounds-given-in s p first rs))
             → origins p first ‼ place (answers (by-rounds-given-in s p first rs)) m ≡ just (origin s p first rs m)
certified-in s p first rs {v} m =
  let m′ , at , is = moved (sym (same-given s first (shape p) rs)) (answers-by-rounds p first rs) m in
  trans (cong (origins p first ‼_) (sym at)) (trans (certified-source p first rs m′) (cong (λ d → just (v , d)) is))

private
  just-once : {a b : A} → just a ≡ just b → a ≡ b
  just-once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

module _ (p : Linked) (first : Nat) where

  private
    out : Keeping → List Request → List (Val (ty p))
    out s rs = answers (by-rounds-given-in s p first rs)

  -- One store or two, the same requests or others: equal places have the same origin.
  same-origin : (s s′ : Keeping) (rs rs′ : List Request) {v w : Val (ty p)} (m : v ∈ out s rs) (n : w ∈ out s′ rs′)
              → place (out s rs) m ≡ place (out s′ rs′) n → origin s p first rs m ≡ origin s′ p first rs′ n
  same-origin s s′ rs rs′ m n e = just-once (trans (sym (certified-in s p first rs m)) (trans (cong (origins p first ‼_) e) (certified-in s′ p first rs′ n)))

------------------------------------------------------------------------
-- A session split into two pages

serve-in-++ : (s : Keeping) (rs rs′ : List Request) (x : SessionIn s A) → fst (serve-in s (rs ++ rs′) x) ≡ fst (serve-in s rs x) ++ fst (serve-in s rs′ (snd (serve-in s rs x)))
serve-in-++ s []       rs′ x = refl
serve-in-++ s (r ∷ rs) rs′ x with more-in s r x
... | vs , y = trans (cong (vs ++_) (serve-in-++ s rs rs′ y)) (sym (++-assoc vs _ _))

private
  place-same : {xs ys : List A} (e : xs ≡ ys) (m : v ∈ xs) → place ys (subst (v ∈_) e m) ≡ place xs m
  place-same refl m = refl

  place-later : (xs : List A) {ys : List A} (m : v ∈ ys) → place (xs ++ ys) (∈-++ʳ xs m) ≡ length xs + place ys m
  place-later []       m = refl
  place-later (x ∷ xs) m = cong suc (place-later xs m)

module _ (s : Keeping) (p : Linked) (first : Nat) (rs rs′ : List Request) where

  -- What the first page gave, and what the second one gives that goes on from the session it left.
  page₁ page₂ : List (Val (ty p))
  page₁ = fst (serve-in s rs (by-rounds-in s first (shape p)))
  page₂ = fst (serve-in s rs′ (snd (serve-in s rs (by-rounds-in s first (shape p)))))

  -- A position of the second page is one of the whole session, as many places further as the first page is long.
  in-whole : {v : Val (ty p)} → v ∈ page₂ → v ∈ answers (by-rounds-given-in s p first (rs ++ rs′))
  in-whole {v} m = subst (v ∈_) (sym (serve-in-++ s rs rs′ (by-rounds-in s first (shape p)))) (∈-++ʳ page₁ m)

  in-whole-at : {v : Val (ty p)} (m : v ∈ page₂) → place (answers (by-rounds-given-in s p first (rs ++ rs′))) (in-whole m) ≡ length page₁ + place page₂ m
  in-whole-at m = trans (place-same (sym (serve-in-++ s rs rs′ (by-rounds-in s first (shape p)))) (∈-++ʳ page₁ m)) (place-later page₁ m)

  origin₂ : {v : Val (ty p)} → v ∈ page₂ → Origin p
  origin₂ m = origin s p first (rs ++ rs′) (in-whole m)

  certified₂ : {v : Val (ty p)} (m : v ∈ page₂) → origins p first ‼ (length page₁ + place page₂ m) ≡ just (origin₂ m)
  certified₂ m = trans (cong (origins p first ‼_) (sym (in-whole-at m))) (certified-in s p first (rs ++ rs′) (in-whole m))

-- Two ways to split a session, each with its store. The same count from the beginning is the same origin.
same-origin-on-pages : (p : Linked) (first : Nat) (s s′ : Keeping) (as bs as′ bs′ : List Request) {v w : Val (ty p)}
                       (m : v ∈ page₂ s p first as bs) (n : w ∈ page₂ s′ p first as′ bs′)
                     → length (page₁ s p first as bs) + place (page₂ s p first as bs) m ≡ length (page₁ s′ p first as′ bs′) + place (page₂ s′ p first as′ bs′) n
                     → origin₂ s p first as bs m ≡ origin₂ s′ p first as′ bs′ n
same-origin-on-pages p first s s′ as bs as′ bs′ m n e = just-once
  (trans (sym (certified₂ s p first as bs m)) (trans (cong (origins p first ‼_) e) (certified₂ s′ p first as′ bs′ n)))
