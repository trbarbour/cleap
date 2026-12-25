{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14B, what any policy gets: the beginning of the search's answers when it
-- stops, and all of them with the search's status when the run completes. Quotas,
-- empty chunks and the policy's data make no difference to that.
module CA14B.Correct where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA10E.Fuel using (sound-injective)
open import CA11F.Machine
open import CA11F.Meaning
open import CA11F.Work using (work; total)
open import CA14B.Policy
open import CA14B.Loop

module _ {A P : Set} where

  -- What a run says of an outcome, by its ending.
  Says : Ending → List A → Outcome A → Set
  Says stopped       vs o = Σ (List A) λ later → vs ++ later ≡ answers o
  Says (completed s) vs o = outcome vs s ≡ o

  private
    behind : (e : Ending) (vs ws : List A) {o u : Outcome A} → join (outcome vs exhausted) o ≡ u → Says e ws o → Says e (vs ++ ws) u
    behind stopped       vs ws refl (later , h) = later , trans (++-assoc vs ws later) (cong (vs ++_) h)
    behind (completed s) vs ws refl refl        = refl

  module _ (π : Policy A P) where

    loop-says  : (σ : State A) (h : Acc (work σ)) (p : P) → Says (ending (loop π σ h p)) (given (loop π σ h p)) ⟦ σ ⟧
    round-says : (vs : List A) (s : Status) (k : List (Item A)) (h : Acc (work (state [] s k))) (x : P × Request) {o : Outcome A}
               → join (outcome vs exhausted) ⟦ state [] s k ⟧ ≡ o → Says (ending (round π vs s k h x)) (given (round π vs s k h x)) o
    loop-says σ@(state vs s k) h p = round-says (onto vs []) s k h _ (collect-means σ)
    round-says vs s []      h       (p , _)      refl = sym (all vs s)
      where
      all : (vs : List A) (s : Status) → outcome (vs ++ []) (both s exhausted) ≡ outcome vs s
      all vs s = two (++-[] vs) (both-exhaustedʳ s)
        where
        two : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
        two refl refl = refl
    round-says vs s (i ∷ k) h       (p , stop)   refl = _ , refl
    round-says vs s (i ∷ k) (acc h) (p , more q) e    =
      behind (ending r) vs (given r) (trans (cong (join (outcome vs exhausted)) (resume-means (suc q) (state [] s (i ∷ k)))) e)
        (loop-says (resume (suc q) (state [] s (i ∷ k))) (h _ (shrinks q s i k)) p)
      where r = loop π (resume (suc q) (state [] s (i ∷ k))) (h _ (shrinks q s i k)) p

    consume-says : (n : Nat) (δ : Decisions) (t : Tree A) → Says (ending (consume π n δ t)) (given (consume π n δ t)) (search n δ t)
    consume-says n δ t = subst (Says (ending (consume π n δ t)) (given (consume π n δ t))) (start-means n δ t) (loop-says (start n δ t) _ (initial π))

    -- The number of requests is at most the work: no policy can keep a run going.
    loop-asks  : (σ : State A) (h : Acc (work σ)) (p : P) → asked (loop π σ h p) ≤ work σ
    round-asks : (vs : List A) (s : Status) (k : List (Item A)) (h : Acc (work (state [] s k))) (x : P × Request) → asked (round π vs s k h x) ≤ work (state [] s k)
    loop-asks (state vs s k) h p = round-asks (onto vs []) s k h _
    round-asks vs s []      h       (p , _)      = tt
    round-asks vs s (i ∷ k) h       (p , stop)   = tt
    round-asks vs s (i ∷ k) (acc h) (p , more q) =
      ≤-trans (suc (asked r)) (suc (work ρ)) (work (state [] s (i ∷ k))) (loop-asks ρ (h _ (shrinks q s i k)) p) (shrinks q s i k)
      where
      ρ = resume (suc q) (state [] s (i ∷ k))
      r = loop π ρ (h _ (shrinks q s i k)) p

    consume-asks : (n : Nat) (δ : Decisions) (t : Tree A) → asked (consume π n δ t) ≤ work (start n δ t)
    consume-asks n δ t = loop-asks (start n δ t) _ (initial π)

    -- And it is less when the policy stopped: `stopped` means that work is pending,
    -- also if the policy asked to stop when the machine was already finished.
    loop-stops  : (σ : State A) (h : Acc (work σ)) (p : P) → ending (loop π σ h p) ≡ stopped → suc (asked (loop π σ h p)) ≤ work σ
    round-stops : (vs : List A) (s : Status) (k : List (Item A)) (h : Acc (work (state [] s k))) (x : P × Request)
                → ending (round π vs s k h x) ≡ stopped → suc (asked (round π vs s k h x)) ≤ work (state [] s k)
    loop-stops (state vs s k) h p = round-stops (onto vs []) s k h _
    round-stops vs s []               h       (p , _)      ()
    round-stops vs s (item n δ t ∷ k) h       (p , stop)   e = costs n δ t (total k)
    round-stops vs s (i ∷ k)          (acc h) (p , more q) e =
      ≤-trans (suc (suc (asked r))) (suc (work ρ)) (work (state [] s (i ∷ k))) (loop-stops ρ (h _ (shrinks q s i k)) p e) (shrinks q s i k)
      where
      ρ = resume (suc q) (state [] s (i ∷ k))
      r = loop π ρ (h _ (shrinks q s i k)) p

    consume-stops : (n : Nat) (δ : Decisions) (t : Tree A) → ending (consume π n δ t) ≡ stopped → suc (asked (consume π n δ t)) ≤ work (start n δ t)
    consume-stops n δ t = loop-stops (start n δ t) _ (initial π)

    ----------------------------------------------------------------------
    -- The policy decided on exactly what is returned

    -- From data `p`, the policy was shown the chunks of the run, each once and in this
    -- order, as pauses until the last; and the run did what it answered.
    Follows : P → Run A P → Set
    Follows p (last vs stopped p′)       = react π p vs paused ≡ (p′ , stop)
    Follows p (last vs (completed s) p′) = fst (react π p vs (finished s)) ≡ p′
    Follows p (vs ,, r)                  = Σ P λ p′ → Σ Nat λ q → (react π p vs paused ≡ (p′ , more q)) × Follows p′ r

    loop-follows  : (σ : State A) (h : Acc (work σ)) (p : P) → Follows p (loop π σ h p)
    round-follows : (vs : List A) (s : Status) (k : List (Item A)) (h : Acc (work (state [] s k))) (x : P × Request) {p : P}
                  → react π p vs (phase (state [] s k)) ≡ x → Follows p (round π vs s k h x)
    loop-follows (state vs s [])      h p = round-follows (onto vs []) s [] h _ refl
    loop-follows (state vs s (i ∷ k)) h p = round-follows (onto vs []) s (i ∷ k) h _ refl
    round-follows vs s []      h       (p , _)      e = cong fst e
    round-follows vs s (i ∷ k) h       (p , stop)   e = e
    round-follows vs s (i ∷ k) (acc h) (p , more q) e = p , q , e , loop-follows (resume (suc q) (state [] s (i ∷ k))) (h _ (shrinks q s i k)) p

    consume-follows : (n : Nat) (δ : Decisions) (t : Tree A) → Follows (initial π) (consume π n δ t)
    consume-follows n δ t = loop-follows (start n δ t) _ (initial π)

    ----------------------------------------------------------------------
    -- The two endings, for a client

    at-stop : (n : Nat) (δ : Decisions) (t : Tree A) → ending (consume π n δ t) ≡ stopped
            → Σ (List A) λ later → given (consume π n δ t) ++ later ≡ answers (search n δ t)
    at-stop n δ t e = subst (λ e → Says e (given (consume π n δ t)) (search n δ t)) e (consume-says n δ t)

    at-completion : (n : Nat) (δ : Decisions) (t : Tree A) {s : Status} → ending (consume π n δ t) ≡ completed s
                  → outcome (given (consume π n δ t)) s ≡ search n δ t
    at-completion n δ t e = subst (λ e → Says e (given (consume π n δ t)) (search n δ t)) e (consume-says n δ t)

    -- Only here absence can be concluded: position by position, all derivations.
    at-exhaustion : (n : Nat) (δ : Decisions) (t : Tree A) → ending (consume π n δ t) ≡ completed exhausted
                  → {v : A} → v ∈ given (consume π n δ t) ≅ Derivation δ t v
    at-exhaustion n δ t e = by (at-completion n δ t e)
      where
      by : {o : Outcome A} → o ≡ search n δ t → {h : Exhausted (status o)} {v : A} → v ∈ answers o ≅ Derivation δ t v
      by refl {h} = exact n δ t h

  ----------------------------------------------------------------------
  -- One position for each occurrence, also when values are equal and after a stop

  beginning : (e : Ending) (vs : List A) (o : Outcome A) → Says e vs o → Σ (List A) λ later → vs ++ later ≡ answers o
  beginning stopped       vs o h    = h
  beginning (completed s) vs o refl = [] , ++-[] vs

  module Occurrences (π : Policy A P) (n : Nat) (δ : Decisions) (t : Tree A) where

    private
      before : Σ (List A) λ later → given (consume π n δ t) ++ later ≡ answers (search n δ t)
      before = beginning (ending (consume π n δ t)) (given (consume π n δ t)) (search n δ t) (consume-says π n δ t)

      keep : {vs later xs : List A} → vs ++ later ≡ xs → {v : A} → v ∈ vs → v ∈ xs
      keep {vs} refl = ∈-++ˡ vs

      keep-apart : {vs later xs : List A} (e : vs ++ later ≡ xs) {v : A} (x y : v ∈ vs) → keep e x ≡ keep e y → x ≡ y
      keep-apart {vs} refl {v} x y h = inl-injective (trans (sym (to-from (∈-++ vs) (inl x))) (trans (cong (∈-++⁻ vs) h) (to-from (∈-++ vs) (inl y))))
        where
        inl-injective : {X Y : Set} {x y : X} → _≡_ {A = X ⊎ Y} (inl x) (inl y) → x ≡ y
        inl-injective {x = x} = cong λ { (inl z) → z ; (inr _) → x }

    derivation : {v : A} → v ∈ given (consume π n δ t) → Derivation δ t v
    derivation x = sound n δ t (keep (snd before) x)

    -- Never two for one derivation.
    distinct : {v : A} (x y : v ∈ given (consume π n δ t)) → derivation x ≡ derivation y → x ≡ y
    distinct x y h = keep-apart (snd before) x y (sound-injective n δ t _ _ h)
