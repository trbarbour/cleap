{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36R, what the count says, for all blocks. The ledger that it is given must be sound, and the limits must be safe. Then after any turns
--
-- * the number of the union is between the limits (`safe`), also if a budget ended too early or five members share a tuple;
-- * if the count is settled, both limits are the number of the union (`settled-is`);
-- * if five members are named, each four of them share something (`five-right`);
-- * the limits are never wider than before (`narrower-than`);
-- * another way to group the fours changes nothing at all (`any-groups`);
-- * with a budget for all fours that are lacking, the count is settled or names five (`fours-end`).
module CA36R.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest ; larger)
open import CA30R.Spend using (Question ; module Solve)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (meets ; unasked)
open import CA32P.Right using (module Finish)
open import CA33D.Classes using (Reading ; reading ; read ; all-singles)
open import CA36E.Right using (module Fifths)
open import CA36F.Batch using (Plan)
open import CA36R.Client
open import CA36R.Once using (pay₄-is ; Kept ; Fits ; lacking-others ; same-four-itself)

private variable
  A : Set
  j n : Nat

-- For blocks
module For (j : Nat) where
  module F = Fifths (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
  module T = Two (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
  module E = Finish (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

private
  is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  is-below zero    b       _ = tt
  is-below (suc a) zero    ()
  is-below (suc a) (suc b) e = is-below a b e

  equal-if : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  equal-if zero    zero    _ _ = refl
  equal-if zero    (suc b) _ ()
  equal-if (suc a) zero    () _
  equal-if (suc a) (suc b) p q = cong suc (equal-if a b p q)

  itself : (u : Nat) → (u ≤ᵇ u) ≡ true
  itself zero    = refl
  itself (suc u) = itself u

------------------------------------------------------------------------
-- 1. Safe

-- What a stand says of limits and members
Says : (as : Family (Block j) n) → Limits → Stand n → Set
Says     as k settled      = meets k ≡ true
Says {j} as k (too-many f) = For.F.All-share j as f
Says     as k (lacks _ _)  = ⊤
Says     as k (lacks₄ _ _) = ⊤

module _ {j n : Nat} (how : List (Four n) → Plan n) (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) where
  private
    N = each tuples as
  open Turns how as N
  open Solve joint tuples as N using (solved)

  open For j

  record Good (s : State n) : Set where
    field
      sound  : T.Sound as (ledger s)
      sound₄ : F.Sound₄ as (answers s)
      inside : E.Inside (limits s) (size us)
      holds  : Says as (limits s) (stand s)
  open Good public

  private
    look-good : (t : Ledger n) (st : Answers n) (k : Limits) (ps : List (Question n)) → T.Sound as t → F.Sound₄ as st → E.Inside k (size us) → Good (look N t st k ps)
    look-good t st k ps s s₄ i = by (meets k) refl
      where
      l = at-least N t st
      by : (b : Bool) → meets k ≡ b → Good (look-if N t st k ps b)
      by true  e = record { sound = s ; sound₄ = s₄ ; inside = i ; holds = e }
      by false _ = record { sound = s ; sound₄ = s₄ ; inside = F.closed-inside as st s₄ t s us U k i ; holds = from (verdict N t st) (λ f fs → F.five-right as st s₄ t s f fs) }
        where
        from : (v : Verdict n) → ((f : Five n) (fs : List (Five n)) → v ≡ five-share f fs → F.All-share as f) → let s = read-into t st k ps (v , l) in Says as (limits s) (stand s)
        from v h = on (meets (closed-by v l k)) refl v h refl
          where
          k′ = closed-by v l k
          on : (c : Bool) → meets k′ ≡ c → (w : Verdict n) → ((f : Five n) (fs : List (Five n)) → w ≡ five-share f fs → F.All-share as f) → v ≡ w → Says as k′ (unless c (stand-of w))
          on true  e w                 h _ = e
          on false _ (number-is u)     h e = subst (λ w → meets (closed-by w l k) ≡ true) (sym e) (itself u)
          on false _ (five-share f fs) h _ = h f fs refl
          on false _ (lacking _ _)     h _ = tt
          on false _ (lacking₄ _ _)    h _ = tt

    pay-sound : (b : Nat) (qs : List (Question n)) (t : Ledger n) (ps : List (Question n)) → T.Sound as t → T.Sound as (fst (pay b qs t ps))
    pay-sound zero    qs       t ps s = s
    pay-sound (suc b) []       t ps s = s
    pay-sound (suc b) (q ∷ qs) t ps s = by (unasked N t q)
      where
      by : (c : Bool) → T.Sound as (fst (pay-if b q qs t ps c))
      by true  = pay-sound b qs (solved t q) (q ∷ ps) (T.solved-sound as t q s)
      by false = pay-sound (suc b) qs t ps s

    pay₄-sound : (fs : List (Four n)) (st : Answers n) → F.Sound₄ as st → F.Sound₄ as (pay₄ fs st)
    pay₄-sound fs st s = subst (F.Sound₄ as) (sym (pay₄-is how as N fs st)) (go fs)
      where
      go : (fs : List (Four n)) → F.Sound₄ as (solve-all as fs ++ st)
      go []                    = s
      go (four _ _ _ _ ∷ fs) = refl , go fs

    threes-good : (b : Nat) (s : State n) → Good s → Good (threes b s)
    threes-good zero    s                                h = h
    threes-good (suc b) (state t st k (lacks q qs) ps)  h = look-good _ st k _ (pay-sound (suc b) (q ∷ qs) t ps (sound h)) (sound₄ h) (inside h)
    threes-good (suc b) (state _ _ _ settled _)         h = h
    threes-good (suc b) (state _ _ _ (too-many _) _)    h = h
    threes-good (suc b) (state _ _ _ (lacks₄ _ _) _)    h = h

    fours-good : (b : Nat) (s : State n) → Good s → Good (fours b s)
    fours-good zero    s                                h = h
    fours-good (suc b) (state t st k (lacks₄ f fs) ps) h = look-good t _ k ps (sound h) (pay₄-sound (first (suc b) (f ∷ fs)) st (sound₄ h)) (inside h)
    fours-good (suc b) (state _ _ _ settled _)         h = h
    fours-good (suc b) (state _ _ _ (too-many _) _)    h = h
    fours-good (suc b) (state _ _ _ (lacks _ _) _)     h = h

  turns-good : (gs : List (Nat × Nat)) (s : State n) → Good s → Good (turns gs s)
  turns-good []             s h = h
  turns-good ((b , b₄) ∷ gs) s h = turns-good gs _ (fours-good b₄ (threes b s) (threes-good b s h))

  -- Never wider
  Within : State n → State n → Set
  Within s s′ = (lowest (limits s) ≤ lowest (limits s′)) × (highest (limits s′) ≤ highest (limits s))

  private
    same-limits : (s : State n) → Within s s
    same-limits s = ≤-refl (lowest (limits s)) , ≤-refl (highest (limits s))

    more-low : (a b : Nat) → a ≤ larger a b
    more-low a b = by (a ≤ᵇ b) refl
      where
      by : (c : Bool) → (a ≤ᵇ b) ≡ c → a ≤ choose c b a
      by true  e = is-below a b e
      by false _ = ≤-refl a

    look-within : (t : Ledger n) (st : Answers n) (k : Limits) (ps : List (Question n)) → T.Sound as t → F.Sound₄ as st → E.Inside k (size us) →
                  (lowest k ≤ lowest (limits (look N t st k ps))) × (highest (limits (look N t st k ps)) ≤ highest k)
    look-within t st k ps s s₄ i = by (meets k)
      where
      l = at-least N t st
      by : (b : Bool) → (lowest k ≤ lowest (limits (look-if N t st k ps b))) × (highest (limits (look-if N t st k ps b)) ≤ highest k)
      by true  = ≤-refl (lowest k) , ≤-refl (highest k)
      by false = on (verdict N t st) refl
        where
        on : (v : Verdict n) → verdict N t st ≡ v → (lowest k ≤ lowest (closed-by v l k)) × (highest (closed-by v l k) ≤ highest k)
        on (number-is u)    e = subst (λ u → (lowest k ≤ u) × (u ≤ highest k)) (F.verdict-right as st s₄ t s us U u e) i
        on (five-share _ _) _ = more-low (lowest k) l , ≤-refl (highest k)
        on (lacking _ _)    _ = more-low (lowest k) l , ≤-refl (highest k)
        on (lacking₄ _ _)   _ = more-low (lowest k) l , ≤-refl (highest k)

    threes-within : (b : Nat) (s : State n) → Good s → Within s (threes b s)
    threes-within zero    s                                h = same-limits s
    threes-within (suc b) (state t st k (lacks q qs) ps)  h = look-within _ st k _ (pay-sound (suc b) (q ∷ qs) t ps (sound h)) (sound₄ h) (inside h)
    threes-within (suc b) s@(state _ _ _ settled _)       h = same-limits s
    threes-within (suc b) s@(state _ _ _ (too-many _) _)  h = same-limits s
    threes-within (suc b) s@(state _ _ _ (lacks₄ _ _) _)  h = same-limits s

    fours-within : (b : Nat) (s : State n) → Good s → Within s (fours b s)
    fours-within zero    s                                h = same-limits s
    fours-within (suc b) (state t st k (lacks₄ f fs) ps) h = look-within t _ k ps (sound h) (pay₄-sound (first (suc b) (f ∷ fs)) st (sound₄ h)) (inside h)
    fours-within (suc b) s@(state _ _ _ settled _)       h = same-limits s
    fours-within (suc b) s@(state _ _ _ (too-many _) _)  h = same-limits s
    fours-within (suc b) s@(state _ _ _ (lacks _ _) _)   h = same-limits s

    onward : (s s′ s″ : State n) → Within s s′ → Within s′ s″ → Within s s″
    onward s s′ s″ (a , b) (c , e) = ≤-trans (lowest (limits s)) (lowest (limits s′)) (lowest (limits s″)) a c , ≤-trans (highest (limits s″)) (highest (limits s′)) (highest (limits s)) e b

  turns-within : (gs : List (Nat × Nat)) (s : State n) → Good s → Within s (turns gs s)
  turns-within []             s h = same-limits s
  turns-within ((b , b₄) ∷ gs) s h = onward s s′ (turns gs s″) (threes-within b s h) (onward s′ s″ (turns gs s″) (fours-within b₄ s′ h′) (turns-within gs s″ (fours-good b₄ s′ h′)))
    where
    s′ = threes b s
    s″ = fours b₄ s′
    h′ = threes-good b s h

  module _ (t : Ledger n) (s : T.Sound as t) (k : Limits) (i : E.Inside k (size us)) (ps : List (Question n)) (gs : List (Nat × Nat)) where
    private
      start = begin t k ps
      end   = turns gs start
      begun = look-good t [] k ps s tt i
      good  = turns-good gs start begun

    safe : E.Inside (limits end) (size us)
    safe = inside good

    settled-is : stand end ≡ settled → (lowest (limits end) ≡ size us) × (highest (limits end) ≡ size us)
    settled-is e = equal-if _ _ (fst safe) (≤-trans (size us) (highest (limits end)) (lowest (limits end)) (snd safe) m)
                 , equal-if _ _ (≤-trans (highest (limits end)) (lowest (limits end)) (size us) m (fst safe)) (snd safe)
      where
      m : highest (limits end) ≤ lowest (limits end)
      m = is-below (highest (limits end)) (lowest (limits end)) (subst (Says as (limits end)) e (holds good))

    five-right : (f : Five n) → stand end ≡ too-many f → F.All-share as f
    five-right f e = subst (Says as (limits end)) e (holds good)

    narrower-than : (lowest k ≤ lowest (limits end)) × (highest (limits end) ≤ highest k)
    narrower-than = let a , b = look-within t [] k ps s tt i ; c , e = turns-within gs start begun in
      ≤-trans (lowest k) (lowest (limits start)) (lowest (limits end)) a c , ≤-trans (highest (limits end)) (highest (limits start)) (highest k) e b

------------------------------------------------------------------------
-- 2. The groups don't matter.

module _ {j n : Nat} (how how′ : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) where
  private
    module P = Turns how as ns
    module Q = Turns how′ as ns

    same-fours : (b : Nat) (s : State n) → P.fours b s ≡ Q.fours b s
    same-fours zero    s = refl
    same-fours (suc b) (state t st k (lacks₄ f fs) ps) = cong (λ st → look ns t st k ps) (trans (pay₄-is how as ns new st) (sym (pay₄-is how′ as ns new st)))
      where new = first (suc b) (f ∷ fs)
    same-fours (suc b) (state _ _ _ settled _)      = refl
    same-fours (suc b) (state _ _ _ (too-many _) _) = refl
    same-fours (suc b) (state _ _ _ (lacks _ _) _)  = refl

    same-threes : (b : Nat) (s : State n) → P.threes b s ≡ Q.threes b s
    same-threes zero    s = refl
    same-threes (suc b) (state t st k (lacks q qs) ps) = cong (λ w → look ns (fst w) st k (snd w)) (same-pay (suc b) (q ∷ qs) t ps)
      where
      same-pay : (b : Nat) (qs : List (Question n)) (t : Ledger n) (ps : List (Question n)) → P.pay b qs t ps ≡ Q.pay b qs t ps
      same-pay zero    qs       t ps = refl
      same-pay (suc b) []       t ps = refl
      same-pay (suc b) (q ∷ qs) t ps = by (unasked ns t q)
        where
        by : (c : Bool) → P.pay-if b q qs t ps c ≡ Q.pay-if b q qs t ps c
        by true  = same-pay b qs _ (q ∷ ps)
        by false = same-pay (suc b) qs t ps
    same-threes (suc b) (state _ _ _ settled _)      = refl
    same-threes (suc b) (state _ _ _ (too-many _) _) = refl
    same-threes (suc b) (state _ _ _ (lacks₄ _ _) _) = refl

  any-groups : (gs : List (Nat × Nat)) (s : State n) → P.turns gs s ≡ Q.turns gs s
  any-groups []             s = refl
  any-groups ((b , b₄) ∷ gs) s = trans (any-groups gs (P.turn (b , b₄) s)) (cong (Q.turns gs) (trans (same-fours b₄ (P.threes b s)) (cong (Q.fours b₄) (same-threes b s))))

------------------------------------------------------------------------
-- 3. Enough for all fours

private
  all-first : (b : Nat) (xs : List A) → size xs ≤ b → first b xs ≡ xs
  all-first zero    []       _ = refl
  all-first zero    (_ ∷ _)  ()
  all-first (suc b) []       _ = refl
  all-first (suc b) (x ∷ xs) h = cong (x ∷_) (all-first b xs h)

  -- If only fours are lacking, then no pair or triple is, and no five are named.
  only-fours : (w : Nat) (fs : List (Five n)) (P R : Reading n) (S : Sum₄ n) (f : Four n) (gs : List (Four n)) → decided w fs P R S ≡ lacking₄ f gs → (Reading.missing P ≡ []) × (Reading.missing R ≡ [])
  only-fours w []      (reading _ [])      (reading _ [])      _ f gs _ = refl , refl
  only-fours w []      (reading _ (_ ∷ _)) (reading _ _)       _ f gs ()
  only-fours w []      (reading _ [])      (reading _ (_ ∷ _)) _ f gs ()
  only-fours w (_ ∷ _) _                   _                   _ f gs ()

  -- Then with all fours there is an end.
  at-an-end : Verdict n → Set
  at-an-end (number-is _)    = ⊤
  at-an-end (five-share _ _) = ⊤
  at-an-end (lacking _ _)    = ⊥
  at-an-end (lacking₄ _ _)   = ⊥

  ends : (w : Nat) (fs : List (Five n)) (P R : Reading n) (S : Sum₄ n) → Reading.missing P ≡ [] → Reading.missing R ≡ [] → others S ≡ [] → at-an-end (decided w fs P R S)
  ends w (_ ∷ _) _                   _                   _                _  _  _  = tt
  ends w []      (reading _ [])      (reading _ [])      (sum₄ _ [])      _  _  _  = tt
  ends w []      (reading _ (_ ∷ _)) _                   _                () _  _
  ends w []      (reading _ [])      (reading _ (_ ∷ _)) _                _  () _
  ends w []      (reading _ [])      (reading _ [])      (sum₄ _ (_ ∷ _)) _  _  ()

Ended : Stand n → Set
Ended settled      = ⊤
Ended (too-many _) = ⊤
Ended (lacks _ _)  = ⊥
Ended (lacks₄ _ _) = ⊥

module _ {j n : Nat} (how : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) where
  open Turns how as ns

  private
    Answered : Answers n → Four n → Set
    Answered st f = Σ Nat λ w → answer-to st f ≡ just w

    -- With the new answers before the old ones
    still-has : (fs : List (Four n)) (st : Answers n) (g : Four n) → (g ∈ fs) ⊎ Answered st g → Answered (solve-all as fs ++ st) g
    still-has []       st g (inl ())
    still-has []       st g (inr h) = h
    still-has (f ∷ fs) st g h = by (same-four g f) refl h
      where
      by : (b : Bool) → same-four g f ≡ b → (g ∈ (f ∷ fs)) ⊎ Answered st g → Σ Nat λ w → choose b (just (tuples (together as f))) (answer-to (solve-all as fs ++ st) g) ≡ just w
      by true  _ _             = _ , refl
      by false e (inl (inl i)) = ⊥-elim (no (trans (sym (same-four-itself g)) (subst (λ f → same-four g f ≡ false) i e)))
        where
        no : true ≡ false → ⊥
        no ()
      by false _ (inl (inr p)) = still-has fs st g (inl p)
      by false _ (inr a)       = still-has fs st g (inr a)

    others-or : (t : Ledger n) (st : Answers n) (fs : List (Four n)) (g : Four n) → g ∈ fs → (g ∈ others (add-up ns t st fs)) ⊎ Answered st g
    others-or t st (f ∷ fs) g = by (answer-to st f) refl
      where
      by : (a : Maybe Nat) → answer-to st f ≡ a → g ∈ (f ∷ fs) → (g ∈ others (one-more ns t st f (add-up ns t st fs) a)) ⊎ Answered st g
      by (just w) e (inl i) = inr (w , subst (λ f → answer-to st f ≡ just w) i e)
      by (just w) _ (inr p) = others-or t st fs g p
      by nothing  _ (inl i) = inl (inl i)
      by nothing  _ (inr p) = on (others-or t st fs g p)
        where
        on : _ → (g ∈ (f ∷ others (add-up ns t st fs))) ⊎ Answered st g
        on (inl q) = inl (inr q)
        on (inr a) = inr a

    none-lacking : (t : Ledger n) (st : Answers n) (fs : List (Four n)) → ((g : Four n) → g ∈ fs → Answered st g) → others (add-up ns t st fs) ≡ []
    none-lacking t st []       h = refl
    none-lacking t st (f ∷ fs) h = by (answer-to st f) (h f (inl refl))
      where
      by : (a : Maybe Nat) → (Σ Nat λ w → a ≡ just w) → others (one-more ns t st f (add-up ns t st fs) a) ≡ []
      by (just _) _        = none-lacking t st fs (λ g p → h g (inr p))
      by nothing  (_ , ())

  fours-end : (b : Nat) (s : State n) → Fits how as ns s → (f : Four n) (fs : List (Four n)) → stand s ≡ lacks₄ f fs → size (f ∷ fs) ≤ b → Ended (stand (fours b s))
  fours-end zero    s                                h f fs _ ()
  fours-end (suc b) (state _ _ _ settled _)         h f fs () _
  fours-end (suc b) (state _ _ _ (too-many _) _)    h f fs () _
  fours-end (suc b) (state _ _ _ (lacks _ _) _)     h f fs () _
  fours-end (suc b) (state t st k (lacks₄ f fs) ps) h f′ fs′ e m = subst (λ st → Ended (stand (look ns t st k ps))) (sym (trans (pay₄-is how as ns new st) (cong (λ xs → solve-all as xs ++ st) whole))) (by (meets k))
    where
    new = first (suc b) (f ∷ fs)
    whole : new ≡ f ∷ fs
    whole = all-first (suc b) (f ∷ fs) (subst (λ x → size (all-of x) ≤ suc b) (sym e) m)
      where
      all-of : Stand n → List (Four n)
      all-of (lacks₄ g gs) = g ∷ gs
      all-of _             = []
    st′ = solve-all as (f ∷ fs) ++ st
    G   = all-groups t
    C   = uncovered-in ns t G
    old = snd h f fs refl
    PR  = only-fours _ _ (read ns t (pairs-in G)) (read ns t (triples-in G)) (add-up ns t st C) f fs old
    none : others (add-up ns t st′ C) ≡ []
    none = none-lacking t st′ C λ g p → still-has (f ∷ fs) st g (subst (λ xs → (g ∈ xs) ⊎ Answered st g) (lacking-others ns t st f fs old) (others-or t st C g p))
    end : at-an-end (verdict ns t st′)
    end = ends _ _ (read ns t (pairs-in G)) (read ns t (triples-in G)) (add-up ns t st′ C) (fst PR) (snd PR) none
    by : (c : Bool) → Ended (stand (look-if ns t st′ k ps c))
    by true  = tt
    by false = on (verdict ns t st′) (at-least ns t st′) end
      where
      on : (v : Verdict n) (l : Nat) → at-an-end v → Ended (stand (read-into t st′ k ps (v , l)))
      on v l = its (meets (closed-by v l k)) v
        where
        its : (c : Bool) (v : Verdict n) → at-an-end v → Ended (unless c (stand-of v))
        its true  _                _ = tt
        its false (number-is _)    _ = tt
        its false (five-share _ _) _ = tt
        its false (lacking _ _)    ()
        its false (lacking₄ _ _)   ()
