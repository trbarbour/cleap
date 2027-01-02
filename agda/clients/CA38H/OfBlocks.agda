{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, the direct count with a view of empty pairs and triples, for CA27F's blocks, and its theorems for every family and every right view.
--   `counting V gs l h as`: turns with two credits each, for solves and for known answers, from limits l and h.
--   The limits are safe (`around`) and right at the end (`counted-right`, `one-turn`). What was paid and what was known are together exactly what CA37G
-- pays for the same work (`as-before`). So each known answer that is used saves one solve, and never another one.
module CA38H.OfBlocks where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (+-zero ; +-suc ; +-comm ; +-assoc ; ≤-refl ; ≤-trans ; ≤-more ; ≤-same)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown-lists ; shown ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples ; power-of)
open import CA29D.Forest using (Family)
open import CA29D.OfBlocks using (Some)
open import CA30R.Ledger using (larger)
open import CA35F.Solved using (Solved ; free ; solve-block)
import CA37G.OfBlocks as Before
open import CA37G.OfBlocks using (shows? ; shows-is ; laws ; as-shown)
import CA37G.Packed as Packed
open import CA37G.Packed using (meet-blocks ; counted ; members)
open import CA37G.Right
open import CA37G.Turns using (Finished ; need ; next-need)
open import CA38G.Labels
open import CA38G.Meaning
open import CA38G.OfBlocks
open import CA38G.Turns using (go-in-parts)
open import CA38H.Landed
open import CA38H.Skip
open import CA38H.View using (View ; apart)
open import CA38H.ViewRight using () renaming (module Right to Views)

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. What runs

module _ {j : Nat} where
  known-in : {n : Nat} → View n → Block j × Tag → Block j × Tag → Bool
  known-in V (_ , p) (_ , q) = apart V p q

  module Run {n : Nat} (V : View n) = Skip (tagged-meet {j}) (known-in {n} V)

  started : (V : View n) → (low high : Nat) → Family (Block j) n → Run.Skipping V
  started V l h as = record { count = T.begin l h (named as) ; skipped = 0 }

  counting : (V : View n) → List (Nat × Nat) → (low high : Nat) → Family (Block j) n → Run.Skipping V
  counting V gs l h as = Run.turns-skipping V gs (started V l h as)

------------------------------------------------------------------------
-- 2. The laws once more, now with the own block of a member in its choice

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (Some as) us) where
  private
    module M = Meaning (shown-by as)
    L = laws us (fst U)
    χ = M.χ-tagged us shows? meet-blocks L

    Kept : T.Member → Set
    Kept m = M.Right-choice us shows? meet-blocks L m × (at (own-of m) (set-of m) ≡ true)

    laws-kept : Laws us χ tagged-meet Kept
    laws-kept = record
      { number          = λ m (g , _) → Laws.number old m g
      ; nothing-in-both = λ a b (ga , _) (gb , _) e → Laws.nothing-in-both old a b ga gb e
      ; in-both         = λ a b c (ga , _) (gb , ob) e → let S = Laws.in-both old a b c ga gb e in
                            (fst S , trans (cong (λ t → at (own t) (made t)) (tag-is-joined a b c e)) (trans (at-both (own-of b) (set-of a) (set-of b)) (or-right (at (own-of b) (set-of a)) ob))) , snd S }
      where
      old = M.laws-tagged us shows? meet-blocks L
      or-right : (p : Bool) {q : Bool} → q ≡ true → (p || q) ≡ true
      or-right true  e = refl
      or-right false e = e

  module H = Theorems us χ tagged-meet laws-kept

  private
    just-same : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
    just-same {x = x} e = cong (λ { (just z) → z ; nothing → x }) e

    -- Two blocks that share nothing: the solver says so.
    solver-says : (a b : Block j) → ((v : Val j) → Shows a v → Shows b v → ⊥) → meet-blocks a b ≡ nothing
    solver-says a b h = by (meet-blocks a b) refl
      where
      none : (vs : List (Val j)) → ((v : Val j) → v ∈ vs → ⊥) → size vs ≡ 0
      none []       h = refl
      none (v ∷ vs) h = ⊥-elim (h v (inl refl))
      no-tuple : tuples (joint a b) ≡ 0
      no-tuple = trans (sym (tuples-right (joint a b) (shown (joint a b)) (shown-lists (joint a b))))
        (none (shown (joint a b)) λ v i → let p , q = fst (joint-exact a b v) (fst (snd (shown-lists (joint a b)) v) i) in h v p q)
      first : (p : Nat) {q : Nat} → p + q ≡ 0 → p ≡ 0
      first zero    e = refl
      first (suc _) ()
      never : (k : Nat) → power-of k ≡ 0 → ⊥
      never zero    ()
      never (suc k) e = never k (first (power-of k) e)
      -- What a solver finds has a tuple.
      positive : (r : Maybe (Solved j)) (c : Block j × Nat) → counted r ≡ just c → snd c ≡ 0 → ⊥
      positive nothing  c ()
      positive (just S) c e z = never (free S) (trans (cong snd (just-same e)) z)
      by : (r : Maybe (Block j × Nat)) → meet-blocks a b ≡ r → meet-blocks a b ≡ nothing
      by nothing  e = e
      by (just c) e = ⊥-elim (positive (solve-block (joint a b)) c e (trans (snd (as-shown (joint a b) c e)) no-tuple))

  module _ (V : View n) (V-true : Views.True (shown-by as) V) where
    open Skip (tagged-meet {j}) (known-in V)
    open Landed (tagged-meet {j}) (known-in V)

    private
      whole = H.union (named as)
      W₀ = T.next 0 (named as)

    ----------------------------------------------------------------------
    -- 3. A known answer is what the solve would say.

      known-is-nothing : (a m : T.Member) → Kept a → Kept m → known-in V (fst a) (fst m) ≡ true → tagged-meet (fst a) (fst m) ≡ nothing
      known-is-nothing ((x , p) , _) ((y , q) , _) ((_ , ca) , oa) ((_ , cm) , om) k = cong (with-tag (join-tags p q)) (solver-says x y λ v s r →
        Views.apart-right (shown-by as) V V-true p q oa om k v
          (M.all-show-means (made p) v (trans (sym (ca v)) (snd (shows-is x v) s)))
          (M.all-show-means (made q) v (trans (sym (cm v)) (snd (shows-is y v) r))))

    known-step : (W : T.Open) (u : Nat) → H.Holds-open W u → known-next W ≡ true → T.step W ≡ T.solved-one 1 (drop W)
    known-step (T.meeting s a m ms d rest) u ((ga , ((gm , _) , _)) , _) k = cong (T.after-meet s a ms d rest) (known-is-nothing a m ga gm k)
    known-step (T.within s a W rest)       u (_ , (_ , h))               k = trans (step-within s a W rest) (cong (λ r → wrapped s a r rest) (known-step W _ h k))

    private
      Fine : T.Work → Set
      Fine W = H.Holds W whole

      fine-on : (W : T.Open) → Fine (T.still W) → Fine (after-step W)
      fine-on W h = subst Fine (same (T.step W)) (H.step-holds W whole h)
        where
        same : (r : T.Solved-one) → H.left-over r ≡ left r
        same (T.solved-one _ V) = refl

    open Sure Fine fine-on (λ W h → known-step W whole h)

    ----------------------------------------------------------------------
    -- 4. After any turns

    record Where (l h : Nat) (S : Skipping) : Set where
      field
        credit : Nat
        like   : T.go credit W₀ l h 0 0 ≡ T.look (T.work (count S)) l h (T.paid (count S) + skipped S) (T.empty (count S) + skipped S)
        sound  : H.Sound whole (count S) × H.Seen whole (count S)
    open Where public

    private
      turned : {l h : Nat} (g q : Nat) (S : Skipping) → Where l h S → Where l h (turn-skipping g q S)
      turned {l} {h} g q (skipping C z) w = by (T.high C ≤ᵇ T.low C)
        where
        R = walk g q (T.work C) (T.paid C) (T.empty C) z
        K = as-landed g q (T.work C) (T.paid C) (T.empty C) z (H.holds (fst (sound w)))
        by : (b : Bool) → Where l h (choose b (skipping C z) (seen (T.low C) (T.high C) R))
        by true  = w
        by false = record
          { credit = credit w + Like-landed.credit K
          ; like   = trans (go-in-parts tagged-meet (credit w) (Like-landed.credit K) W₀ l h 0 0)
              (trans (cong (λ G → T.go (Like-landed.credit K) (T.work G) l h (T.paid G) (T.empty G)) (like w)) (Like-landed.same-as K l h))
          ; sound  = H.look-sound (left-work R) whole (T.low C) (T.high C) (solves R) (empties R) (Like-landed.fine K) (H.below (fst (sound w))) (H.above (fst (sound w))) }

      turned-all : {l h : Nat} (gs : List (Nat × Nat)) (S : Skipping) → Where l h S → Where l h (turns-skipping gs S)
      turned-all []             S w = w
      turned-all ((g , q) ∷ gs) S w = turned-all gs (turn-skipping g q S) (turned g q S w)

      all-kept : H.Each (named as)
      all-kept = along (named as) (λ x i → snd (named-single as x i)) (named-fits as us U)
        where
        along : (ms : List T.Member) → ((x : T.Member) → x ∈ ms → tag-of x ≡ single (own-of x)) → M.Each-tagged us shows? meet-blocks L ms → H.Each ms
        along []       h e        = tt
        along (m ∷ ms) h (e , es) = (e , trans (cong (λ t → at (own-of m) (made t)) (h m (inl refl))) (at-only (own-of m))) , along ms (λ x i → h x (inr i)) es

      -- The members show as many tuples with their tags as without.
      whole-is : whole ≡ size us
      whole-is = trans (Counting.count-same us χ _ _ (same-any (named as))) (trans (cong (λ ms → Counting.count us (shows? {j}) (B.any ms)) (named-bare as)) (union-is as us U))
        where
        module B = Theorems us shows? meet-blocks L
        same-any : (ms : List T.Member) (v : Val j) → H.any ms v ≡ B.any (bares ms) v
        same-any []       v = refl
        same-any (m ∷ ms) v = cong (or (shows? (fst (bare m)) v)) (same-any ms v)

    module _ (l h : Nat) (below : l ≤ size us) (above : size us ≤ h) where
      private
        at-first : Where l h (started V l h as)
        at-first = record { credit = 0 ; like = refl ; sound = H.begin-sound l h (named as) all-kept (subst (l ≤_) (sym whole-is) below) (subst (_≤ h) (sym whole-is) above) }

        after : (gs : List (Nat × Nat)) → Where l h (counting V gs l h as)
        after gs = turned-all gs (started V l h as) at-first

      -- The length of the union is between the limits.
      around : (gs : List (Nat × Nat)) → (T.low (count (counting V gs l h as)) ≤ size us) × (size us ≤ T.high (count (counting V gs l h as)))
      around gs = subst (T.low (count (counting V gs l h as)) ≤_) whole-is (H.below (fst (sound (after gs)))) , subst (_≤ T.high (count (counting V gs l h as))) whole-is (H.above (fst (sound (after gs))))

      -- If the work is done, both are the length.
      counted-right : (gs : List (Nat × Nat)) (s : Nat) → T.work (count (counting V gs l h as)) ≡ T.done s →
                      (T.low (count (counting V gs l h as)) ≡ size us) × (T.high (count (counting V gs l h as)) ≡ size us)
      counted-right gs s e = let a , b = snd (sound (after gs)) s e in trans a whole-is , trans b whole-is

      -- One turn is enough, if each credit is enough for all choices of two blocks or more.
      one-turn : (g q : Nat) → T.choices {j} (size (named as)) ≤ g → T.choices {j} (size (named as)) ≤ q →
                 (T.low (count (counting V ((g , q) ∷ []) l h as)) ≡ size us) × (T.high (count (counting V ((g , q) ∷ []) l h as)) ≡ size us)
      one-turn g q a b = by (T.high C ≤ᵇ T.low C) (tested (T.high C) (T.low C)) refl
        where
        C = T.begin l h (named as)
        R = walk g q W₀ 0 0 0
        Ends : Skipping → Set
        Ends S = (T.low (count S) ≡ size us) × (T.high (count S) ≡ size us)
        between : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
        between zero    zero    _ _ = refl
        between zero    (suc b) _ ()
        between (suc a) zero    () _
        between (suc a) (suc b) p q = cong suc (between a b p q)
        need-less : (k : Nat) → T.choices {j} (size (named as)) ≤ k → need tagged-meet W₀ ≤ k
        need-less k = ≤-trans (need tagged-meet W₀) (T.choices {j} (size (named as))) k (next-need tagged-meet 0 (named as))
        by : (c : Bool) → Means (T.high C) (T.low C) c → (T.high C ≤ᵇ T.low C) ≡ c → Ends (choose c (started V l h as) (seen (T.low C) (T.high C) R))
        by true  m e = between (T.low C) (size us) (fst A) (≤-trans (size us) (T.high C) (T.low C) (snd A) m) , between (T.high C) (size us) (≤-trans (T.high C) (T.low C) (size us) m (fst A)) (snd A)
          where A = around []
        by false m e = finished (left-work R) refl (enough-of-both g q W₀ 0 0 0 (need-less g a) (need-less q b))
          where
          turn-is : counting V ((g , q) ∷ []) l h as ≡ seen (T.low C) (T.high C) R
          turn-is = cong (λ c → choose c (started V l h as) (seen (T.low C) (T.high C) R)) e
          finished : (W : T.Work) → left-work R ≡ W → Finished tagged-meet W → Ends (seen (T.low C) (T.high C) R)
          finished (T.done s)  p f = subst Ends turn-is (counted-right ((g , q) ∷ []) s (trans (cong (λ S → T.work (count S)) turn-is) p))
          finished (T.still W) p ()

      --------------------------------------------------------------------
      -- 5. Beside the landed count

      -- With some credit the landed program leaves the same work, and has paid for the solves and for each known answer that was used, which are empty there.
      landed-go : Nat → P.State
      landed-go c = P.go c (P.next 0 (members as)) l h 0 0

      record As-before (S : Skipping) : Set where
        field
          same-credit : Nat
          same-work   : P.work (landed-go same-credit) ≡ bare-work (T.work (count S))
          same-paid   : P.paid (landed-go same-credit) ≡ T.paid (count S) + skipped S
          same-empty  : P.empty (landed-go same-credit) ≡ T.empty (count S) + skipped S
      open As-before public

      as-before : (gs : List (Nat × Nat)) → As-before (counting V gs l h as)
      as-before gs = record { same-credit = credit w ; same-work = cong P.work landed ; same-paid = cong P.paid landed ; same-empty = cong P.empty landed }
        where
        w = after gs
        S = counting V gs l h as
        landed : landed-go (credit w) ≡ bare-state (T.look (T.work (count S)) l h (T.paid (count S) + skipped S) (T.empty (count S) + skipped S))
        landed = trans (cong (λ W → P.go (credit w) W l h 0 0) (sym (trans (bare-next 0 (named as)) (cong (P.next 0) (named-bare as)))))
          (trans (sym (bare-go (credit w) W₀ l h 0 0)) (cong bare-state (like w)))
