{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24O, what holds of a text opened with a credit, for every client of Saved.Opening,
-- query, text, policy for the first limit, store, credit and list of events.
--
--   `accounts`, `never-more`   all replays, abandoned ones included, and the credit left are
--                  the credit given;
--   `agrees`       if the credit covers what Saved's own search replays for these events
--                  (`needed`), the same is shown, and the same text can be stored after them;
--   `one-replay`   without a move that is at most the number;
--   `goes-on`      so the text of a search, opened with enough credit, shows what that search
--                  itself would have shown;
--   `no-pages`     a number that the search doesn't have never shows a page, with any credit;
--   `text-first`   a text is refused with the same reason as without a credit, and before any
--                  search; and an opened one is never such a refusal.
module CA24O.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11J.Rounds using (Request; by-rounds; more)
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in; state-in)
open import CA11J.RoundsStoresCertified using (state-alike; more-alike)
open import CA19J.Runs
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (ReplyIn; reply-in; uncounted-in; answers-in; left-in; transitions-in; more-counted-in)
open import CA21A.Exact using (same-reply-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
import CA22M.Client as M
import CA22M.Exact as E
open import CA23D.Limited
open import CA23D.Within using (At; at-start; alike-at; within-all; over-at; not-over-at; request-at; call-at; left-after; client-of; cost-of; shown-of; credit-of; after-all; charged; Good; good-begun; begins-cut)
import CA23D.Within as W
open import Saved.Header using (First; Refusal; save; within)
import Saved.Header as H
import Saved.Opening as S
import Saved.OpeningRight as SR
open S using (Queries; owner-of; _with-first_)
open import CA24O.Opening

private variable
  A B : Set

------------------------------------------------------------------------
-- Numbers

private
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  below : (a b : Nat) → (a < b) ≡ true → a ≤ b
  below zero    b       e = tt
  below (suc a) (suc b) e = below a b e

  above : (a b : Nat) → (a < b) ≡ false → b ≤ a
  above a       zero    e = tt
  above (suc a) (suc b) e = above a b e

  smaller-most : (a b : Nat) → (smaller a b ≤ a) × (smaller a b ≤ b)
  smaller-most a b with a < b in e
  ... | true  = ≤-refl a , below a b e
  ... | false = above a b e , ≤-refl b

  smaller-least : (c a b : Nat) → c ≤ a → c ≤ b → c ≤ smaller a b
  smaller-least c a b p q with a < b
  ... | true  = p
  ... | false = q

  off-left : (d a b : Nat) → d + a ≤ d + b → a ≤ b
  off-left zero    a b p = p
  off-left (suc d) a b p = off-left d a b p

  up-to : (a n : Nat) → a ≤ a + n
  up-to a n = subst (_≤ a + n) (+-zero a) (≤-both a a 0 n (≤-refl a) tt)

  and-rest : (u R : Nat) → u ≤ R → u + (R - u) ≡ R
  and-rest zero    R       p = refl
  and-rest (suc u) (suc R) p = cong suc (and-rest u R p)

  -- What is left of the credit covers the rest.
  rest-covered : (u m C : Nat) → u + m ≤ C → m ≤ C - u
  rest-covered zero    m C       p = p
  rest-covered (suc u) m (suc C) p = rest-covered u m C p

shown-ofᴹ : M.Step A → M.Shown A
shown-ofᴹ (o M.then _) = o

mapped : (A → B) → List A → List B
mapped f []       = []
mapped f (x ∷ xs) = f x ∷ mapped f xs

------------------------------------------------------------------------
-- The two clients side by side

-- The same without a word on the credit.
plain : Shown A → M.Shown A
plain (answered vs T st) = M.answered vs T st
plain there              = M.there
plain (suspended m)      = M.missing m
plain (out-of-credit m)  = M.missing m
plain no-such-number     = M.no-such-number

plain-event : Event → M.Event
plain-event (work w)    = M.allow w
plain-event (page r)    = M.page r
plain-event (move-to h) = M.move-to h

plain-all : List Event → List M.Event
plain-all = mapped plain-event

shown-by : List (Shown A × Nat) → List (M.Shown A)
shown-by = mapped (λ o → plain (fst o))

module _ {S : Set} (build : S → Tree A) (first : Nat) (s : S) where

  private
    t   = build s
    N   = all-of-it first t
    go  = step build first s
    goᴹ = M.step build first s

    Here : (h : Keeping) → Nat → SessionIn h A → Set
    Here h = At first t h

  -- The transitions that CA22M's client makes for its checks, abandoned ones included.
  replays : M.Event → M.Client A → Nat
  replays (M.allow w) (M.checking h T r x) = transitions-in (more-counted-in h (M.whole (smaller w (suc r))) x)
  replays _           _                    = 0

  needed : List M.Event → M.Client A → Nat
  needed []       c = 0
  needed (e ∷ es) c = replays e c + needed es (E.client-of (goᴹ e c))

  -- Both at the same place, perhaps on sessions that were cut into calls differently.
  Together : M.Client A → Client A → Set
  Together (M.checking h T r x) (client T′ _ (replaying h′ r′ x′)) = (T ≡ T′) × ((r ≡ r′) × Σ Nat λ d → (d + suc r ≡ T) × (Here h d x × Here h′ d x′))
  Together (M.ready h T x)      (client T′ _ (ready h′ x′))        = (T ≡ T′) × (Here h T x × Here h′ T x′)
  Together M.refused            (client _ _ refused)               = ⊤
  Together _                    _                                  = ⊥

  private
    same-state : {h h′ : Keeping} {d : Nat} {x : SessionIn h A} {x′ : SessionIn h′ A} → Here h d x → Here h′ d x′ → state-in h x ≡ state-in h′ x′
    same-state {h} {h′} {d} {x} {x′} a a′ = trans (state-alike h x (left-after first t d) (alike-at first t a)) (sym (state-alike h′ x′ (left-after first t d) (alike-at first t a′)))

    verdicts : (c : M.Client A) (T C : Nat) (z : Standing A) → Together c (client T C z) → plain (verdict C z) ≡ M.verdict c
    verdicts (M.checking h _ r x) T zero    (replaying _ r′ _) (e , (refl , _)) = refl
    verdicts (M.checking h _ r x) T (suc C) (replaying _ r′ _) (e , (refl , _)) = refl
    verdicts (M.ready h _ x)      T C       (ready _ _)        _ = refl
    verdicts M.refused            T C       refused            _ = refl

    -- One step of each.
    record Alongside (m : M.Step A) (m′ : Step A) (C n : Nat) : Set where
      constructor alongside
      field
        shows-same : plain (shown-of m′) ≡ shown-ofᴹ m
        pays       : cost-of m′ ≡ n
        leaves     : credit-of (client-of m′) ≡ C - n
        remains    : Together (E.client-of m) (client-of m′)

    settled-together : {h h′ : Keeping} {d : Nat} {x : SessionIn h A} {x′ : SessionIn h′ A} (T C R u : Nat) → u ≤ R → d + R ≡ T → Here h (d + u) x → Here h′ (d + u) x′
                     → Together (M.settled h T (R - u) x) (client T C (settled h′ (R - u) x′))
    settled-together {h} {h′} {d} {x} {x′} T C R u p e a a′ = by (R - u) (and-rest u R p)
      where
      by : (q : Nat) → u + q ≡ R → Together (M.settled h T q x) (client T C (settled h′ q x′))
      by zero    i = refl , (subst (λ d → Here h d x) all a , subst (λ d → Here h′ d x′) all a′)
        where
        all : d + u ≡ T
        all = trans (cong (d +_) (trans (sym (+-zero u)) i)) e
      by (suc q) i with state-in h x in o | state-in h′ x′ in o′
      ... | cut       | cut       = refl , (refl , (d + u , (trans (assoc d u (suc q)) (trans (cong (d +_) i) e) , (a , a′))))
      ... | exhausted | exhausted = tt
      ... | cut       | exhausted = ⊥-elim (apart (trans (sym o) (trans (same-state a a′) o′)))
        where
        apart : cut ≡ exhausted → ⊥
        apart ()
      ... | exhausted | cut       = ⊥-elim (apart (trans (sym o) (trans (same-state a a′) o′)))
        where
        apart : exhausted ≡ cut → ⊥
        apart ()

    -- If the credit covers what the call without a limit makes, the limited one makes as many.
    same-number : {h h′ : Keeping} {d : Nat} {x : SessionIn h A} {x′ : SessionIn h′ A} (w C R : Nat) → Here h d x → Here h′ d x′
                → let u = transitions-in (more-counted-in h (M.whole (smaller w R)) x) in u ≤ C
                → (transitions-in (more-counted-in h′ (whole (granted w C R)) x′) ≡ u) × (u ≤ R)
    same-number {h} {h′} {d} {x} {x′} w C R a a′ p = ≤-antisym u′ u (no-more (snd one)) (no-fewer (snd other)) , ≤-trans u m R (fst one) (snd (smaller-most w R))
      where
      m = smaller w R
      g = granted w C R
      u = transitions-in (more-counted-in h (whole m) x)
      u′ = transitions-in (more-counted-in h′ (whole g) x′)
      one = call-at first t m a
      other = call-at first t g a′
      g≤m : g ≤ m
      g≤m = smaller-least g w R (fst (smaller-most w (smaller C R))) (≤-trans g (smaller C R) R (snd (smaller-most w (smaller C R))) (snd (smaller-most C R)))
      u≤g : u ≤ g
      u≤g = smaller-least u w (smaller C R) (≤-trans u m w (fst one) (fst (smaller-most w R))) (smaller-least u C R p (≤-trans u m R (fst one) (snd (smaller-most w R))))
      no-more : (u ≡ m) ⊎ (d + u ≡ N) → u′ ≤ u
      no-more (inl e) = subst (u′ ≤_) (sym e) (≤-trans u′ g m (fst other) g≤m)
      no-more (inr e) = off-left d u′ u (subst (d + u′ ≤_) (sym e) (within-all first t (snd (request-at first t (whole g) a′))))
      no-fewer : (u′ ≡ g) ⊎ (d + u′ ≡ N) → u ≤ u′
      no-fewer (inl e) = subst (u ≤_) (sym e) u≤g
      no-fewer (inr e) = off-left d u u′ (subst (d + u ≤_) (sym e) (within-all first t (snd (request-at first t (whole m) a))))

    page-is : {h : Keeping} {T : Nat} {x : SessionIn h A} (r : Request) → Here h T x → answers-in (more-counted-in h r x) ≡ fst (more r (left-after first t T))
    page-is {h} {T} {x} r a = trans (firsts (more-counted-in h r x)) (trans (cong fst (same-reply-in h r x)) (fst (more-alike h r x (left-after first t T) (alike-at first t a))))
      where
      firsts : (m : ReplyIn h A) → answers-in m ≡ fst (uncounted-in m)
      firsts (reply-in _ _ _) = refl

    begun-together : (h : Keeping) (T C : Nat) → Together (M.from-number build first s h T) (begun build first s h T C)
    begun-together h zero    C = refl , (at-start first t h , at-start first t h)
    begun-together h (suc r) C = refl , (refl , (0 , (refl , (at-start first t h , at-start first t h))))

    stays : (c : M.Client A) (c′ : Client A) → Together c c′ → Alongside (M.seen c) (told 0 c′) (credit-of c′) 0
    stays c (client T C z) f = alongside (verdicts c T C z f) refl refl f

    alongside-step : (e : Event) (c : M.Client A) (c′ : Client A) → Together c c′ → replays (plain-event e) c ≤ credit-of c′
                   → Alongside (goᴹ (plain-event e) c) (go e c′) (credit-of c′) (replays (plain-event e) c)
    alongside-step (work w) (M.checking h T r x) (client .T C (replaying h′ .r x′)) (refl , (refl , (d , (e , (a , a′))))) p =
      by (more-counted-in h (M.whole (smaller w R)) x) (more-counted-in h′ (whole (granted w C R)) x′) refl (fst same) (snd (request-at first t (whole (smaller w R)) a))
         (subst (λ u → Here h′ (d + u) (left-in (more-counted-in h′ (whole (granted w C R)) x′))) (fst same) (snd (request-at first t (whole (granted w C R)) a′)))
      where
      R = suc r
      u = transitions-in (more-counted-in h (M.whole (smaller w R)) x)
      same = same-number w C R a a′ p
      by : (m : ReplyIn h A) (m′ : ReplyIn h′ A) → transitions-in m ≡ u → transitions-in m′ ≡ u → Here h (d + u) (left-in m) → Here h′ (d + u) (left-in m′)
         → Alongside (M.seen (M.called h T R m)) (worked h′ T C R m′) C u
      by (reply-in _ y .u) (reply-in _ y′ .u) refl refl b b′ = alongside (verdicts (M.settled h T (R - u) y) T (C - u) (settled h′ (R - u) y′) both-on) refl refl both-on
        where
        both-on : Together (M.settled h T (R - u) y) (client T (C - u) (settled h′ (R - u) y′))
        both-on = settled-together T (C - u) R u (snd same) e b b′
    alongside-step (work w)    c@(M.ready _ _ _)      c′@(client _ _ (ready _ _))       f p = stays c c′ f
    alongside-step (work w)    c@M.refused            c′@(client _ _ refused)           f p = stays c c′ f
    alongside-step (page r)    c@(M.checking _ _ _ _) c′@(client _ _ (replaying _ _ _)) f p = stays c c′ f
    alongside-step (page r) (M.ready h T x) (client .T C (ready h′ x′)) (refl , (a , a′)) p =
      by (more-counted-in h r x) (more-counted-in h′ r x′) (page-is r a) (page-is r a′) (fst (request-at first t r a)) (fst (request-at first t r a′)) (snd (request-at first t r a)) (snd (request-at first t r a′))
      where
      by : {vs : List A} {n : Nat} (m : ReplyIn h A) (m′ : ReplyIn h′ A) → answers-in m ≡ vs → answers-in m′ ≡ vs → transitions-in m ≡ n → transitions-in m′ ≡ n
         → Here h (T + transitions-in m) (left-in m) → Here h′ (T + transitions-in m′) (left-in m′) → Alongside (M.turned h T m) (turned h′ T C m′) C 0
      by (reply-in vs y n) (reply-in .vs y′ .n) refl refl refl refl b b′ = alongside (cong (M.answered vs (T + n)) (sym (same-state b b′))) refl refl (refl , (b , b′))
    alongside-step (page r)    c@M.refused            c′@(client _ _ refused)           f p = stays c c′ f
    alongside-step (move-to k) c@(M.checking _ T _ _) (client .T C (replaying _ _ _)) (refl , _) p = stays (M.from-number build first s k T) (begun build first s k T C) (begun-together k T C)
    alongside-step (move-to k) c@(M.ready _ T _)      (client .T C (ready _ _))       (refl , _) p = stays (M.from-number build first s k T) (begun build first s k T C) (begun-together k T C)
    alongside-step (move-to k) c@M.refused            c′@(client _ _ refused)           f p = stays c c′ f

    show-is : (es : List Event) (m : Step A) → show-then build first s es m ≡ (shown-of m , cost-of m) ∷ show-all build first s es (client-of m)
    show-is es (_ costing _ then _) = refl
    show-isᴹ : (es : List M.Event) (m : M.Step A) → M.show-then build first s es m ≡ shown-ofᴹ m ∷ M.show-all build first s es (E.client-of m)
    show-isᴹ es (_ M.then _) = refl

  -- With enough credit both show the same, and are at the same place afterwards.
  same-shown : (es : List Event) (c : M.Client A) (c′ : Client A) → Together c c′ → needed (plain-all es) c ≤ credit-of c′
             → (shown-by (show-all build first s es c′) ≡ M.show-all build first s (plain-all es) c)
             × (Together (E.after-all build first s (plain-all es) c) (after-all build first s es c′)
             × (charged build first s es c′ ≡ needed (plain-all es) c))
  same-shown []       c c′ f p = refl , (f , refl)
  same-shown (e ∷ es) c c′ f p =
    let n = replays (plain-event e) c
        m = needed (plain-all es) (E.client-of (goᴹ (plain-event e) c))
        alongside i j k l = alongside-step e c c′ f (≤-trans n (n + m) (credit-of c′) (up-to n m) p)
        o , (g , q) = same-shown es (E.client-of (goᴹ (plain-event e) c)) (client-of (go e c′)) l (subst (m ≤_) (sym k) (rest-covered n m (credit-of c′) p))
    in trans (cong shown-by (show-is es (go e c′))) (trans (heads i o) (sym (show-isᴹ (plain-all es) (goᴹ (plain-event e) c)))) , (g , sums j q)
    where
    heads : {a b : M.Shown A} {as bs : List (M.Shown A)} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
    heads refl refl = refl
    sums : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
    sums refl refl = refl

  begun-right : (h : Keeping) (T C : Nat) → Together (M.from-number build first s h T) (begun build first s h T C)
  begun-right = begun-together

  funds : (h : Keeping) (T C : Nat) → with-credit C (M.from-number build first s h T) ≡ begun build first s h T C
  funds h zero    C = refl
  funds h (suc r) C = refl

  ----------------------------------------------------------------------
  -- How much is needed

  NoMove : List Event → Set
  NoMove []               = ⊤
  NoMove (move-to _ ∷ es) = ⊥
  NoMove (_ ∷ es)         = NoMove es

  private
    still-missing : M.Client A → Nat
    still-missing (M.checking _ _ r _) = suc r
    still-missing _                    = 0

    Placed : M.Client A → Set
    Placed (M.checking h _ _ x) = Σ Nat λ d → Here h d x
    Placed _                    = ⊤

    settled-less : (h : Keeping) (T q d : Nat) (x : SessionIn h A) → Here h d x → (still-missing (M.settled h T q x) ≤ q) × Placed (M.settled h T q x)
    settled-less h T zero    d x a = tt , tt
    settled-less h T (suc q) d x a with state-in h x
    ... | cut       = ≤-refl q , (d , a)
    ... | exhausted = tt , tt

    at-most-missing : (es : List Event) (c : M.Client A) → Placed c → NoMove es → needed (plain-all es) c ≤ still-missing c
    at-most-missing []            c g n = tt
    at-most-missing (work w ∷ es) (M.checking h T r x) (d , a) n = by (more-counted-in h (M.whole (smaller w R)) x) refl (snd (request-at first t (whole (smaller w R)) a))
      where
      R = suc r
      u = transitions-in (more-counted-in h (M.whole (smaller w R)) x)
      u≤R : u ≤ R
      u≤R = ≤-trans u (smaller w R) R (fst (call-at first t (smaller w R) a)) (snd (smaller-most w R))
      by : (m : ReplyIn h A) → transitions-in m ≡ u → Here h (d + u) (left-in m) → u + needed (plain-all es) (E.client-of (M.seen (M.called h T R m))) ≤ R
      by (reply-in _ y .u) refl b =
        let less , placed = settled-less h T (R - u) (d + u) y b
            c = M.settled h T (R - u) y
        in subst (u + needed (plain-all es) c ≤_) (and-rest u R u≤R) (≤-both u u (needed (plain-all es) c) (R - u) (≤-refl u) (≤-trans (needed (plain-all es) c) (still-missing c) (R - u) (at-most-missing es c placed n) less))
    at-most-missing (work w ∷ es) c@(M.ready _ _ _)      g n = at-most-missing es c g n
    at-most-missing (work w ∷ es) c@M.refused            g n = at-most-missing es c g n
    at-most-missing (page r ∷ es) c@(M.checking _ _ _ _) g n = at-most-missing es c g n
    at-most-missing (page r ∷ es) (M.ready h T x)        g n = by (more-counted-in h r x)
      where
      by : (m : ReplyIn h A) → needed (plain-all es) (E.client-of (M.turned h T m)) ≤ 0
      by (reply-in _ y k) = at-most-missing es (M.ready h (T + k) y) tt n
    at-most-missing (page r ∷ es) c@M.refused            g n = at-most-missing es c g n

  -- One replay needs at most its number.
  one-replay : (h : Keeping) (T : Nat) (es : List Event) → NoMove es → needed (plain-all es) (M.from-number build first s h T) ≤ T
  one-replay h zero    es n = at-most-missing es (M.from-number build first s h zero) tt n
  one-replay h (suc r) es n = at-most-missing es (M.from-number build first s h (suc r)) (0 , at-start first t h) n

  ----------------------------------------------------------------------
  -- A number past the end

  private
    Past : Client A → Set
    Past c = Good build first s c × (suc N ≤ W.number-of c)

    no-answer : (n : Nat) (c : Client A) (ps : List (List A × Nat)) → W.answered-of build first s (shown-of (told n c)) ps ≡ ps
    no-answer n (client T C       (ready _ _))       ps = refl
    no-answer n (client T zero    (replaying _ _ _)) ps = refl
    no-answer n (client T (suc _) (replaying _ _ _)) ps = refl
    no-answer n (client T C       refused)           ps = refl

  never-a-page : (es : List Event) (c : Client A) → Good build first s c → suc N ≤ W.number-of c → W.pages build first s es c ≡ []
  never-a-page []                c                                f p = refl
  never-a-page (e ∷ es)          (client T C (ready h x))         a p = ⊥-elim (one-too-many N (≤-trans (suc N) T N p (within-all first t a)))
  never-a-page (work w ∷ es)     c@(client T C (replaying h r x)) f p = by (more-counted-in h (whole (granted w C (suc r))) x) refl
    where
    by : (m : ReplyIn h A) → m ≡ more-counted-in h (whole (granted w C (suc r))) x → W.answered-of build first s (shown-of (worked h T C (suc r) m)) (W.pages build first s es (client-of (worked h T C (suc r) m))) ≡ []
    by (reply-in vs y n) e = trans (no-answer n (client T (C - n) (settled h (suc r - n) y)) _)
      (never-a-page es (client T (C - n) (settled h (suc r - n) y)) (subst (λ m → Good build first s (client-of (worked h T C (suc r) m))) (sym e) (W.step-good build first s (work w) c f)) p)
  never-a-page (page r ∷ es)     c@(client T C (replaying h _ x)) f p = trans (no-answer 0 c _) (never-a-page es c f p)
  never-a-page (move-to k ∷ es)  (client T C (replaying h _ x))   f p = trans (no-answer 0 (begun build first s k T C) _) (never-a-page es (begun build first s k T C) (good-begun build first s k T C) p)
  never-a-page (work w ∷ es)     c@(client T C refused)           f p = never-a-page es c f p
  never-a-page (page r ∷ es)     c@(client T C refused)           f p = never-a-page es c f p
  never-a-page (move-to k ∷ es)  c@(client T C refused)           f p = never-a-page es c f p

------------------------------------------------------------------------
-- Texts

calls : List Nat → List Event
calls []       = []
calls (w ∷ ws) = work w ∷ calls ws

module _ (Q : Queries) where
  open Queries Q

  -- What is shown for some events with its charges, what was charged, and the search afterwards.
  shows : {q : Query} → List Event → Funded Q q → List (Shown Answer × Nat)
  shows {q} es (c from-first first) = show-all tree first q es c

  charges : {q : Query} → List Event → Funded Q q → Nat
  charges {q} es (c from-first first) = charged tree first q es c

  after : {q : Query} → List Event → Funded Q q → Funded Q q
  after {q} es (c from-first first) = after-all tree first q es c from-first first

  credit : {q : Query} → Funded Q q → Nat
  credit (c from-first _) = credit-of c

  standing : {q : Query} → Funded Q q → Standing Answer
  standing (c from-first _) = W.standing-of c

  -- The pages, each with its number.
  pages : {q : Query} → List Event → Funded Q q → List (List Answer × Nat)
  pages {q} es (c from-first first) = W.pages tree first q es c

  -- What Saved's own search replays for these events.
  needs : {q : Query} → List Event → S.Running Q q → Nat
  needs {q} es (c with-first first) = needed tree first q (plain-all es) c

  shown-then : {q : Query} → List Event → Stepped Q q → List (Shown Answer × Nat)
  shown-then es (o costing n and r) = (o , n) ∷ shows es r

  -- `handle` does this for one event.
  one-event : {q : Query} (e : Event) (es : List Event) (r : Funded Q q) → shows (e ∷ es) r ≡ shown-then es (handle Q e r)
  one-event {q} e es (c from-first first) with step tree first q e c
  ... | o costing n then c′ = refl

  -- An opened text, whatever it was, and the credit that was given.
  record Opening (q : Query) (h : Keeping) (text : List Symbol) (C : Nat) (r : Funded Q q) : Set where
    field
      {first number} : Nat
      its-text  : text ≡ save (owner-of Q q) first number
      its-start : r ≡ (begun tree first q h number C from-first first)
      its-plain : S.Running Q q
      plain-is  : its-plain ≡ (M.from-number tree first q h number with-first first)

  module _ (C limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) where

    -- A text is refused just as Saved refuses it.
    text-first : {why : Refusal} → S.open-text Q limit w q h text ≡ S.refused why → open-funded Q C limit w q h text ≡ refused why
    text-first e = cong (funded Q C) e

    opened-both : {r : S.Running Q q} → S.open-text Q limit w q h text ≡ S.opened r → (open-funded Q C limit w q h text ≡ opened (fund Q C r)) × Opening q h text C (fund Q C r)
    opened-both e =
      let first , (T , (is , start)) = SR.opened-is Q limit w q h text e
      in cong (funded Q C) e , record { its-text = is ; its-start = trans (cong (fund Q C) start) (cong (_from-first first) (funds tree first q h T C)) ; its-plain = _ ; plain-is = start }

    opened-funded : {r : Funded Q q} → open-funded Q C limit w q h text ≡ opened r → Opening q h text C r
    opened-funded {r} e = by (S.open-text Q limit w q h text) refl e
      where
      same : {r r′ : Funded Q q} → opened r ≡ opened r′ → r ≡ r′
      same {r} e = cong (λ { (opened r) → r ; (refused _) → r }) e
      by : (o : S.Opened Q q) → S.open-text Q limit w q h text ≡ o → funded Q C o ≡ opened r → Opening q h text C r
      by (S.refused _) i ()
      by (S.opened r₀) i j = subst (Opening q h text C) (same j) (snd (opened-both i))

  private
    same-text : (q : Query) (first : Nat) (c : M.Client Answer) (c′ : Client Answer) → Together tree first q c c′ → text-of Q {q} (c′ from-first first) ≡ S.text-of Q {q} (c with-first first)
    same-text q first (M.checking _ _ _ _) (client _ _ (replaying _ _ _)) f          = refl
    same-text q first (M.ready _ T _)      (client T′ _ (ready _ _))      (e , _)    = cong (λ T → just (save (owner-of Q q) first T)) (sym e)
    same-text q first M.refused            (client _ _ refused)           f          = refl

  module _ {q : Query} {h : Keeping} {text : List Symbol} {C : Nat} {r : Funded Q q} (o : Opening q h text C r) where
    open Opening o

    -- All charges, over all moves, and what is left.
    accounts : (es : List Event) → charges es r + credit (after es r) ≡ C
    accounts es = subst (λ r → charges es r + credit (after es r) ≡ C) (sym its-start) (W.accounts tree first q es (begun tree first q h number C) (good-begun tree first q h number C))

    never-more : (es : List Event) → charges es r ≤ C
    never-more es = subst (charges es r ≤_) (accounts es) (up-to (charges es r) (credit (after es r)))

    -- A number past the end: no page, whatever the credit and the events.
    no-pages : suc (all-of-it first (tree q)) ≤ number → (es : List Event) → pages es r ≡ []
    no-pages p es = trans (cong (pages es) its-start) (never-a-page tree first q es (begun tree first q h number C) (good-begun tree first q h number C) p)

    -- And one that the search has is never refused, however the credit ends.
    never-refused : number ≤ all-of-it first (tree q) → (es : List Event) → standing (after es r) ≡ refused → ⊥
    never-refused p es e = W.never-refused tree first q h number C p es (trans (cong (λ r → standing (after es r)) (sym its-start)) e)

    -- With enough credit it is Saved's own search, step for step, and stores the same texts.
    agrees : (es : List Event) → needs es its-plain ≤ C
           → (shown-by (shows es r) ≡ SR.shows Q (plain-all es) its-plain) × ((text-of Q (after es r) ≡ S.text-of Q (SR.after Q (plain-all es) its-plain)) × (charges es r ≡ needs es its-plain))
    agrees es p = by its-plain plain-is r its-start p
      where
      by : (s : S.Running Q q) → s ≡ (M.from-number tree first q h number with-first first) → (r : Funded Q q) → r ≡ (begun tree first q h number C from-first first) → needs es s ≤ C
         → (shown-by (shows es r) ≡ SR.shows Q (plain-all es) s) × ((text-of Q (after es r) ≡ S.text-of Q (SR.after Q (plain-all es) s)) × (charges es r ≡ needs es s))
      by .(M.from-number tree first q h number with-first first) refl .(begun tree first q h number C from-first first) refl p =
        let shown , (at-end , paid) = same-shown tree first q es (M.from-number tree first q h number) (begun tree first q h number C) (begun-right tree first q h number C) p
        in shown , (same-text q first (E.after-all tree first q (plain-all es) (M.from-number tree first q h number)) (after-all tree first q es (begun tree first q h number C)) at-end , paid)

    -- Without a move the number itself is enough.
    enough : (es : List Event) → NoMove tree first q es → number ≤ C → needs es its-plain ≤ C
    enough es n p = subst (λ s → needs es s ≤ C) (sym plain-is) (≤-trans (needs es (M.from-number tree first q h number with-first first)) number C (one-replay tree first q h number es n) p)

  private
    plain-++ : (ws : List Nat) (es : List Event) → plain-all (calls ws ++ es) ≡ E.calls ws ++ plain-all es
    plain-++ []       es = refl
    plain-++ (w ∷ ws) es = cong (M.allow w ∷_) (plain-++ ws es)

  -- The text of a search that is really at its number, opened with a credit and by either
  -- policy for the first limit. After the calls that make its T transitions again, and if the
  -- credit covers all replays, it shows what that search would have shown without the stop.
  record Goes-on {q : Query} (r : S.Running Q q) (limit : Nat) (text : List Symbol) : Set where
    field
      T first   : Nat
      again     : Keeping → S.Running Q q
      as-stored : (C : Nat) (h : Keeping) → open-funded Q C limit H.as-stored q h text ≡ opened (fund Q C (again h))
      exactly   : (C : Nat) (h : Keeping) → open-funded Q C limit (H.exactly first) q h text ≡ opened (fund Q C (again h))
      the-same  : (C : Nat) (h : Keeping) (ws : List Nat) (es : List Event) → T ≤ E.sum ws → needs (calls ws ++ es) (again h) ≤ C
                → shown-by (shows (calls ws ++ es) (fund Q C (again h))) ≡ E.countdown E.told ws T ++ SR.shows Q (plain-all es) r

  goes-on : {q : Query} (r : S.Running Q q) → SR.Real Q r → (limit : Nat) (text : List Symbol) → S.text-of Q r ≡ just text → within limit text ≡ true → Goes-on r limit text
  goes-on {q} r real limit text e s = record
    { T = G.number ; first = G.first ; again = G.again
    ; as-stored = λ C h → cong (funded Q C) (G.admitted-as-stored h)
    ; exactly   = λ C h → cong (funded Q C) (G.admitted-exactly h)
    ; the-same  = λ C h ws es p enough → trans (fst (agrees (snd (opened-both C limit H.as-stored q h text (G.admitted-as-stored h))) (calls ws ++ es) enough))
        (trans (cong (λ es → SR.shows Q es (G.again h)) (plain-++ ws es)) (G.the-same h ws (plain-all es) p))
    }
    where module G = SR.Going-on (SR.goes-on Q r real limit text e s)
