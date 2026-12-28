{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32T, the theorems. The text of a reply leads any other process to the state that shows the same
-- result, and from there the results are the search's (2). It is the very text that a reader in the order of
-- the search writes at that state, so the keys of the request leave no trace in it (3). What the caches
-- answer doesn't depend on what was asked before, nor on the text (4). A number isn't a place in the
-- search: CA32T.Controls has the smallest cases.
module CA32T.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; mapMaybe ; answers ; search)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Contract using (≤-or-more)
open import CA14C.Program using (Keys ; Bits ; Guards ; map)
open import CA15A.Solve using () renaming (store to solving)
open import CA19B.Plan using (Plan ; tree ; Route)
open import CA22B.Text using (Symbol)
open import CA23G.Cursor using (ask ; firsts ; without)
open import CA25F.Select using (Won)
open import CA29G.Route using (solved ; routed)
open import CA30H.Exact using (batch-exact)
open import CA30I.Exact using (reads-on)
open import CA30I.Known using (start)
open import CA30I.Reader
open import CA31H.Chunks using (Chunk ; all-of ; flat ; one-more-than)
open import CA31H.Exact using (cut-anywhere ; chunks-join)
open import CA31I.Exact using (Whenever ; state-at ; priced ; Led ; led-way ; leads-only ; own-slip)
open import CA31I.Place hiding (standing)
import CA31I.Place as Places
open import CA31T.Bridge using (Goes-on ; from-reply)
open import CA31T.Exact using (back-right ; replies-right)
open import CA31T.Index using (Index ; index ; made)
open import CA31T.Readers using (back-with ; place-at ; replies)
open import CA32H.Exact using (fits-root ; none-fits ; next-fits ; replies-same)
open import CA32H.Levels using (root ; no-levels ; next-tree)
open import CA32H.Pages using (replies-from)
open import CA32I.Codec using (once)
open import CA32I.Right using (another-plan ; another-run ; decoded ; plan-itself)
open import CA32I.Saved
open import CA32T.Reader

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. A state that a place leads to has that place.

cells-filled : (n : Nat) (bs : List Bool) → Whenever (λ ρ → cells n ρ ≡ bs) (filled n bs)
cells-filled zero    []       = refl
cells-filled zero    (_ ∷ _)  = tt
cells-filled (suc n) []       = tt
cells-filled (suc n) (b ∷ bs) = by (filled n bs) (cells-filled n bs)
  where
  by : (m : Maybe (Val n)) → Whenever (λ ρ → cells n ρ ≡ bs) m → Whenever (λ ρ → cells (suc n) ρ ≡ b ∷ bs) (with-bit n b m)
  by nothing  _ = tt
  by (just ρ) h = cong (b ∷_) h

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  saves-it : (x : Place f δ p) → Whenever (λ s → save f δ p s ≡ x) (back f δ p x)
  saves-it (place π bs) = found (down 0 (start δ) p π []) (leads-only 0 (start δ) p π [])
    where
    Same : At {A} f → Set
    Same s = save f δ p s ≡ place π bs
    found : (m : Found A) → Whenever (λ y → Led 0 δ π (fst y) × _) m → Whenever Same (Places.standing f bs m)
    found nothing         _       = tt
    found (just (r , rs)) (l , _) = paid (≤-or-more (draws r + snd (priced f δ p r)) f)
      where
      two : {π π′ : Route} {as cs : List Bool} → π ≡ π′ → as ≡ cs → _≡_ {A = Place f δ p} (place π as) (place π′ cs)
      two refl refl = refl
      row-is : (b : Bool) (σ : Store (width r)) (ρ : Val (width r)) → cells (width r) ρ ≡ bs → Whenever Same (if-row f b (at-row r σ ρ rs))
      row-is true  σ ρ e = two (led-way δ π r l) e
      row-is false σ ρ e = tt
      into : (σ : Store (width r)) (v : Maybe (Val (width r))) → Whenever (λ ρ → cells (width r) ρ ≡ bs) v → Whenever Same (refilled f r (just σ) v rs)
      into σ nothing  _ = tt
      into σ (just ρ) e = row-is (is-row (width r) σ ρ) σ ρ e
      solves : (m : Maybe (Store (width r))) → Whenever Same (refilled f r m (filled (width r) bs) rs)
      solves nothing  = tt
      solves (just σ) = into σ (filled (width r) bs) (cells-filled (width r) bs)
      paid : (c : Paid {A} f (draws r + snd (priced f δ p r))) → Whenever Same (settling f bs r (fst (priced f δ p r)) (draws r + snd (priced f δ p r)) c rs)
      paid (inl _) = solves (solving (width r) (fst (priced f δ p r) ++ guards r))
      paid (inr _) = tt

------------------------------------------------------------------------

module _ (c : Code) (f : Nat) (δ : Decisions) where

  private
    p = meaning c

    judged : (s : Saved) → restore c f δ (encode s) ≡ known c f δ (just s)
    judged s = cong (known c f δ) (decoded s)

    own-plan : (z : Slip) → restore c f δ (encode (saved this-version c z)) ≡ arrived c f δ (admit f δ p z)
    own-plan z = trans (judged (saved this-version c z)) (cong (λ b → compared c f δ true b z) (plan-itself c))

    -- The text of any place is judged by the place alone.
    placed : (x : Place f δ p) → restore c f δ (encode (saved this-version c (written-out f δ x))) ≡ standing c f δ (back f δ p x)
    placed x = trans (own-plan (written-out f δ x)) (cong (arrived c f δ) (own-slip f δ p x))

  ----------------------------------------------------------------------
  -- 2. THE TEXT OF A REPLY, for every process that has the same plan, fuel and first decisions

  -- For any function that goes back and any writer: with CA32I's own ones in the fields, the check of the
  -- records runs out of memory.
  module _ (goes-back : List Symbol → Refusal ⊎ Here c f δ) (writes : Here c f δ → List Symbol) where

    record Comes-back (v : List Bool) (text : List Symbol) : Set where
      field
        there   : Here c f δ
        back-to : goes-back text ≡ inr there
        shows   : shown f there ≡ v
        passed  : Nat
        by-it   : state-at f δ p passed ≡ just there
        then    : (k : Nat) → ask (shown f) (after f) k (just there) ≡ firsts k (without passed (answers (search f δ (tree p))))
        written : text ≡ writes there

  open Comes-back public

  Leads-back : List Bool → List Symbol → Set
  Leads-back = Comes-back (restore c f δ) (store c f δ)

  module _ (m : Nat) (ws : Keys m) where

    from-goes : (I : Index m ws δ p) (ρ : Bits m) (v : List Bool) → Goes-on m ws δ f p I ρ v → Leads-back v (text-at c f δ m ws I ρ)
    from-goes I ρ v g = record
      { there = s ; back-to = trans (placed x) (cong (standing c f δ) stands) ; shows = Goes-on.shows g ; passed = Goes-on.passed g ; by-it = Goes-on.by-it g
      ; then = λ k → trans (cong (ask (shown f) (after f) k) (sym (Goes-on.by-it g))) (reads-on f δ p (Goes-on.passed g) k)
      ; written = cong (λ x → encode (saved this-version c (written-out f δ x))) (sym (subst (Whenever (λ s → save f δ p s ≡ x)) stands (saves-it f δ p x))) }
      where
      s = Goes-on.state g
      x = place-at m ws δ f p I ρ
      stands : back f δ p x ≡ just s
      stands = trans (sym (back-right m ws δ f p I x)) (Goes-on.there g)

    Rightly-told : Told c f δ m ws → Set
    Rightly-told (w , text) = Leads-back (snd (snd w)) text

    -- For each number that has a reply
    told-right : (I : Index m ws δ p) (k : Nat) → Whenever Rightly-told (with-text c f δ m ws I (routed m ws δ f p (solved m ws δ f p) k))
    told-right I k = by (routed m ws δ f p (solved m ws δ f p) k) (from-reply m ws δ f p I (solved m ws δ f p) k)
      where
      by : (r : Maybe (Reply c f δ m ws)) → Whenever (λ w → Goes-on m ws δ f p I (fst w) (snd (snd w))) r → Whenever Rightly-told (with-text c f δ m ws I r)
      by nothing            _ = tt
      by (just (ρ , _ , v)) g = from-goes I ρ v g

    --------------------------------------------------------------------
    -- 4. The caches. They are good if they are what the request gives. That is so at first, and it stays so.

    Good : {d : Nat} → Caches c f δ m ws d → Set
    Good {d} (caches I R t js) = (R ≡ root m zero (solved m ws δ f p)) × fits-root d m zero t R

    fresh-good : (d : Nat) → Good (fresh c f δ m ws d)
    fresh-good d = refl , none-fits d m zero (root m zero (solved m ws δ f p))

    kept-good : {d : Nat} (C : Caches c f δ m ws d) (ks : List Nat) → Good C → Good (snd (select c f δ m ws C ks))
    kept-good {d} (caches I R t js) ks (e , h) = e , next-fits d m zero R t (js ++ ks) h

    -- The reply and its text for each number, whatever was asked before
    by-number : Nat → Maybe (Told c f δ m ws)
    by-number k = with-text c f δ m ws (made m ws δ p) (routed m ws δ f p (solved m ws δ f p) k)

    select-exact : {d : Nat} (C : Caches c f δ m ws d) (ks : List Nat) → Good C → fst (select c f δ m ws C ks) ≡ map by-number ks
    select-exact {d} (caches I@(index _ refl) _ t js) ks (refl , h) = trans (cong (map (with-text c f δ m ws I)) same) (both ks)
      where
      bs = solved m ws δ f p
      R = root m zero bs
      t′ = next-tree d m zero R t (js ++ ks)
      same : replies-from m ws δ f p I R t′ ks ≡ map (routed m ws δ f p bs) ks
      same = trans (replies-same m ws δ f p I bs t′ (next-fits d m zero R t (js ++ ks) h) ks) (trans (replies-right m ws δ f p I bs ks) (batch-exact m ws δ f p bs ks))
      both : (ks : List Nat) → map (with-text c f δ m ws I) (map (routed m ws δ f p bs) ks) ≡ map by-number ks
      both []       = refl
      both (k ∷ ks) = cong (by-number k ∷_) (both ks)

    -- Chunk after chunk, and so for any cut of a long list
    pages-exact : {d : Nat} (C : Caches c f δ m ws d) (cs : List (Chunk Nat)) → Good C → pages c f δ m ws C cs ≡ map (λ k → map by-number (all-of k)) cs
    pages-exact C []       g = refl
    pages-exact C (k ∷ cs) g = two (select-exact C (all-of k) g) (pages-exact (snd (select c f δ m ws C (all-of k))) cs (kept-good C (all-of k) g))
      where
      two : {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
      two refl refl = refl

    numbered-exact : {d : Nat} (C : Caches c f δ m ws d) (s : Nat) (ks : List Nat) → Good C → numbered c f δ m ws C s ks ≡ map by-number ks
    numbered-exact C s ks g = trans (cong flat (pages-exact C (one-more-than s ks) g)) (trans (cut-anywhere (map by-number) by-number (λ _ → refl) (one-more-than s ks)) (cong (map by-number) (chunks-join s 0 ks)))

  ----------------------------------------------------------------------
  -- 3. The same state has the same text, whatever keys were requested and in whatever order.

  one-text : {v w : List Bool} {s t : List Symbol} (a : Leads-back v s) (b : Leads-back w t) → passed a ≡ passed b → (s ≡ t) × (v ≡ w)
  one-text {v} {w} a b e = trans (written a) (trans (cong (store c f δ) same) (sym (written b))) , trans (sym (shows a)) (trans (cong (shown f) same) (shows b))
    where
    same : there a ≡ there b
    same = once (trans (sym (by-it a)) (trans (cong (state-at f δ p) e) (by-it b)))

  -- For another plan, and for other fuel or other first decisions, a text of this request is refused.
  not-elsewhere : (d : Code) (x : Place f δ p) → (d ≡ c → ⊥) → restore d f δ (encode (saved this-version c (written-out f δ x))) ≡ inl other-plan
  not-elsewhere d x no = another-plan d f δ c (written-out f δ x) no

  no-other-run : (g : Nat) (δ′ : Decisions) (x : Place f δ p) → ((f ≡ g) × (δ ≡ δ′) → ⊥) → restore c g δ′ (encode (saved this-version c (written-out f δ x))) ≡ inl other-run
  no-other-run g δ′ x no = another-run c g δ′ (written-out f δ x) no

  ----------------------------------------------------------------------
  -- 5. THE READER IN THE OTHER PROCESS. It may request keys of its own: `m` and `ws` are for the text, `m′` and `ws′` for the reader.

  module _ (m m′ : Nat) (ws : Keys m) (ws′ : Keys m′) (d : Nat) where

    module _ (makes : List Symbol → Refusal ⊎ Reader c f δ m′ ws′ d) where

      record Makes (v : List Bool) (text : List Symbol) : Set where
        field
          one     : Reader c f δ m′ ws′ d
          made-so : makes text ≡ inr one
          behind  : Nat
          results : (k : Nat) → read-on c f δ m′ ws′ k one ≡ firsts k (without behind (answers (search f δ (tree p))))
          first   : read-on c f δ m′ ws′ 1 one ≡ v ∷ []
          numbers : (s : Nat) (ks : List Nat) → numbered c f δ m′ ws′ (kept one) s ks ≡ map (by-number m′ ws′) ks

    Restored : List Bool → List Symbol → Set
    Restored = Makes (restored c f δ m′ ws′ d)

    reader-of : (v : List Bool) (text : List Symbol) → Leads-back v text → Restored v text
    reader-of v text l = record
      { one = r ; made-so = cong (with-caches c f δ m′ ws′ d) (back-to l) ; behind = passed l ; results = then l ; first = cong (_∷ []) (shows l) ; numbers = λ s ks → numbered-exact m′ ws′ (fresh c f δ m′ ws′ d) s ks (fresh-good m′ ws′ d) }
      where
      r = reader (there l) (fresh c f δ m′ ws′ d)

    -- From each number that has a reply
    from-number : (k : Nat) → Whenever (λ t → Restored (snd (snd (fst t))) (snd t)) (by-number m ws k)
    from-number k = to (by-number m ws k) (told-right m ws (made m ws δ p) k)
      where
      to : (t : Maybe (Told c f δ m ws)) → Whenever (Rightly-told m ws) t → Whenever (λ t → Restored (snd (snd (fst t))) (snd t)) t
      to nothing        _ = tt
      to (just (w , t)) l = reader-of (snd (snd w)) t l
