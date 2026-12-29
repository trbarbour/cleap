{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33I, the theorems. One text for several places says exactly what CA32I's single texts say, for every
-- version, plan, fuel, list of first decisions and list of places (2). Whatever text is accepted, each state in it
-- is one where the reader of this request comes by (3). Rows that were asked for by number come back in their order,
-- each with its own result first and then the results that the search has after it (4).
module CA33I.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; answers ; search)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (tree)
open import CA22B.Text using (Symbol ; read ; write ; read-back ; same-number)
open import CA23G.Cursor using (ask ; firsts ; without)
open import CA25F.Select using (Won)
open import CA29G.Route using (routed ; solved)
open import CA30I.Exact using (reads-on)
open import CA30I.Reader using (shown ; after)
open import CA31I.Exact using (Whenever ; state-at ; only-its-own ; Rightly ; own-slip)
open import CA31I.Place using (Place ; place ; Slip ; slip ; written-out ; back ; if-same)
open import CA31T.Bridge using () renaming (Goes-on to On-from ; from-reply to on-from-reply)
open import CA31T.Exact using (back-right)
open import CA31T.Index using (Index ; made)
open import CA31T.Readers using (place-at)
open import CA32I.Codec using (put)
open import CA32I.Right using (Goes-on ; plan-itself ; same-plan-is) renaming (decoded to one-decoded ; only-its-text to one-only)
open import CA32I.Saved using (Code ; meaning ; same-plan ; Here ; Saved ; saved ; Refusal ; restore) renaming (encode to encode-one ; this-version to version-of-one)
import CA32I.Saved as One
open import CA32T.Reader using (Caches ; numbered ; with-text)
open import CA32T.Right using (by-number ; numbered-exact ; Good)
open import CA33I.Together

private
  map-map : {A B C : Set} (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  no-more : {b : Bool} → (b ≡ true → ⊥) → b ≡ false
  no-more {true}  h = ⊥-elim (h refl)
  no-more {false} h = refl

------------------------------------------------------------------------
-- 1. No text is one of both kinds.

two-kinds : (s : Saved) (b : Bundle) → (One.version s ≡ version (head b) → ⊥) → encode-one s ≡ encode b → ⊥
two-kinds s b no e = no (first (trans (sym (read-back (put One.format s []))) (trans (cong read e) (read-back (put format b [])))))
  where
  first : {x y : Nat} {xs ys : List Nat} → x ∷ xs ≡ y ∷ ys → x ≡ y
  first = cong λ { [] → 0 ; (x ∷ _) → x }

------------------------------------------------------------------------

module _ (c : Code) (f : Nat) (δ : Decisions) where

  private
    p = meaning c

    judged : (b : Bundle) → opened c f δ (encode b) ≡ known c f δ (just b)
    judged b = cong (known c f δ) (decoded b)

  ----------------------------------------------------------------------
  -- 2. TOGETHER AS ALONE

  -- What CA32I calls the same refusal
  as-one : Unfit → Refusal
  as-one malformed     = One.malformed
  as-one other-version = One.other-version
  as-one other-plan    = One.other-plan
  as-one other-run     = One.other-run

  -- For each place the answer that its single text gets
  each : Unfit ⊎ List (Maybe (Here c f δ)) → List Spot → List (Refusal ⊎ Here c f δ)
  each (inl r)  zs = map (λ _ → inl (as-one r)) zs
  each (inr hs) _  = map (One.standing c f δ) hs

  alone-text : Code → Nat → Decisions → Spot → List Symbol
  alone-text d g ε (spot π bs) = encode-one (saved version-of-one d (slip g ε π bs))

  together-as-alone : (d : Code) (g : Nat) (ε : Decisions) (zs : List Spot)
                    → each (opened c f δ (encode (bundle (header this-version d g ε) zs))) zs ≡ map (λ z → restore c f δ (alone-text d g ε z)) zs
  together-as-alone d g ε zs = trans (cong (λ r → each r zs) (judged (bundle (header this-version d g ε) zs))) (trans (by (same-plan c d) (same-run c f δ g ε)) (sym (all zs)))
    where
    single : Bool → Bool → Spot → Refusal ⊎ Here c f δ
    single a b (spot π bs) = if-plan a
      where
      if-plan : Bool → Refusal ⊎ Here c f δ
      if-plan false = inl One.other-plan
      if-plan true  = One.arrived c f δ (if-same b π bs)
    one : (z : Spot) → restore c f δ (alone-text d g ε z) ≡ single (same-plan c d) (same-run c f δ g ε) z
    one (spot π bs) = trans (cong (One.known c f δ) (one-decoded (saved version-of-one d (slip g ε π bs)))) (planned (same-plan c d))
      where
      planned : (a : Bool) → One.compared c f δ true a (slip g ε π bs) ≡ single a (same-run c f δ g ε) (spot π bs)
      planned false = refl
      planned true  = refl
    all : (zs : List Spot) → map (λ z → restore c f δ (alone-text d g ε z)) zs ≡ map (single (same-plan c d) (same-run c f δ g ε)) zs
    all []       = refl
    all (z ∷ zs) = two (one z) (all zs)
      where
      two : {x y : Refusal ⊎ Here c f δ} {xs ys : List (Refusal ⊎ Here c f δ)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
      two refl refl = refl
    by : (a b : Bool) → each (compared c f δ true a b zs) zs ≡ map (single a b) zs
    by false _     = refl
    by true  false = refl
    by true  true  = map-map (One.standing c f δ) (stands c f δ) zs

  -- The header is judged without a look at the places, also if there is none.
  another-version : (v : Nat) (d : Code) (g : Nat) (ε : Decisions) (zs : List Spot) → (v ≡ this-version → ⊥) → opened c f δ (encode (bundle (header v d g ε) zs)) ≡ inl other-version
  another-version v d g ε zs no = trans (judged (bundle (header v d g ε) zs)) (cong (λ b → compared c f δ b (same-plan c d) (same-run c f δ g ε) zs) (no-more λ e → no (same-number v this-version e)))

  another-plan : (d : Code) (g : Nat) (ε : Decisions) (zs : List Spot) → (c ≡ d → ⊥) → opened c f δ (encode (bundle (header this-version d g ε) zs)) ≡ inl other-plan
  another-plan d g ε zs no = trans (judged (bundle (header this-version d g ε) zs)) (cong (λ b → compared c f δ true b (same-run c f δ g ε) zs) (no-more λ e → no (same-plan-is c d e)))

  ----------------------------------------------------------------------
  -- 3. Whatever is accepted

  private
    own-run : same-run c f δ f δ ≡ true
    own-run = by (same-run c f δ f δ) (own-slip f δ p (place [] []))
      where
      by : (b : Bool) → if-same {f = f} {δ} {p} b [] [] ≡ just (place [] []) → b ≡ true
      by true _ = refl

  -- The places that were written, each made again on its own
  own : (xs : List (Place f δ p)) → opened c f δ (text-of-all c f δ xs) ≡ inr (map (back f δ p) xs)
  own xs = trans (judged (bundle (header this-version c f δ) (map (untyped c f δ) xs)))
    (trans (cong (λ a → compared c f δ true a (same-run c f δ f δ) (map (untyped c f δ) xs)) (plan-itself c))
      (trans (cong (λ b → compared c f δ true true b (map (untyped c f δ) xs)) own-run) (cong inr (map-map (stands c f δ) (untyped c f δ) xs))))

  Every : {A : Set} → (A → Set) → List A → Set
  Every P []       = ⊤
  Every P (x ∷ xs) = P x × Every P xs

  If-opened : (List (Maybe (Here c f δ)) → Set) → Unfit ⊎ List (Maybe (Here c f δ)) → Set
  If-opened P (inl _)  = ⊤
  If-opened P (inr hs) = P hs

  -- Each state goes on as the search does after some number of answers. Whether anybody has read so far, no text says.
  reachable : (text : List Symbol) → If-opened (Every (Whenever (Goes-on c f δ))) (opened c f δ text)
  reachable text = by (decode text)
    where
    stood : (z : Spot) → Whenever (Goes-on c f δ) (stands c f δ z)
    stood (spot π bs) = here (back f δ p (place π bs)) (only-its-own f δ p (place π bs))
      where
      here : (m : Maybe (Here c f δ)) → Whenever (Rightly f δ p (place π bs)) m → Whenever (Goes-on c f δ) m
      here nothing  _             = tt
      here (just s) (_ , (q , h)) = q , (h , λ k → trans (cong (ask (shown f) (after f) k) (sym h)) (reads-on f δ p q k))
    all : (zs : List Spot) → Every (Whenever (Goes-on c f δ)) (map (stands c f δ) zs)
    all []       = tt
    all (z ∷ zs) = stood z , all zs
    compares : (u a b : Bool) (zs : List Spot) → If-opened (Every (Whenever (Goes-on c f δ))) (compared c f δ u a b zs)
    compares false _     _     zs = tt
    compares true  false _     zs = tt
    compares true  true  false zs = tt
    compares true  true  true  zs = all zs
    by : (m : Maybe Bundle) → If-opened (Every (Whenever (Goes-on c f δ))) (known c f δ m)
    by nothing                             = tt
    by (just (bundle (header v d g ε) zs)) = compares (v == this-version) (same-plan c d) (same-run c f δ g ε) zs

  -- A single text is never opened as one for several places, and this step's own texts are never restored as a single one.
  private
    not-both : version-of-one ≡ this-version → ⊥
    not-both ()

  no-single : (s : Saved) (hs : List (Maybe (Here c f δ))) → One.version s ≡ version-of-one → opened c f δ (encode-one s) ≡ inr hs → ⊥
  no-single s hs v = by (decode (encode-one s)) refl
    where
    by : (m : Maybe Bundle) → decode (encode-one s) ≡ m → known c f δ m ≡ inr hs → ⊥
    by nothing                               _ ()
    by (just (bundle (header w d g ε) zs)) e = compares (w == this-version) refl
      where
      compares : (u : Bool) → (w == this-version) ≡ u → compared c f δ u (same-plan c d) (same-run c f δ g ε) zs ≡ inr hs → ⊥
      compares false _ ()
      compares true  h _ = two-kinds s (bundle (header w d g ε) zs) (λ i → not-both (trans (sym v) (trans i (same-number w this-version h)))) (only-its-text (bundle (header w d g ε) zs) (encode-one s) e)

  no-several : (b : Bundle) (x : Here c f δ) → version (head b) ≡ this-version → restore c f δ (encode b) ≡ inr x → ⊥
  no-several b x v = by (One.decode (encode b)) refl
    where
    by : (m : Maybe Saved) → One.decode (encode b) ≡ m → One.known c f δ m ≡ inr x → ⊥
    by nothing              _ ()
    by (just (saved w d z)) e = compares (w == version-of-one) refl
      where
      compares : (u : Bool) → (w == version-of-one) ≡ u → One.compared c f δ u (same-plan c d) z ≡ inr x → ⊥
      compares false _ ()
      compares true  h _ = two-kinds (saved w d z) b (λ i → not-both (trans (sym (same-number w version-of-one h)) (trans i v))) (sym (one-only (saved w d z) (encode b) e))

  ----------------------------------------------------------------------
  -- 4. ROWS BY NUMBER

  module _ (m : Nat) (ws : Keys m) where

    private
      bs = solved m ws δ f p

    -- The state shows the row's result, and goes on as the search.
    Comes-back : Won m (List Bool) → Maybe (Here c f δ) → Set
    Comes-back w nothing  = ⊥
    Comes-back w (just s) = (shown f s ≡ snd (snd w)) × Goes-on c f δ s

    -- As many states as there are rows, in the same order
    Along : List (Won m (List Bool)) → List (Maybe (Here c f δ)) → Set
    Along []       []       = ⊤
    Along (w ∷ xs) (h ∷ hs) = Comes-back w h × Along xs hs
    Along _        _        = ⊥

    -- The replies to these numbers, by the numbers alone
    rows : List Nat → List (Won m (List Bool))
    rows ks = present (map (routed m ws δ f p bs) ks)

    rows-come-back : {d : Nat} (C : Caches c f δ m ws d) (s : Nat) (ks : List Nat) → Good c f δ m ws C
                   → Σ (List (Maybe (Here c f δ))) λ hs → (opened c f δ (text-of-rows c f δ C s ks) ≡ inr hs) × Along (rows ks) hs
    rows-come-back C s ks g = map (back f δ p) (map (placed c f δ I) (present (map (by-number c f δ m ws) ks)))
                            , (trans (cong (λ r → opened c f δ (text-of-all c f δ (map (placed c f δ I) (present r)))) (numbered-exact c f δ m ws C s ks g)) (own (map (placed c f δ I) (present (map (by-number c f δ m ws) ks))))
                            , all ks)
      where
      I = Caches.splits-of C
      led : (w : Won m (List Bool)) → On-from m ws δ f p I (fst w) (snd (snd w)) → Comes-back w (back f δ p (place-at m ws δ f p I (fst w)))
      led w o = subst (Comes-back w) (sym kept) (On-from.shows o , (On-from.passed o , (On-from.by-it o , λ k → trans (cong (ask (shown f) (after f) k) (sym (On-from.by-it o))) (reads-on f δ p (On-from.passed o) k))))
        where
        x = place-at m ws δ f p I (fst w)
        kept : back f δ p x ≡ just (On-from.state o)
        kept = trans (sym (back-right m ws δ f p I x)) (On-from.there o)
      all : (ks : List Nat) → Along (rows ks) (map (back f δ p) (map (placed c f δ I) (present (map (by-number c f δ m ws) ks))))
      all []       = tt
      all (k ∷ ks) = by (routed m ws δ f p bs k) (on-from-reply m ws δ f p I bs k)
        where
        by : (r : Maybe (Won m (List Bool))) → Whenever (λ w → On-from m ws δ f p I (fst w) (snd (snd w))) r
           → Along (present (r ∷ map (routed m ws δ f p bs) ks)) (map (back f δ p) (map (placed c f δ I) (present (with-text c f δ m ws (made m ws δ p) r ∷ map (by-number c f δ m ws) ks))))
        by nothing  _ = all ks
        by (just w) o = led w o , all ks
