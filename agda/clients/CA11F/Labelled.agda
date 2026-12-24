{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11F, the same machine carrying evidence. Each pending item knows how a
-- derivation in its subtree becomes one of the whole tree, or of anything `D` that
-- those are translated to, and each answer is emitted with its own. This reader is
-- made while the machine runs, without `sound` or a finished search. It is then
-- proved to be `sound`: entry by entry, in the same order.
module CA11F.Labelled where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (index; complete)
open import CA10E.Fuel using (sound-injective; searched)
open import CA11F.Machine
open import CA11F.Meaning

module _ {A : Set} (D : A → Set) where

  Entry : Set
  Entry = Σ A D

  record Item⁺ : Set where
    constructor item⁺
    field
      fuel⁺    : Nat
      path⁺    : Decisions
      subtree⁺ : Tree A
      embed    : (v : A) → Derivation path⁺ subtree⁺ v → D v
  open Item⁺ public

  record State⁺ : Set where
    constructor state⁺
    field
      latest⁺   : List Entry
      seen⁺     : Status
      frontier⁺ : List Item⁺
  open State⁺ public

module _ {A : Set} {D : A → Set} where

  start⁺ : (n : Nat) (δ : Decisions) (t : Tree A) → ((v : A) → Derivation δ t v → D v) → State⁺ D
  start⁺ n δ t e = state⁺ [] exhausted (item⁺ n δ t e ∷ [])

  advance⁺  : List (Entry D) → Status → (n : Nat) (δ : Decisions) (t : Tree A) → ((v : A) → Derivation δ t v → D v) → List (Item⁺ D) → State⁺ D
  advanceC⁺ : (d : Maybe Bool) → List (Entry D) → Status → (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → ((v : A) → DerivationC d δ i l r v → D v) → List (Item⁺ D) → State⁺ D
  advance⁺ es s n δ (ret v)        e k = state⁺ ((v , e v refl) ∷ es) s k
  advance⁺ es s n δ (choice i l r) e k = advanceC⁺ (decided i δ) es s n δ i l r e k
  advance⁺ es s n δ fail           e k = state⁺ es s k
  advanceC⁺ (just false) es s n       δ i l r e k = state⁺ es s (item⁺ n δ l e ∷ k)
  advanceC⁺ (just true)  es s n       δ i l r e k = state⁺ es s (item⁺ n δ r e ∷ k)
  advanceC⁺ nothing      es s zero    δ i l r e k = state⁺ es cut k
  advanceC⁺ nothing      es s (suc n) δ i l r e k =
    state⁺ es s (item⁺ n ((i , false) ∷ δ) l (λ v d → e v (inl d)) ∷ item⁺ n ((i , true) ∷ δ) r (λ v d → e v (inr d)) ∷ k)

  resume⁺ : Nat → State⁺ D → State⁺ D
  resume⁺ zero    σ                                 = σ
  resume⁺ (suc q) (state⁺ es s [])                  = state⁺ es s []
  resume⁺ (suc q) (state⁺ es s (item⁺ n δ t e ∷ k)) = resume⁺ q (advance⁺ es s n δ t e k)

  so-far⁺ : State⁺ D → List (Entry D)
  so-far⁺ σ = onto (latest⁺ σ) []

  ----------------------------------------------------------------------
  -- Without the evidence it is the machine that runs

  values : List (Entry D) → List A
  values []             = []
  values ((v , _) ∷ es) = v ∷ values es

  bare : List (Item⁺ D) → List (Item A)
  bare []                  = []
  bare (item⁺ n δ t _ ∷ k) = item n δ t ∷ bare k

  erase : State⁺ D → State A
  erase (state⁺ es s k) = state (values es) s (bare k)

  advance-erase  : (es : List (Entry D)) (s : Status) (n : Nat) (δ : Decisions) (t : Tree A) (e : (v : A) → Derivation δ t v → D v) (k : List (Item⁺ D))
                 → erase (advance⁺ es s n δ t e k) ≡ advance (values es) s n δ t (bare k)
  advanceC-erase : (d : Maybe Bool) (es : List (Entry D)) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
                   (e : (v : A) → DerivationC d δ i l r v → D v) (k : List (Item⁺ D))
                 → erase (advanceC⁺ d es s n δ i l r e k) ≡ advanceC d (values es) s n δ i l r (bare k)
  advance-erase es s n δ (ret v)        e k = refl
  advance-erase es s n δ (choice i l r) e k = advanceC-erase (decided i δ) es s n δ i l r e k
  advance-erase es s n δ fail           e k = refl
  advanceC-erase (just false) es s n       δ i l r e k = refl
  advanceC-erase (just true)  es s n       δ i l r e k = refl
  advanceC-erase nothing      es s zero    δ i l r e k = refl
  advanceC-erase nothing      es s (suc n) δ i l r e k = refl

  resume-erase : (q : Nat) (σ : State⁺ D) → erase (resume⁺ q σ) ≡ resume q (erase σ)
  resume-erase zero    σ                                 = refl
  resume-erase (suc q) (state⁺ es s [])                  = refl
  resume-erase (suc q) (state⁺ es s (item⁺ n δ t e ∷ k)) =
    trans (resume-erase q (advance⁺ es s n δ t e k)) (cong (resume q) (advance-erase es s n δ t e k))

  values-onto : (es fs : List (Entry D)) → values (onto es fs) ≡ onto (values es) (values fs)
  values-onto []             fs = refl
  values-onto ((v , d) ∷ es) fs = values-onto es ((v , d) ∷ fs)

  so-far-erase : (σ : State⁺ D) → values (so-far⁺ σ) ≡ so-far (erase σ)
  so-far-erase (state⁺ es s k) = values-onto es []

  resume⁺-+ : (p q : Nat) (σ : State⁺ D) → resume⁺ q (resume⁺ p σ) ≡ resume⁺ (p + q) σ
  resume⁺-+ zero    q       σ                                 = refl
  resume⁺-+ (suc p) zero    (state⁺ es s [])                  = refl
  resume⁺-+ (suc p) (suc q) (state⁺ es s [])                  = refl
  resume⁺-+ (suc p) q       (state⁺ es s (item⁺ n δ t e ∷ k)) = resume⁺-+ p q (advance⁺ es s n δ t e k)

  ----------------------------------------------------------------------
  -- A list together with a reader of its positions, as one list of entries

  tag : (xs : List A) → ((v : A) → v ∈ xs → D v) → List (Entry D)
  tag []       r = []
  tag (x ∷ xs) r = (x , r x (inl refl)) ∷ tag xs (λ v p → r v (inr p))

  tag-cong : (xs : List A) {r r′ : (v : A) → v ∈ xs → D v} → ((v : A) (p : v ∈ xs) → r v p ≡ r′ v p) → tag xs r ≡ tag xs r′
  tag-cong []       h = refl
  tag-cong (x ∷ xs) h = two (h x (inl refl)) (tag-cong xs (λ v p → h v (inr p)))
    where
    two : {d d′ : D x} {es es′ : List (Entry D)} → d ≡ d′ → es ≡ es′ → _≡_ {A = List (Entry D)} ((x , d) ∷ es) ((x , d′) ∷ es′)
    two refl refl = refl

  tag-++ : (xs ys : List A) (r : (v : A) → v ∈ (xs ++ ys) → D v)
         → tag (xs ++ ys) r ≡ tag xs (λ v p → r v (∈-++ˡ xs p)) ++ tag ys (λ v p → r v (∈-++ʳ xs p))
  tag-++ []       ys r = refl
  tag-++ (x ∷ xs) ys r = cong (_ ∷_) (tag-++ xs ys (λ v p → r v (inr p)))

  -- What is still to come, with the evidence that the search's own `sound` gives.
  found : (n : Nat) (δ : Decisions) (t : Tree A) → ((v : A) → Derivation δ t v → D v) → List (Entry D)
  found n δ t e = tag (answers (search n δ t)) (λ v p → e v (sound n δ t p))

  foundC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → ((v : A) → DerivationC d δ i l r v → D v) → List (Entry D)
  foundC d n δ i l r e = tag (answers (searchC d n δ i l r)) (λ v p → e v (soundC d n δ i l r p))

  rest⁺ : List (Item⁺ D) → List (Entry D)
  rest⁺ []                  = []
  rest⁺ (item⁺ n δ t e ∷ k) = found n δ t e ++ rest⁺ k

  entries : State⁺ D → List (Entry D)
  entries (state⁺ es s k) = onto es (rest⁺ k)

  ----------------------------------------------------------------------
  -- A transition keeps every entry: the value, its evidence and its place

  advance-entries  : (es : List (Entry D)) (s : Status) (n : Nat) (δ : Decisions) (t : Tree A) (e : (v : A) → Derivation δ t v → D v) (k : List (Item⁺ D))
                   → entries (advance⁺ es s n δ t e k) ≡ onto es (found n δ t e ++ rest⁺ k)
  advanceC-entries : (d : Maybe Bool) (es : List (Entry D)) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
                     (e : (v : A) → DerivationC d δ i l r v → D v) (k : List (Item⁺ D))
                   → entries (advanceC⁺ d es s n δ i l r e k) ≡ onto es (foundC d n δ i l r e ++ rest⁺ k)
  advance-entries es s n δ (ret v)        e k = refl
  advance-entries es s n δ (choice i l r) e k = advanceC-entries (decided i δ) es s n δ i l r e k
  advance-entries es s n δ fail           e k = refl
  advanceC-entries (just false) es s n       δ i l r e k = refl
  advanceC-entries (just true)  es s n       δ i l r e k = refl
  advanceC-entries nothing      es s zero    δ i l r e k = refl
  advanceC-entries nothing      es s (suc n) δ i l r e k =
    cong (onto es) (trans (sym (++-assoc (found n _ l (λ v d → e v (inl d))) (found n _ r (λ v d → e v (inr d))) (rest⁺ k))) (cong (_++ rest⁺ k) (sym sides)))
    where
    xs = answers (search n ((i , false) ∷ δ) l)
    ys = answers (search n ((i , true) ∷ δ) r)
    sides : foundC nothing (suc n) δ i l r e ≡ found n _ l (λ v d → e v (inl d)) ++ found n _ r (λ v d → e v (inr d))
    sides = trans (tag-++ xs ys _) (both-lists
      (tag-cong xs (λ v p → cong (λ x → e v (soundJ n δ i l r x)) (to-from (∈-++ xs {ys}) (inl p))))
      (tag-cong ys (λ v p → cong (λ x → e v (soundJ n δ i l r x)) (to-from (∈-++ xs {ys}) (inr p)))))
      where
      both-lists : {a a′ b b′ : List (Entry D)} → a ≡ a′ → b ≡ b′ → a ++ b ≡ a′ ++ b′
      both-lists refl refl = refl

  resume-entries : (q : Nat) (σ : State⁺ D) → entries (resume⁺ q σ) ≡ entries σ
  resume-entries zero    σ                                 = refl
  resume-entries (suc q) (state⁺ es s [])                  = refl
  resume-entries (suc q) (state⁺ es s (item⁺ n δ t e ∷ k)) =
    trans (resume-entries q (advance⁺ es s n δ t e k)) (advance-entries es s n δ t e k)

  start-entries : (n : Nat) (δ : Decisions) (t : Tree A) (e : (v : A) → Derivation δ t v → D v) → entries (start⁺ n δ t e) ≡ found n δ t e
  start-entries n δ t e = ++-[] (found n δ t e)

  -- At any pause the entries so far are the beginning of the final ones.
  prefix⁺ : (q n : Nat) (δ : Decisions) (t : Tree A) (e : (v : A) → Derivation δ t v → D v)
          → so-far⁺ (resume⁺ q (start⁺ n δ t e)) ++ rest⁺ (frontier⁺ (resume⁺ q (start⁺ n δ t e))) ≡ found n δ t e
  prefix⁺ q n δ t e =
    trans (onto-[] (latest⁺ (resume⁺ q (start⁺ n δ t e))) _) (trans (resume-entries q (start⁺ n δ t e)) (start-entries n δ t e))

  ----------------------------------------------------------------------
  -- One occurrence, followed across a pause

  -- The evidence at a position.
  read : (es : List (Entry D)) {v : A} → v ∈ values es → D v
  read ((w , d) ∷ es) (inl p) = subst D p d
  read (_ ∷ es)       (inr x) = read es x

  -- The same position in a list that goes on.
  place : (es fs : List (Entry D)) {v : A} → v ∈ values es → v ∈ values (es ++ fs)
  place (_ ∷ es) fs (inl p) = inl p
  place (_ ∷ es) fs (inr x) = inr (place es fs x)

  place-reads : (es fs : List (Entry D)) {v : A} (x : v ∈ values es) → read (es ++ fs) (place es fs x) ≡ read es x
  place-reads (_ ∷ es) fs (inl p) = refl
  place-reads (_ ∷ es) fs (inr x) = place-reads es fs x

  place-index : (es fs : List (Entry D)) {v : A} (x : v ∈ values es) → index (values (es ++ fs)) (place es fs x) ≡ index (values es) x
  place-index (_ ∷ es) fs (inl p) = refl
  place-index (_ ∷ es) fs (inr x) = cong suc (place-index es fs x)

  place-injective : (es fs : List (Entry D)) {v : A} (x y : v ∈ values es) → place es fs x ≡ place es fs y → x ≡ y
  place-injective (_ ∷ es) fs (inl p) (inl q) h = cong inl (cong (λ { (inl z) → z ; (inr _) → p }) h)
  place-injective (_ ∷ es) fs (inl p) (inr y) ()
  place-injective (_ ∷ es) fs (inr x) (inl q) ()
  place-injective (_ ∷ es) fs (inr x) (inr y) h =
    cong inr (place-injective es fs x y (cong (λ { (inl _) → place es fs x ; (inr z) → z }) h))

  -- The same when the longer list is known by an equation.
  stay : (es : List (Entry D)) {fs gs : List (Entry D)} → es ++ fs ≡ gs → {v : A} → v ∈ values es → v ∈ values gs
  stay es {fs} h {v} x = subst (λ gs → v ∈ values gs) h (place es fs x)

  stay-reads : (es : List (Entry D)) {fs gs : List (Entry D)} (h : es ++ fs ≡ gs) {v : A} (x : v ∈ values es) → read gs (stay es h x) ≡ read es x
  stay-reads es {fs} refl x = place-reads es fs x

  stay-index : (es : List (Entry D)) {fs gs : List (Entry D)} (h : es ++ fs ≡ gs) {v : A} (x : v ∈ values es)
             → index (values gs) (stay es h x) ≡ index (values es) x
  stay-index es {fs} refl x = place-index es fs x

  stay-injective : (es : List (Entry D)) {fs gs : List (Entry D)} (h : es ++ fs ≡ gs) {v : A} (x y : v ∈ values es) → stay es h x ≡ stay es h y → x ≡ y
  stay-injective es {fs} refl x y = place-injective es fs x y

  -- What a run adds is what it finds when the answers before it have been taken away.
  added : (q : Nat) (es : List (Entry D)) (s : Status) (k : List (Item⁺ D))
        → so-far⁺ (state⁺ es s k) ++ so-far⁺ (resume⁺ q (state⁺ [] s k)) ≡ so-far⁺ (resume⁺ q (state⁺ es s k))
  added q es s k = trans (onto-[] es _) (sym (trans (cong (λ xs → onto xs []) (behind q [] es s k)) (onto-behind (latest⁺ (resume⁺ q (state⁺ [] s k))) es [])))
    where
    onto-behind : (xs ys zs : List (Entry D)) → onto (xs ++ ys) zs ≡ onto ys (onto xs zs)
    onto-behind []       ys zs = refl
    onto-behind (x ∷ xs) ys zs = onto-behind xs ys (x ∷ zs)
    behind  : (q : Nat) (fs es : List (Entry D)) (s : Status) (k : List (Item⁺ D))
            → latest⁺ (resume⁺ q (state⁺ (fs ++ es) s k)) ≡ latest⁺ (resume⁺ q (state⁺ fs s k)) ++ es
    behindC : (d : Maybe Bool) (q : Nat) (fs es : List (Entry D)) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
              (e : (v : A) → DerivationC d δ i l r v → D v) (k : List (Item⁺ D))
            → latest⁺ (resume⁺ q (advanceC⁺ d (fs ++ es) s n δ i l r e k)) ≡ latest⁺ (resume⁺ q (advanceC⁺ d fs s n δ i l r e k)) ++ es
    behind zero    fs es s k  = refl
    behind (suc q) fs es s [] = refl
    behind (suc q) fs es s (item⁺ n δ (ret v) e ∷ k)        = behind q ((v , e v refl) ∷ fs) es s k
    behind (suc q) fs es s (item⁺ n δ (choice i l r) e ∷ k) = behindC (decided i δ) q fs es s n δ i l r e k
    behind (suc q) fs es s (item⁺ n δ fail e ∷ k)           = behind q fs es s k
    behindC (just false) q fs es s n       δ i l r e k = behind q fs es s _
    behindC (just true)  q fs es s n       δ i l r e k = behind q fs es s _
    behindC nothing      q fs es s zero    δ i l r e k = behind q fs es cut k
    behindC nothing      q fs es s (suc n) δ i l r e k = behind q fs es s _

  -- From any state, however it was reached.
  carry : (q : Nat) (σ : State⁺ D) {v : A} → v ∈ values (so-far⁺ σ) → v ∈ values (so-far⁺ (resume⁺ q σ))
  carry q σ = stay (so-far⁺ σ) (added q (latest⁺ σ) (seen⁺ σ) (frontier⁺ σ))

  carry-reads : (q : Nat) (σ : State⁺ D) {v : A} (x : v ∈ values (so-far⁺ σ)) → read (so-far⁺ (resume⁺ q σ)) (carry q σ x) ≡ read (so-far⁺ σ) x
  carry-reads q σ = stay-reads (so-far⁺ σ) (added q (latest⁺ σ) (seen⁺ σ) (frontier⁺ σ))

  carry-index : (q : Nat) (σ : State⁺ D) {v : A} (x : v ∈ values (so-far⁺ σ))
              → index (values (so-far⁺ (resume⁺ q σ))) (carry q σ x) ≡ index (values (so-far⁺ σ)) x
  carry-index q σ = stay-index (so-far⁺ σ) (added q (latest⁺ σ) (seen⁺ σ) (frontier⁺ σ))

  ----------------------------------------------------------------------
  -- Between the positions of a list and those of its entries

  untag : (xs : List A) (r : (v : A) → v ∈ xs → D v) {v : A} → v ∈ values (tag xs r) → v ∈ xs
  untag (_ ∷ xs) r (inl p) = inl p
  untag (_ ∷ xs) r (inr x) = inr (untag xs _ x)

  tagged : (xs : List A) (r : (v : A) → v ∈ xs → D v) {v : A} → v ∈ xs → v ∈ values (tag xs r)
  tagged (_ ∷ xs) r (inl p) = inl p
  tagged (_ ∷ xs) r (inr x) = inr (tagged xs _ x)

  tagged-untag : (xs : List A) (r : (v : A) → v ∈ xs → D v) {v : A} (x : v ∈ values (tag xs r)) → tagged xs r (untag xs r x) ≡ x
  tagged-untag (_ ∷ xs) r (inl p) = refl
  tagged-untag (_ ∷ xs) r (inr x) = cong inr (tagged-untag xs _ x)

  untag-tagged : (xs : List A) (r : (v : A) → v ∈ xs → D v) {v : A} (x : v ∈ xs) → untag xs r (tagged xs r x) ≡ x
  untag-tagged (_ ∷ xs) r (inl p) = refl
  untag-tagged (_ ∷ xs) r (inr x) = cong inr (untag-tagged xs _ x)

  read-tag : (xs : List A) (r : (v : A) → v ∈ xs → D v) {v : A} (x : v ∈ values (tag xs r)) → read (tag xs r) x ≡ r v (untag xs r x)
  read-tag (w ∷ xs) r (inl p) = here p
    where
    here : {v : A} (p : w ≡ v) → subst D p (r w (inl refl)) ≡ r v (inl p)
    here refl = refl
  read-tag (_ ∷ xs) r (inr x) = read-tag xs _ x

------------------------------------------------------------------------
-- For any evidence that keeps derivations apart, such as a fixed translation

module Occurrences {A : Set} {D : A → Set} (n : Nat) (δ : Decisions) (t : Tree A)
                   (name : (v : A) → Derivation δ t v → D v)
                   (apart : (v : A) (d d′ : Derivation δ t v) → name v d ≡ name v d′ → d ≡ d′) where

  at-pause : Nat → List (Entry D)
  at-pause q = so-far⁺ (resume⁺ q (start⁺ n δ t name))

  private
    xs = answers (search n δ t)
    reader : (v : A) → v ∈ xs → D v
    reader v p = name v (sound n δ t p)

  -- The position in the finished list.
  final : (q : Nat) {v : A} → v ∈ values (at-pause q) → v ∈ xs
  final q x = untag xs reader (stay (at-pause q) (prefix⁺ q n δ t name) x)

  -- The evidence that the machine gave is that of `sound` at that position.
  final-reads : (q : Nat) {v : A} (x : v ∈ values (at-pause q)) → read (at-pause q) x ≡ name v (sound n δ t (final q x))
  final-reads q x = trans (sym (stay-reads (at-pause q) (prefix⁺ q n δ t name) x)) (read-tag xs reader _)

  -- Also at a pause no occurrence is there twice.
  once : (q : Nat) {v : A} (x y : v ∈ values (at-pause q)) → read (at-pause q) x ≡ read (at-pause q) y → x ≡ y
  once q {v} x y e = stay-injective (at-pause q) (prefix⁺ q n δ t name) x y
    (trans (sym (tagged-untag xs reader _)) (trans (cong (tagged xs reader) same) (tagged-untag xs reader _)))
    where
    same : final q x ≡ final q y
    same = sound-injective n δ t _ _ (apart v _ _ (trans (sym (final-reads q x)) (trans e (final-reads q y))))

  -- Drained and exhausted, it has them all. After a pause or a cut there is no such claim.
  all : (q : Nat) → Drained (erase (resume⁺ q (start⁺ n δ t name))) → Exhausted (status (search n δ t))
      → {v : A} (d : Derivation δ t v) → Σ (v ∈ values (at-pause q)) λ x → read (at-pause q) x ≡ name v d
  all q done e {v} d with complete (searched δ t) n e d
  ... | p , h = there (drained-all (resume⁺ q (start⁺ n δ t name)) done)
    where
    drained-all : (σ : State⁺ D) → Drained (erase σ) → so-far⁺ σ ≡ so-far⁺ σ ++ rest⁺ (frontier⁺ σ)
    drained-all (state⁺ es s [])      _  = sym (++-[] (onto es []))
    drained-all (state⁺ es s (_ ∷ _)) ()
    in-found : read (found n δ t name) (tagged xs reader p) ≡ name v d
    in-found = trans (read-tag xs reader _) (trans (cong (reader v) (untag-tagged xs reader p)) (cong (name v) h))
    back : {es fs : List (Entry D)} → es ≡ fs → (x : v ∈ values fs) → Σ (v ∈ values es) λ y → read es y ≡ read fs x
    back refl x = x , refl
    there : at-pause q ≡ at-pause q ++ rest⁺ (frontier⁺ (resume⁺ q (start⁺ n δ t name))) → Σ (v ∈ values (at-pause q)) λ x → read (at-pause q) x ≡ name v d
    there g with back (trans g (prefix⁺ q n δ t name)) (tagged xs reader p)
    ... | x , f = x , trans f in-found
