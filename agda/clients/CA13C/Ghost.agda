{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13C: which occurrences a client was given. Equal values can't tell. Beside
-- the run a second one is made for the proof only. It is CA11F's labelled machine, and
-- its history has each released answer with its derivation. The client's program and
-- its state know nothing of it: without the labels it is the client's run.
module CA13C.Ghost where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (index; ≤-trans)
open import CA10E.Fuel using (sound-injective; searched; needed)
open import CA11E.Price using (price; paid; bought; price≤need)
open import CA11F.Machine
open import CA11F.Meaning hiding (after)
open import CA11F.Labelled
open import CA13C.Delivery

module _ {A : Set} {D : A → Set} where

  record Ghost : Set where
    constructor ghost
    field
      history : List (List (Entry D))       -- one list for each release
      live    : State⁺ D
  open Ghost public

  emptied⁺ : State⁺ D → State⁺ D
  emptied⁺ (state⁺ es s k) = state⁺ [] s k

  follow : Trace → Ghost → Ghost
  follow []         g           = g
  follow (go q ∷ τ) (ghost h σ) = follow τ (ghost h (resume⁺ q σ))
  follow (take ∷ τ) (ghost h σ) = follow τ (ghost (h ++ (so-far⁺ σ ∷ [])) (emptied⁺ σ))

  ----------------------------------------------------------------------
  -- Without the labels: the releases, one by one, and the state

  chunks : List (List (Entry D)) → List (List A)
  chunks []       = []
  chunks (es ∷ h) = values es ∷ chunks h

  private
    chunks-++ : (h g : List (List (Entry D))) → chunks (h ++ g) ≡ chunks h ++ chunks g
    chunks-++ []       g = refl
    chunks-++ (es ∷ h) g = cong (values es ∷_) (chunks-++ h g)

  live-erase : (τ : Trace) (g : Ghost) → erase (live (follow τ g)) ≡ after τ (erase (live g))
  live-erase []         g           = refl
  live-erase (go q ∷ τ) (ghost h σ) = trans (live-erase τ (ghost h (resume⁺ q σ))) (cong (after τ) (resume-erase q σ))
  live-erase (take ∷ τ) (ghost h σ) = live-erase τ (ghost (h ++ (so-far⁺ σ ∷ [])) (emptied⁺ σ))

  history-erase : (τ : Trace) (g : Ghost) → chunks (history (follow τ g)) ≡ chunks (history g) ++ releases τ (erase (live g))
  history-erase []         g           = sym (++-[] (chunks (history g)))
  history-erase (go q ∷ τ) (ghost h σ) =
    trans (history-erase τ (ghost h (resume⁺ q σ))) (cong (λ ρ → chunks h ++ releases τ ρ) (resume-erase q σ))
  history-erase (take ∷ τ) (ghost h σ) =
    trans (history-erase τ (ghost (h ++ (so-far⁺ σ ∷ [])) (emptied⁺ σ)))
    (trans (cong (_++ later) (chunks-++ h (so-far⁺ σ ∷ [])))
    (trans (++-assoc (chunks h) (values (so-far⁺ σ) ∷ []) later)
           (cong (λ xs → chunks h ++ (xs ∷ later)) (so-far-erase σ))))
    where later = releases τ (emptied (erase σ))

  values-++ : (es fs : List (Entry D)) → values (es ++ fs) ≡ values es ++ values fs
  values-++ []             fs = refl
  values-++ ((v , _) ∷ es) fs = cong (v ∷_) (values-++ es fs)

  flat-erase : (h : List (List (Entry D))) → values (flat h) ≡ flat (chunks h)
  flat-erase []       = refl
  flat-erase (es ∷ h) = trans (values-++ es (flat h)) (cong (values es ++_) (flat-erase h))

  ----------------------------------------------------------------------
  -- The account of the occurrences: no operation changes the whole

  whole : Ghost → List (Entry D)
  whole g = flat (history g) ++ entries (live g)

  private
    flat-snoc : (h : List (List (Entry D))) (es : List (Entry D)) → flat (h ++ (es ∷ [])) ≡ flat h ++ es
    flat-snoc []       es = ++-[] es
    flat-snoc (fs ∷ h) es = trans (cong (fs ++_) (flat-snoc h es)) (sym (++-assoc fs (flat h) es))

  follow-whole : (τ : Trace) (g : Ghost) → whole (follow τ g) ≡ whole g
  follow-whole []         g           = refl
  follow-whole (go q ∷ τ) (ghost h σ) = trans (follow-whole τ (ghost h (resume⁺ q σ))) (cong (flat h ++_) (resume-entries q σ))
  follow-whole (take ∷ τ) (ghost h σ) =
    trans (follow-whole τ (ghost (h ++ (so-far⁺ σ ∷ [])) (emptied⁺ σ)))
    (trans (cong (_++ rest⁺ (frontier⁺ σ)) (flat-snoc h (so-far⁺ σ)))
    (trans (++-assoc (flat h) (so-far⁺ σ) (rest⁺ (frontier⁺ σ)))
           (cong (flat h ++_) (onto-[] (latest⁺ σ) (rest⁺ (frontier⁺ σ))))))

------------------------------------------------------------------------
-- From the start of a search. `name` says what a derivation stands for, such as one
-- of the source, and keeps derivations apart.

module Received {A : Set} {D : A → Set} (n : Nat) (δ : Decisions) (t : Tree A)
                (name : (v : A) → Derivation δ t v → D v)
                (apart : (v : A) (d d′ : Derivation δ t v) → name v d ≡ name v d′ → d ≡ d′) where

  run-of : Trace → Ghost {D = D}
  run-of τ = follow τ (ghost [] (start⁺ n δ t name))

  given : Trace → List (Entry D)
  given τ = flat (history (run-of τ))

  -- The labels are put on beside the run, and what the client has is this without them.
  given-erase : (τ : Trace) → values (given τ) ≡ delivered τ (start n δ t)
  given-erase τ = trans (flat-erase (history (run-of τ))) (cong flat (history-erase τ (ghost [] (start⁺ n δ t name))))

  -- Released, waiting and outstanding occurrences, in the order of the search.
  given-account : (τ : Trace) → given τ ++ entries (live (run-of τ)) ≡ found n δ t name
  given-account τ = trans (follow-whole τ (ghost [] (start⁺ n δ t name))) (start-entries n δ t name)

  private
    xs = answers (search n δ t)
    reader : (v : A) → v ∈ xs → D v
    reader v p = name v (sound n δ t p)

    inside : (τ : Trace) {v : A} → v ∈ delivered τ (start n δ t) → v ∈ values (given τ)
    inside τ {v} = subst (v ∈_) (sym (given-erase τ))

    inside-injective : (τ : Trace) {v : A} (x y : v ∈ delivered τ (start n δ t)) → inside τ x ≡ inside τ y → x ≡ y
    inside-injective τ {v} = by (sym (given-erase τ))
      where
      by : {ys zs : List A} (e : ys ≡ zs) (x y : v ∈ ys) → subst (v ∈_) e x ≡ subst (v ∈_) e y → x ≡ y
      by refl x y h = h

    inside-index : (τ : Trace) {v : A} (x : v ∈ delivered τ (start n δ t)) → index (values (given τ)) (inside τ x) ≡ index (delivered τ (start n δ t)) x
    inside-index τ {v} = by (sym (given-erase τ))
      where
      by : {ys zs : List A} (e : ys ≡ zs) (x : v ∈ ys) → index zs (subst (v ∈_) e x) ≡ index ys x
      by refl x = refl

    untag-index : (ys : List A) (r : (v : A) → v ∈ ys → D v) {v : A} (x : v ∈ values (tag ys r)) → index ys (untag ys r x) ≡ index (values (tag ys r)) x
    untag-index (_ ∷ ys) r (inl p) = refl
    untag-index (_ ∷ ys) r (inr x) = cong suc (untag-index ys _ x)

  -- The label of a position in what the client was given.
  label : (τ : Trace) {v : A} → v ∈ delivered τ (start n δ t) → D v
  label τ x = read (given τ) (inside τ x)

  -- Its place in the list of the search: the same number, and the label is the
  -- search's own `sound` there. So it can be found again from the number alone.
  place-of : (τ : Trace) {v : A} → v ∈ delivered τ (start n δ t) → v ∈ xs
  place-of τ x = untag xs reader (stay (given τ) (given-account τ) (inside τ x))

  place-index′ : (τ : Trace) {v : A} (x : v ∈ delivered τ (start n δ t)) → index xs (place-of τ x) ≡ index (delivered τ (start n δ t)) x
  place-index′ τ x = trans (untag-index xs reader _) (trans (stay-index (given τ) (given-account τ) (inside τ x)) (inside-index τ x))

  label-sound : (τ : Trace) {v : A} (x : v ∈ delivered τ (start n δ t)) → label τ x ≡ name v (sound n δ t (place-of τ x))
  label-sound τ x = trans (sym (stay-reads (given τ) (given-account τ) (inside τ x))) (read-tag xs reader _)

  -- At most once, after any trace.
  at-most-once : (τ : Trace) {v : A} (x y : v ∈ delivered τ (start n δ t)) → label τ x ≡ label τ y → x ≡ y
  at-most-once τ {v} x y e = inside-injective τ x y (stay-injective (given τ) (given-account τ) _ _
    (trans (sym (tagged-untag xs reader _)) (trans (cong (tagged xs reader) same) (tagged-untag xs reader _))))
    where
    same : place-of τ x ≡ place-of τ y
    same = sound-injective n δ t _ _ (apart v _ _ (trans (sym (label-sound τ x)) (trans e (label-sound τ y))))

  -- Only what the fuel pays for, by CA11E's price.
  affordable : (τ : Trace) {v : A} (x : v ∈ delivered τ (start n δ t)) → Σ (Derivation δ t v) λ d → (label τ x ≡ name v d) × (price δ t d ≤ n)
  affordable τ x = sound n δ t (place-of τ x) , label-sound τ x , paid n δ t (place-of τ x)

  -- At the end, each derivation that the fuel pays for is there.
  at-least-once : (τ : Trace) → Settled (after τ (start n δ t)) → {v : A} (d : Derivation δ t v) → price δ t d ≤ n
                → Σ (v ∈ delivered τ (start n δ t)) λ x → label τ x ≡ name v d
  at-least-once τ s {v} d p = let y , h = bought n δ t d p in there y h
    where
    everything : given τ ≡ found n δ t name
    everything = trans (sym (++-[] (given τ)))
      (trans (cong (given τ ++_) (sym (none (live (run-of τ)) (subst Settled (sym (live-erase τ (ghost [] (start⁺ n δ t name)))) s)))) (given-account τ))
      where
      none : (σ : State⁺ D) → Settled (erase σ) → entries σ ≡ []
      none (state⁺ [] s [])      _        = refl
      none (state⁺ [] s (_ ∷ _)) (() , _)
      none (state⁺ (_ ∷ _) s k)  (_ , ())
    back : {es fs : List (Entry D)} → es ≡ fs → (x : v ∈ values fs) → Σ (v ∈ values es) λ y → read es y ≡ read fs x
    back refl x = x , refl
    out : {ys zs : List A} (e : ys ≡ zs) (y : v ∈ ys) → Σ (v ∈ zs) λ x → subst (v ∈_) (sym e) x ≡ y
    out refl y = y , refl
    there : (y : v ∈ xs) → sound n δ t y ≡ d → Σ (v ∈ delivered τ (start n δ t)) λ x → label τ x ≡ name v d
    there y h =
      let z , r = back everything (tagged xs reader y)
          x , i = out (given-erase τ) z
      in x , trans (cong (read (given τ)) i)
             (trans r (trans (read-tag xs reader _) (trans (cong (reader v) (untag-tagged xs reader y)) (cong (name v) h))))

  -- EXACTLY once: one position has the label, and it is the only one.
  ExactlyOnce : Trace → {v : A} → D v → Set
  ExactlyOnce τ {v} e = Σ (v ∈ delivered τ (start n δ t)) λ x → (label τ x ≡ e) × ((y : v ∈ delivered τ (start n δ t)) → label τ y ≡ e → y ≡ x)

  exactly-once : (τ : Trace) → Settled (after τ (start n δ t)) → {v : A} (d : Derivation δ t v) → price δ t d ≤ n → ExactlyOnce τ (name v d)
  exactly-once τ s d p = let x , e = at-least-once τ s d p in x , e , λ y h → at-most-once τ y x (trans h (sym e))

  -- Without a price, when the client reads `exhausted` in the state at the end.
  exactly-once-all : (τ : Trace) → Settled (after τ (start n δ t)) → Exhausted (seen (after τ (start n δ t))) → {v : A} (d : Derivation δ t v) → ExactlyOnce τ (name v d)
  exactly-once-all τ s e d = exactly-once τ s d (≤-trans (price δ t d) _ n (price≤need δ t d) (needed n δ t whole-search))
    where
    whole-search : Exhausted (status (search n δ t))
    whole-search = subst Exhausted (cong status (settled-search τ n δ t s)) e
