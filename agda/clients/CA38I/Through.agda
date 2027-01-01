{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38I, what a user sees of one command of CA37T.Owner if its output ends early.
--
-- A command decides first how it is answered (`way`), and then goes through its calls and pages one
-- after the other (`through`, `perform-is`). Each call or page shows one line. So
--
--   `cut-short`   the first k lines of a command are all the lines of a command with its first k
--                 calls and pages. This holds for any state, release and command, also one that fails;
--   `quiet`       a command that gives no text shows no row, no number and no status.
module CA38I.Through where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA21A.Counting using (reply-in; more-counted-in)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Client; checking; ready; refused; Event; allow; page; move-to; Shown; verdict)
open import CA22M.Exact using (calls)
open import CA35I.Whole using (pages; lines-of; end-of; lines-in; text-in)
open import CA36I.Layouts using (Layout; Row)
open import CA36I.Envelope
open import CA36J.Stops using (Silent; silent-then; silent-none)
open import CA37I.Handing
open import CA37J.Owner using (Held; nothing-yet; holding; Allowance; given; Command; command; allowed; is-latest)
open import CA37T.Owner
open import Saved.Header using (as-stored)
open import Saved.Opening using (Queries; Running; _with-first_; Stepped; _and_; refused; opened; handle; text-of; open-text)
open import Saved.Replies using (Asked; Reply; begin; go-on; reply; run-on)

take : {A : Set} → Nat → List A → List A
take zero    _        = []
take (suc k) []       = []
take (suc k) (a ∷ as) = a ∷ take k as

private
  no-more : {A : Set} (k : Nat) → take {A} k [] ≡ []
  no-more zero    = refl
  no-more (suc k) = refl

------------------------------------------------------------------------
-- Any events to any running search

-- Calls and pages. A search isn't moved to another store here.
Plain : List Event → Set
Plain []               = ⊤
Plain (move-to _ ∷ es) = ⊥
Plain (_ ∷ es)         = Plain es

module _ (Q : Queries) where
  open Queries Q

  cut-run : {q : Query} (k : Nat) (es : List Event) (r : Running Q q) → take k (lines-of (run-on Q es r)) ≡ lines-of (run-on Q (take k es) r)
  cut-run zero    es       r = refl
  cut-run (suc k) []       r = refl
  cut-run (suc k) (e ∷ es) r with handle Q e r
  ... | o and r′ = cong (o ∷_) (cut-run k es r′)

  private
    Has-text : {q : Query} → Running Q q → Set
    Has-text r = Σ (List Symbol) λ t → text-of Q r ≡ just t

    -- After one event: either the line says nothing about rows, or there is a text now.
    Calm : {q : Query} → Stepped Q q → Set
    Calm (o and r) = Silent (o ∷ []) ⊎ Has-text r

    Still : {q : Query} → Stepped Q q → Set
    Still (_ and r) = Has-text r

    verdict-calm : (c : Client Answer) → Silent (verdict c ∷ [])
    verdict-calm (checking _ _ _ _) = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }
    verdict-calm (ready _ _ _)      = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }
    verdict-calm refused            = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }

    calm : {q : Query} (e : Event) (es : List Event) → Plain (e ∷ es) → (r : Running Q q) → Calm (handle Q e r)
    calm (allow w)   es _ (checking h T m x with-first f) = inl (verdict-calm _)
    calm (allow w)   es _ (ready h T x with-first f)      = inl (verdict-calm (ready h T x))
    calm (allow w)   es _ (refused with-first f)          = inl (verdict-calm refused)
    calm (page r)    es _ (checking h T m x with-first f) = inl (verdict-calm (checking h T m x))
    calm (page r)    es _ (ready h T x with-first f) with more-counted-in h r x
    ... | reply-in _ _ _ = inr (_ , refl)
    calm (page r)    es _ (refused with-first f)          = inl (verdict-calm refused)
    calm (move-to h) es ()

    still : {q : Query} (e : Event) (es : List Event) → Plain (e ∷ es) → (r : Running Q q) → Has-text r → Still (handle Q e r)
    still (allow w)   es _ (ready h T x with-first f) _ = _ , refl
    still (page r)    es _ (ready h T x with-first f) _ with more-counted-in h r x
    ... | reply-in _ _ _ = _ , refl
    still (move-to h) es ()
    still _           es _ (checking _ _ _ _ with-first _) (_ , ())
    still _           es _ (refused with-first _)          (_ , ())

    the-rest : (e : Event) (es : List Event) → Plain (e ∷ es) → Plain es
    the-rest (allow _)   es p = p
    the-rest (page _)    es p = p
    the-rest (move-to _) es ()

    at-the-end : {q : Query} (es : List Event) → Plain es → (r : Running Q q) → Has-text r → Σ (List Symbol) λ t → end-of (run-on Q es r) ≡ just t
    at-the-end []       _ r h = h
    at-the-end (e ∷ es) p r h with handle Q e r | still e es p r h
    ... | o and r′ | h′ = at-the-end es (the-rest e es p) r′ h′

    not-both : {m : Maybe (List Symbol)} {t : List Symbol} {A : Set} → m ≡ just t → m ≡ nothing → A
    not-both refl ()

  quiet-run : {q : Query} (es : List Event) → Plain es → (r : Running Q q) → end-of (run-on Q es r) ≡ nothing → Silent (lines-of (run-on Q es r))
  quiet-run []       _ r _ = silent-none
  quiet-run (e ∷ es) p r n with handle Q e r | calm e es p r
  ... | o and r′ | inl s = silent-then o s (quiet-run es (the-rest e es p) r′ n)
  ... | o and r′ | inr h = not-both (snd (at-the-end es (the-rest e es p) r′ h)) n

------------------------------------------------------------------------
-- The calls and pages of a command

events : List Nat → List Request → List Event
events ws rs = calls ws ++ pages rs

take-pages : (k : Nat) (rs : List Request) → take k (pages rs) ≡ pages (take k rs)
take-pages zero    rs       = refl
take-pages (suc k) []       = refl
take-pages (suc k) (r ∷ rs) = cong (page r ∷_) (take-pages k rs)

length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ as) = suc (length as)

take-events : (k : Nat) (ws : List Nat) (rs : List Request) → take k (events ws rs) ≡ events (take k ws) (take (k - length ws) rs)
take-events zero    []       rs = refl
take-events zero    (w ∷ ws) rs = refl
take-events (suc k) []       rs = take-pages (suc k) rs
take-events (suc k) (w ∷ ws) rs = cong (allow w ∷_) (take-events k ws rs)

plain : (ws : List Nat) (rs : List Request) → Plain (events ws rs)
plain []       []       = tt
plain []       (r ∷ rs) = plain [] rs
plain (w ∷ ws) rs       = plain ws rs

-- The command with the first k calls and pages of this one
shorter : Nat → Held → Command → Command
shorter k nothing-yet   (command h limit a b rs) = command h limit a b (take k rs)
shorter k (holding _ n) (command h limit a b rs) = command h limit (given (take k (allowed a n))) b (take (k - length (allowed a n)) rs)

events-of : Held → Command → List Event
events-of nothing-yet   c = pages (Command.wanted c)
events-of (holding _ n) c = events (allowed (Command.allowance c) n) (Command.wanted c)

fewer-events : (k : Nat) (h : Held) (c : Command) → events-of h (shorter k h c) ≡ take k (events-of h c)
fewer-events k nothing-yet   (command h limit a b rs) = sym (take-pages k rs)
fewer-events k (holding _ n) (command h limit a b rs) = sym (take-events k (allowed a n) rs)

plain-of : (h : Held) (c : Command) → Plain (events-of h c)
plain-of nothing-yet   c = plain [] (Command.wanted c)
plain-of (holding _ n) c = plain (allowed (Command.allowance c) n) (Command.wanted c)

------------------------------------------------------------------------
-- One command of the owner

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old : Layout) where
  private
    Q = queries-of R
    D = Done R q first old

  lines-shown : D → List (Shown Row)
  lines-shown (shows _ r _ _) = lines-in r
  lines-shown (not-opened _)  = []
  lines-shown not-latest      = []

  layout-shown : D → Maybe Layout
  layout-shown (shows l _ _ _) = just l
  layout-shown (not-opened _)  = nothing
  layout-shown not-latest      = nothing

  text-given : D → Maybe (List Symbol)
  text-given (shows _ _ t _) = t
  text-given (not-opened _)  = nothing
  text-given not-latest      = nothing

  data Opening : Set where
    from-start : Keeping → Opening
    from-text  : Keeping → (limit : Nat) → List Symbol → Opening

  ask : Opening → List Event → Asked Q
  ask (from-start h)        es = begin h first q es
  ask (from-text h limit t) es = go-on h limit as-stored q t es

  data Stores : Set where
    as-it-is : Stores
    sealed-in : Layout → Stores

  stored : Stores → Maybe (List Symbol) → Maybe (List Symbol)
  stored as-it-is      m = m
  stored (sealed-in l) m = seal-if l m

  data Way : Set where
    refuses : Maybe Unopened → Way                   -- `nothing` if another text was named
    asks    : Layout → Stores → Opening → Way

  way-opened : {P : Policy} → Keeping → (limit : Nat) → Choice → Way
  way-opened h limit (not-opened why) = refuses (just why)
  way-opened h limit (open-as l t)    = asks l (sealed-in l) (from-text h limit t)

  way-handed : Keeping → (limit : Nat) → Handed → Way
  way-handed h limit (handed t) = asks old as-it-is (from-text h limit t)
  way-handed h limit (held why) = refuses (just why)

  way-if : Bool → Release → Keeping → (limit : Nat) → List Symbol → Way
  way-if false _         h limit text = refuses nothing
  way-if true  the-old   h limit text = way-handed h limit (hand-over old text)
  way-if true  (later P) h limit text = way-opened {P} h limit (choose P text (look text))

  way : Held → Release → Keeping → (limit : Nat) → Maybe (List Symbol) → Way
  way nothing-yet      _         h limit (just _) = refuses nothing
  way nothing-yet      the-old   h limit nothing  = asks old as-it-is (from-start h)
  way nothing-yet      (later P) h limit nothing  = asks (Policy.now P) (sealed-in (Policy.now P)) (from-start h)
  way (holding text n) v         h limit b        = way-if (is-latest Q q first b text) v h limit text

  through : Held → Way → List Event → D
  through was (refuses nothing)    es = not-latest
  through was (refuses (just why)) es = not-opened why
  through was (asks l s o)         es = keeping R q first old was l (reply Q (ask o es)) (stored s (text-in (reply Q (ask o es))))

  private
    way-of : Held → Release → Command → Way
    way-of was v (command h limit _ b _) = way was v h limit b

  perform-is : (was : Held) (v : Release) (c : Command) → perform R q first old was v c ≡ through was (way-of was v c) (events-of was c)
  perform-is nothing-yet      the-old   (command h limit a (just _) rs) = refl
  perform-is nothing-yet      (later P) (command h limit a (just _) rs) = refl
  perform-is nothing-yet      the-old   (command h limit a nothing rs)  = refl
  perform-is nothing-yet      (later P) (command h limit a nothing rs)  = refl
  perform-is (holding text n) v         (command h limit a b rs)        = by (is-latest Q q first b text) v
    where
    c = command h limit a b rs
    es = events (allowed a n) rs
    from-handed : (t : Handed) → by-old R q first old (holding text n) c n t ≡ through (holding text n) (way-handed h limit t) es
    from-handed (handed t) = refl
    from-handed (held why) = refl
    from-opened : (P : Policy) (d : Choice) → with-envelope R q first old {P} (holding text n) (opened-with P (λ t → go-on h limit as-stored q t es) d) ≡ through (holding text n) (way-opened {P} h limit d) es
    from-opened P (not-opened why) = refl
    from-opened P (open-as l t)    = refl
    by : (b : Bool) (v : Release) → if-latest R q first old b v c text n ≡ through (holding text n) (way-if b v h limit text) es
    by false v         = refl
    by true  the-old   = from-handed (hand-over old text)
    by true  (later P) = from-opened P (choose P text (look text))

  ----------------------------------------------------------------------

  private
    cut-reply : (k : Nat) (o : Opening) (es : List Event) → take k (lines-in (reply Q (ask o es))) ≡ lines-in (reply Q (ask o (take k es)))
    cut-reply k (from-start h)        es = cut-run Q k es _
    cut-reply k (from-text h limit t) es with open-text Q limit as-stored q h t
    ... | refused _ = no-more k
    ... | opened r  = cut-run Q k es r

    cut-through : (k : Nat) (was : Held) (w : Way) (es : List Event) → take k (lines-shown (through was w es)) ≡ lines-shown (through was w (take k es))
    cut-through k was (refuses nothing)    es = no-more k
    cut-through k was (refuses (just why)) es = no-more k
    cut-through k was (asks l s o)         es = cut-reply k o es

    same-way : (k : Nat) (was : Held) (v : Release) (c : Command) → way-of was v (shorter k was c) ≡ way-of was v c
    same-way k nothing-yet   v c = refl
    same-way k (holding _ _) v c = refl

  cut-short : (k : Nat) (was : Held) (v : Release) (c : Command) → take k (lines-shown (perform R q first old was v c)) ≡ lines-shown (perform R q first old was v (shorter k was c))
  cut-short k was v c = trans (cong (λ d → take k (lines-shown d)) (perform-is was v c)) (trans (cut-through k was (way-of was v c) (events-of was c))
    (sym (trans (cong lines-shown (perform-is was v (shorter k was c))) (trans (cong (λ w → lines-shown (through was w (events-of was (shorter k was c)))) (same-way k was v c))
      (cong (λ es → lines-shown (through was (way-of was v c) es)) (fewer-events k was c))))))

  -- And in the same layout
  cut-layout : (k : Nat) (was : Held) (v : Release) (c : Command) → layout-shown (perform R q first old was v c) ≡ layout-shown (perform R q first old was v (shorter k was c))
  cut-layout k was v c = trans (cong layout-shown (perform-is was v c)) (trans (any-events (way-of was v c) (events-of was c) (events-of was (shorter k was c)))
    (sym (trans (cong layout-shown (perform-is was v (shorter k was c))) (cong (λ w → layout-shown (through was w (events-of was (shorter k was c)))) (same-way k was v c)))))
    where
    any-events : (w : Way) (es es′ : List Event) → layout-shown (through was w es) ≡ layout-shown (through was w es′)
    any-events (refuses nothing)    es es′ = refl
    any-events (refuses (just why)) es es′ = refl
    any-events (asks l s o)         es es′ = refl

  private
    bare-none : (s : Stores) {m : Maybe (List Symbol)} → stored s m ≡ nothing → m ≡ nothing
    bare-none as-it-is      n                    = n
    bare-none (sealed-in l) {nothing} _ = refl
    bare-none (sealed-in l) {just _}  ()

    quiet-reply : (o : Opening) (es : List Event) → Plain es → text-in (reply Q (ask o es)) ≡ nothing → Silent (lines-in (reply Q (ask o es)))
    quiet-reply (from-start h)        es p n = quiet-run Q es p _ n
    quiet-reply (from-text h limit t) es p n with open-text Q limit as-stored q h t
    ... | refused _ = silent-none
    ... | opened r  = quiet-run Q es p r n

    quiet-through : (was : Held) (w : Way) (es : List Event) → Plain es → text-given (through was w es) ≡ nothing → Silent (lines-shown (through was w es))
    quiet-through was (refuses nothing)    es p n = silent-none
    quiet-through was (refuses (just why)) es p n = silent-none
    quiet-through was (asks l s o)         es p n = quiet-reply o es p (bare-none s n)

  quiet : (was : Held) (v : Release) (c : Command) → text-given (perform R q first old was v c) ≡ nothing → Silent (lines-shown (perform R q first old was v c))
  quiet was v c n with perform R q first old was v c | perform-is was v c
  ... | _ | refl = quiet-through was (way-of was v c) (events-of was c) (plain-of was c) n
