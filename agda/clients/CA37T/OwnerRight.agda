{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37T, the owner of CA37T.Owner is right after any commands to any releases, if each later
-- release is honest about texts without an envelope (CA37I.Releases.Honest):
--
--   `fine`           the commands that gave a text are a history of CA36J, and everything that the
--                    user ever saw, also from commands that failed, is in one layout;
--   `one-reading`    so whoever has the text, the screen and the old layout gets the rows, in order,
--                    of one search that never stopped, and its status;
--   `failed-as-is`   a release that doesn't open the text, or gives none, changes nothing;
--   `restarted`      an owner that begins again in another process is right too, if it gets any text
--                    that this search ever had, and the last number on the screen;
--   `same-layout-after`  the layout stays, so an older text and a newer one name the same.
module CA37T.OwnerRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (cut; answers; status)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping; list)
open import CA22B.Text using (Symbol; itself)
open import CA22M.Client using (Shown)
open import CA22M.Exact using (calls)
open import CA35I.Whole using (pages; rows; last-status; last-number; lines-in; text-in; whole)
open import CA36I.Layouts
open import CA36I.LayoutsRight
open import CA36I.Envelope
open import CA36I.EnvelopeRight
open import CA36J.Stops
open import CA37I.Handing
open import CA37I.Releases using (Honest; refuses; declares; same-are; read-knowing; layout-by)
open import CA37J.Owner using (Held; nothing-yet; holding; Command; command; allowed; is-latest)
open import CA37J.OwnerRight using (starts; went; Went; on; stays)
open import CA37T.Owner
open import Saved.Header using (as-stored; exactly; within; admit; save)
open import Saved.HeaderRight using (own-exactly)
open import Saved.Opening using (owner-of)
open import Saved.Replies using (Reply; reply; begin; go-on)
open Command

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old : Layout) where
  private
    Q = queries-of R
    Line = Shown Row

  Honestly : Release → Set
  Honestly the-old   = ⊤
  Honestly (later P) = Honest R q first old P

  -- What there is after some commands. The screen has the rows of all lines, as they were written.
  record Log : Set where
    constructor log
    field
      was    : Held
      asked  : List Request
      kept   : List Line
      screen : List Sign
  open Log

  add : Log → List Request → Done R q first old → Log
  add g rs (shows l r (just _) now) = log now (asked g ++ rs) (kept g ++ lines-in r) (screen g ++ shown l (rows (lines-in r)))
  add g rs (shows l r nothing now)  = log now (asked g) (kept g) (screen g ++ shown l (rows (lines-in r)))
  add g rs (not-opened _)           = g
  add g rs not-latest               = g

  after-one : Log → Release × Command → Log
  after-one g (v , c) = add g (wanted c) (perform R q first old (was g) v c)

  after-all : Log → List (Release × Command) → Log
  after-all g []       = g
  after-all g (c ∷ cs) = after-all (after-one g c) cs

  nothing-done : Log
  nothing-done = log nothing-yet [] [] []

  -- How a text is stored, with this layout and this text of CA36J
  data Stored (l : Layout) (inner text : List Symbol) : Set where
    sealed-in : text ≡ seal l inner → Stored l inner text
    as-before : text ≡ inner → l ≡ old → Stored l inner text

  record Good (l : Layout) (g : Log) : Set where
    constructor good
    field
      text inner : List Symbol
      number     : Nat
      holds      : was g ≡ holding text number
      stored     : Stored l inner text
      history    : Kept Q q first (asked g) (kept g) inner
      counted    : number ≡ last-number 0 (kept g)
      looks      : screen g ≡ shown l (rows (kept g))

  data Fine (g : Log) : Set where
    not-begun : g ≡ nothing-done → Fine g
    begun-in  : (l : Layout) → Good l g → Fine g

  ----------------------------------------------------------------------

  private
    and-none : {A : Set} (xs : List A) → xs ++ [] ≡ xs
    and-none []       = refl
    and-none (v ∷ vs) = cong (v ∷_) (and-none vs)

    same-itself : (l : Layout) → same-layout l l ≡ true
    same-itself l = itself (layout-code l)

    -- How a release stores a text that it gives
    record Storing (l : Layout) (f : Maybe (List Symbol) → Maybe (List Symbol)) : Set where
      field
        none : f nothing ≡ nothing
        some : (t : List Symbol) → Σ (List Symbol) λ t′ → (f (just t) ≡ just t′) × Stored l t t′

    with-seal : (l : Layout) → Storing l (seal-if l)
    with-seal l = record { none = refl ; some = λ t → seal l t , (refl , sealed-in refl) }

    bare-text : Storing old (λ m → m)
    bare-text = record { none = refl ; some = λ t → t , (refl , as-before refl refl) }

    -- One more command in the layout of the screen
    settled : (l : Layout) {f : Maybe (List Symbol) → Maybe (List Symbol)} → Storing l f
            → (rs : List Request) (os : List Line) (ss : List Sign) (text inner : List Symbol) (n : Nat) → Stored l inner text → Kept Q q first rs os inner → n ≡ last-number 0 os → ss ≡ shown l (rows os)
            → (c : Command) → let r = went-on Q q first (store c) (limit c) inner (allowed (allowance c) n) (wanted c) in
              Good l (add (log (holding text n) rs os ss) (wanted c) (keeping R q first old (holding text n) l r (f (text-in r))))
    settled l {f} way rs os ss text inner n s k i e c = by (went Q q first k i c)
      where
      r  = went-on Q q first (store c) (limit c) inner (allowed (allowance c) n) (wanted c)
      g  = log (holding text n) rs os ss
      given : Maybe (List Symbol) → Log
      given m = add g (wanted c) (keeping R q first old (holding text n) l r m)
      by : Went Q q first inner n rs os c r → Good l (given (f (text-in r)))
      by (on t j k′) = let t′ , (j′ , s′) = Storing.some way t in subst (λ m → Good l (given m)) (sym (trans (cong f j) j′))
        (good t′ t (last-number n (lines-in r)) refl s′ k′ (trans (cong (λ T → last-number T (lines-in r)) i) (sym (number-over 0 os (lines-in r))))
          (trans (cong (_++ shown l (rows (lines-in r))) e) (sym (trans (cong (shown l) (rows-over os (lines-in r))) (shown-over l (rows os) (rows (lines-in r)))))))
      by (stays j quiet) = subst (λ m → Good l (given m)) (sym (trans (cong f j) (Storing.none way)))
        (good text inner n refl s k i (trans (cong (λ vs → ss ++ shown l vs) (Silent.no-rows quiet)) (trans (and-none ss) e)))

    -- What a later release does with a held text: nothing, or it goes on in the layout of the screen
    opens : (l : Layout) (P : Policy) → Honest R q first old P → {text inner : List Symbol} → Stored l inner text → look inner ≡ untagged
          → (f : List Symbol → _) → (Σ Unopened λ why → opened-with P {Q} f (choose P text (look text)) ≡ unopened why)
                                   ⊎ (opened-with P {Q} f (choose P text (look text)) ≡ written-in l (reply Q (f inner)))
    opens l P honest {text} {inner} (sealed-in refl) _ f = by (same-layout (Policy.now P) l) (Policy.if-other P) (cong (λ s → opened-with P f (choose P (seal l inner) s)) (look-sealed l inner))
      where
      Result : Answered P Q → Set
      Result a = (Σ Unopened λ why → a ≡ unopened why) ⊎ (a ≡ written-in l (reply Q (f inner)))
      by : (b : Bool) (other : Other) {a : Answered P Q} → a ≡ opened-with P f (Chosen.if-now P (seal l inner) l inner b other) → Result a
      by true  _            e = inr e
      by false keep-theirs  e = inr e
      by false refuse-other e = inl (_ , e)
    opens l P honest {text} {inner} (as-before refl i) u f = by honest
      where
      a = opened-with P {Q} f (choose P inner (look inner))
      is : (w : Untagged) → Policy.if-untagged P ≡ w → a ≡ opened-with P f (Choose.legacy P inner w)
      is w e = trans (cong (λ s → opened-with P f (choose P inner s)) u) (cong (λ w → opened-with P f (Choose.legacy P inner w)) e)
      by : Honest R q first old P → (Σ Unopened λ why → a ≡ unopened why) ⊎ (a ≡ written-in l (reply Q (f inner)))
      by (refuses e)  = inl (_ , is _ e)
      by (declares e) = inr (trans (is _ e) (cong (λ l → written-in l (reply Q (f inner))) (sym i)))

    -- And what is handed over to the old one
    hands : (l : Layout) {text inner : List Symbol} → Stored l inner text → look inner ≡ untagged
          → (Σ Unopened λ why → hand-over old text ≡ held why) ⊎ ((hand-over old text ≡ handed inner) × (l ≡ old))
    hands l {text} {inner} (sealed-in refl) _ = by (same-layout old l) refl
      where
      is : (b : Bool) → same-layout old l ≡ b → hand-over old (seal l inner) ≡ Hand-over.if-same old (seal l inner) b l inner
      is b e = trans (cong (Hand-over.by old (seal l inner)) (look-sealed l inner)) (cong (λ b → Hand-over.if-same old (seal l inner) b l inner) e)
      by : (b : Bool) → same-layout old l ≡ b → (Σ Unopened λ why → hand-over old (seal l inner) ≡ held why) ⊎ ((hand-over old (seal l inner) ≡ handed inner) × (l ≡ old))
      by true  e = inr (is true e , sym (same-are old l e))
      by false e = inl (_ , is false e)
    hands l (as-before refl i) u = inr (cong (Hand-over.by old _) u , i)

    untagged-in : {rs : List Request} {os : List Line} {inner : List Symbol} → Kept Q q first rs os inner → look inner ≡ untagged
    untagged-in {os = os} k = trans (cong look (its-text Q q first k)) (look-saved (owner-of Q q) first (last-number 0 os))

  ----------------------------------------------------------------------
  -- The layout of a search stays, whatever releases it meets

  same-layout-after-one : {l : Layout} {g : Log} → Good l g → (v : Release) → Honestly v → (c : Command) → Good l (after-one g (v , c))
  same-layout-after-one {l} {log _ rs os ss} now@(good text inner n refl s k i e) v honest c = by (is-latest Q q first (believed c) text)
    where
    g  = log (holding text n) rs os ss
    ws = allowed (allowance c) n
    f  = λ t → go-on (store c) (limit c) as-stored q t (calls ws ++ pages (wanted c))
    opened : (v : Release) → Honestly v → Good l (add g (wanted c) (if-latest R q first old true v c text n))
    opened the-old _ = from (hands l s (untagged-in k))
      where
      from : _ → Good l (add g (wanted c) (by-old R q first old (holding text n) c n (hand-over old text)))
      from (inl (why , j))    = subst (λ a → Good l (add g (wanted c) (by-old R q first old (holding text n) c n a))) (sym j) now
      from (inr (j , refl)) = subst (λ a → Good l (add g (wanted c) (by-old R q first old (holding text n) c n a))) (sym j) (settled l bare-text rs os ss text inner n s k i e c)
    opened (later P) honest = from (opens l P honest s (untagged-in k) f)
      where
      from : _ → Good l (add g (wanted c) (with-envelope R q first old {P} (holding text n) (opened-with P f (choose P text (look text)))))
      from (inl (why , j)) = subst (λ a → Good l (add g (wanted c) (with-envelope R q first old {P} (holding text n) a))) (sym j) now
      from (inr j)         = subst (λ a → Good l (add g (wanted c) (with-envelope R q first old {P} (holding text n) a))) (sym j) (settled l (with-seal l) rs os ss text inner n s k i e c)
    by : (b : Bool) → Good l (add g (wanted c) (if-latest R q first old b v c text n))
    by true  = opened v honest
    by false = now

  private
    first-one : (v : Release) → Honestly v → (c : Command) → Fine (after-one nothing-done (v , c))
    first-one v honest (command h limit a (just _) rs) = not-begun refl
    first-one v honest (command h limit a nothing rs)  = in-release v
      where
      r = began Q q first h rs
      t = fst (starts Q q first h rs)
      e = snd (starts Q q first h rs)
      begins : (l : Layout) {f : Maybe (List Symbol) → Maybe (List Symbol)} → Storing l f → Fine (add nothing-done rs (keeping R q first old nothing-yet l r (f (text-in r))))
      begins l {f} way = let t′ , (j , s) = Storing.some way t in
        begun-in l (subst (λ m → Good l (add nothing-done rs (keeping R q first old nothing-yet l r m))) (sym (trans (cong f e) j)) (good t′ t _ refl s (begun h rs e) refl refl))
      in-release : (v : Release) → Fine (after-one nothing-done (v , command h limit a nothing rs))
      in-release the-old   = begins old bare-text
      in-release (later P) = begins (Policy.now P) (with-seal (Policy.now P))

  Honest-all : List (Release × Command) → Set
  Honest-all []             = ⊤
  Honest-all ((v , _) ∷ cs) = Honestly v × Honest-all cs

  same-layout-after : {l : Layout} {g : Log} → Good l g → (cs : List (Release × Command)) → Honest-all cs → Good l (after-all g cs)
  same-layout-after here []             _        = here
  same-layout-after here ((v , c) ∷ cs) (h , hs) = same-layout-after (same-layout-after-one here v h c) cs hs

  fine-on : {g : Log} → Fine g → (cs : List (Release × Command)) → Honest-all cs → Fine (after-all g cs)
  fine-on f                 []             _        = f
  fine-on (begun-in l here)    cs             hs       = begun-in l (same-layout-after here cs hs)
  fine-on (not-begun refl) ((v , c) ∷ cs) (h , hs) = fine-on (first-one v h c) cs hs

  fine : (cs : List (Release × Command)) → Honest-all cs → Fine (after-all nothing-done cs)
  fine = fine-on (not-begun refl)

  ----------------------------------------------------------------------
  -- What the user has

  private
    names : {l : Layout} {inner text : List Symbol} → Stored l inner text → look inner ≡ untagged → layout-by R q first old (look text) ≡ l
    names {l} {inner} (sealed-in refl) _ = cong (layout-by R q first old) (look-sealed l inner)
    names (as-before refl i)           u = trans (cong (layout-by R q first old) u) (sym i)

  one-reading : {g : Log} → Fine g → {text : List Symbol} {n : Nat} → was g ≡ holding text n
              → (read-knowing R q first old text (screen g) ≡ just (answers (whole Q q first (asked g)))) × (last-status cut (kept g) ≡ status (whole Q q first (asked g)))
  one-reading (not-begun refl) ()
  one-reading {g} (begun-in l (good text inner n j s k i e)) {text′} h = subst Reads (same-text-held (trans (sym j) h)) reads , snd (as-one Q q first k)
    where
    Reads : List Symbol → Set
    Reads t = read-knowing R q first old t (screen g) ≡ just (answers (whole Q q first (asked g)))
    reads : Reads text
    reads = trans (cong (λ l → understood l (screen g)) (names s (untagged-in k))) (trans (cong (understood l) (trans e (cong (shown l) (fst (as-one Q q first k))))) (read-back l _))
    same-text-held : {n n′ : Nat} → holding text n ≡ holding text′ n′ → text ≡ text′
    same-text-held e = cong (λ { (holding t _) → t ; nothing-yet → text }) e

  -- A command without a text to store, for any state
  gave : Done R q first old → Maybe (List Symbol)
  gave (shows _ _ t _) = t
  gave _               = nothing

  failed-as-is : (h : Held) (v : Release) (c : Command) → gave (perform R q first old h v c) ≡ nothing → held-after R q first old h (perform R q first old h v c) ≡ h
  failed-as-is h v c = by (perform R q first old h v c) (made h v c)
    where
    -- Each reply was made by `keeping` from the state
    Made : Held → Done R q first old → Set
    Made h (shows l r t now) = now ≡ next R q first old h r t
    Made h _                 = ⊤
    by : (d : Done R q first old) → Made h d → gave d ≡ nothing → held-after R q first old h d ≡ h
    by (shows l r t now) m e = trans m (cong (next R q first old h r) e)
    by (not-opened _)    _ _ = refl
    by not-latest        _ _ = refl
    from-answer : (h : Held) {P : Policy} (a : Answered P Q) → Made h (with-envelope R q first old h a)
    from-answer h (unopened _)     = tt
    from-answer h (written-in _ _) = refl
    made : (h : Held) (v : Release) (c : Command) → Made h (perform R q first old h v c)
    made nothing-yet     v         (command _ _ _ (just _) _) = tt
    made nothing-yet     the-old   (command _ _ _ nothing _)  = refl
    made nothing-yet     (later P) (command _ _ _ nothing _)  = refl
    made (holding text n) v        c = at-hand (is-latest Q q first (believed c) text) v
      where
      from-hand : (h : Handed) → Made (holding text n) (by-old R q first old (holding text n) c n h)
      from-hand (handed _) = refl
      from-hand (held _)   = tt
      at-hand : (b : Bool) (v : Release) → Made (holding text n) (if-latest R q first old b v c text n)
      at-hand false _         = tt
      at-hand true  the-old   = from-hand (hand-over old text)
      at-hand true  (later P) = from-answer (holding text n) {P} _

  ----------------------------------------------------------------------
  -- In another process

  again : Held → Log → Log
  again h g = log h (asked g) (kept g) (screen g)

  -- `g` is any state of this search, and `seen` is the one that the user saw.
  restarted : {l : Layout} {g seen : Log} (then : Good l g) (now : Good l seen) (limit : Nat) → within limit (strip (Good.text then)) ≡ true
            → Σ Held λ h → (restart R q first old limit (Good.text then) (Good.number now) ≡ just h) × Good l (again h seen)
  restarted {l} {g} {seen} (good text inner n _ s k i e) (good text′ inner′ n′ _ s′ k′ i′ e′) limit w = by s
    where
    o = owner-of Q q
    its-place : inner′ ≡ place R q first old n′
    its-place = trans (its-text Q q first k′) (cong (save o first) (sym i′))
    ours : within limit inner ≡ true → admit limit (exactly first) o inner ≡ _
    ours w = trans (cong (admit limit (exactly first) o) (its-text Q q first k)) (own-exactly limit o first (last-number 0 (kept g)) (subst (λ t → within limit t ≡ true) (its-text Q q first k) w))
    there-again : {t : List Symbol} → Stored l (place R q first old n′) t → Good l (again (holding t n′) seen)
    there-again s = good _ (place R q first old n′) n′ refl s (subst (Kept Q q first (asked seen) (kept seen)) its-place k′) i′ e′
    by : Stored l inner text → Σ Held λ h → (restart R q first old limit text n′ ≡ just h) × Good l (again h seen)
    by (sealed-in refl)   = _ , (trans (cong (Restart.by R q first old limit (seal l inner) n′) (look-sealed l inner))
      (cong (λ a → Restart.if-ours R q first old limit (seal l inner) n′ a (seal l (place R q first old n′))) (ours (trans (cong (λ here → within limit (Strip.by (seal l inner) here)) (sym (look-sealed l inner))) w))) , there-again (sealed-in refl))
    by (as-before refl j) = _ , (trans (cong (Restart.by R q first old limit inner n′) (untagged-in k))
      (cong (λ a → Restart.if-ours R q first old limit inner n′ a (place R q first old n′)) (ours (trans (cong (λ here → within limit (Strip.by inner here)) (sym (untagged-in k))) w))) , there-again (as-before refl j))
