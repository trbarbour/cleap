{-# OPTIONS --safe --cubical-compatible #-}

module CA39I.Right where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Agda.Builtin.Char using (Char)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA36I.Layouts using (Layout)
open import CA36I.Envelope using (Row-queries)
open import CA37J.Owner using (Held; Command)
open import CA37T.Owner
open import CA37T.OwnerRight using (Log; add)
open import CA38J.Lines using (Said; printed-all; same-chars)
open import CA38J.LinesRight using (codes)
open import CA38T.Recorded using (says; History; nothing-so-far; whole-command; stopped; recovers; Recovers)
open import CA38T.Recover using (Recovered; goes-on; stops-at)
open import CA39I.Replay

assoc : (xs ys zs : List Said) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
assoc [] ys zs = refl
assoc (x ∷ xs) ys zs = cong (x ∷_) (assoc xs ys zs)

cancel : (xs : List Said) {ys zs : List Said} → xs ++ ys ≡ xs ++ zs → ys ≡ zs
cancel [] e = e
cancel (x ∷ xs) e = cancel xs (cong (λ { [] → [] ; (_ ∷ ts) → ts }) e)

kept : Recovered → List Said
kept (goes-on ss _ _) = ss
kept (stops-at _) = []

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old l : Layout) where
  private
    G = Log R q first old
    H = History R q first old l
    replay = run R q first old l
    advance = step R q first old l
  open Log using (was)

  owner : (g : G) (rs : List Request) (d : Done R q first old) →
    held-after R q first old (was g) d ≡ was (add R q first old g rs d)
  owner g rs (shows _ _ nothing _) = refl
  owner g rs (shows _ _ (just _) _) = refl
  owner g rs (not-opened _) = refl
  owner g rs not-latest = refl

  record ReplayOf (g : G) (ss : List Said) : Set where
    constructor replayed
    field
      anchor : G
      before : List Said
      genuine : H anchor before
      plan : Plan
      tail-lines : List Said
      split : ss ≡ before ++ tail-lines
      agrees : replay (was anchor) plan ≡ (was g , tail-lines)
  open ReplayOf

  here : {g : G} {ss : List Said} → H g ss → ReplayOf g ss
  here {g} {ss} j = replayed g ss j start [] (unit ss) refl
    where
    unit : (xs : List Said) → xs ≡ xs ++ []
    unit [] = refl
    unit (x ∷ xs) = cong (x ∷_) (unit xs)

  -- Count backwards to the chosen trusted command boundary.
  suffix : (depth : Nat) {g : G} {ss : List Said} → H g ss → ReplayOf g ss
  suffix zero j = here j
  suffix (suc k) nothing-so-far = here nothing-so-far
  suffix (suc k) (whole-command {g} {ss} j v a b c) with suffix k j
  ... | replayed x pre h p ts e w = replayed x pre h (issue p v c complete) (ts ++ lines)
    (trans (cong (_++ lines) e) (assoc pre ts lines))
    (trans (cong (λ s → advance s v c complete) w)
      (cong (λ z → z , ts ++ lines) (owner g (Command.wanted c) d)))
    where
    d = perform R q first old (was g) v c
    lines = says R q first old d
  suffix (suc k) (stopped {g} {ss} j v a b c cs lost out part rest n accepted limit {now} resume-proof) with suffix k j
  ... | replayed x pre h p ts e w = replayed x pre h (issue p v c stop) (ts ++ part)
    (trans (cong (_++ part) e) (assoc pre ts part))
    (trans (cong (λ s → advance s v c stop) w)
      (trans (cong (λ z → choose z , ts ++ prefix (length part) (says R q first old d)) resume-proof)
        (cong (λ ys → now , ts ++ ys)
          (trans (cong (prefix (length part)) order) (takes part (Recovers.lost r))))))
    where
    choose : Maybe Held → Held
    choose nothing = now
    choose (just z) = z
    d = perform R q first old (was g) v c
    stop = interrupted (length part) n
    r = recovers R q first old l j v a b c cs lost out
    same : Recovers.part r ≡ part
    same = cancel ss (cong kept (trans (sym (Recovers.accepted r)) accepted))
    order = trans (Recovers.in-order r) (cong (_++ Recovers.lost r) same)

  module _ {g : G} {ss : List Said} (w : ReplayOf g ss) where
    private
      test = check R q first old l (was (anchor w)) (plan w)
      expected = printed-all l (tail-lines w)
    accepts : test expected ≡ true
    accepts rewrite agrees w = exact expected

    unchanged : (cs : List Char) → test cs ≡ true → codes expected ≡ codes cs
    unchanged cs rewrite agrees w = matches expected cs

    -- Consequently CA38T.Recorded.its-rows and its-end apply to this
    -- reconstructed screen, including every repeated row in its old order.
    reconstructed : before w ++ snd (replay (was (anchor w)) (plan w)) ≡ ss
    reconstructed = trans (cong (λ s → before w ++ snd s) (agrees w)) (sym (split w))
