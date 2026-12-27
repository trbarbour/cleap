{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A, the queries. `mostly n a` is `a` after `n` choices, unless each of them goes
-- the other way. So it needs `n` decisions to be 0. All that `unquoteDecl` introduces is
-- generated.
module CA25A.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled)
open import CA19F.Package
open import CA19F.HandOver
open import CA20F.Queries using (R-carried)

mostly : Nat → Nat → Nat
mostly zero    a = 0
mostly (suc n) a = a ⁇ mostly n a

nil-or : Nat → Nat
nil-or a = 0 ⁇ a

-- The solver of all draws reads the keys of `x` first, and the sum's solver those of `y`.
late : Nat → Nat → Nat → Pair
late t n a = bind x ⇐ mostly n a inn (bind y ⇐ nil-or a inn settled (minus t (y + (y + x))) (pair x y))

-- The same with `x` twice
late-twice : Nat → Nat → Nat → Pair
late-twice t n a = bind x ⇐ mostly n a inn (bind y ⇐ nil-or a inn settled (minus t (y + (y + (x + x)))) (pair x y))

-- The draws the other way round. Both solvers begin with the keys of `y`.
early : Nat → Nat → Nat → Pair
early t n a = bind y ⇐ nil-or a inn (bind x ⇐ mostly n a inn settled (minus t (y + (y + x))) (pair x y))

-- A draw in front that the sum doesn't use. In `spare` nothing uses it, and in `shown`
-- the answer does.
spare : Nat → Nat → Nat → Pair
spare t n a = bind w ⇐ nil-or 0 inn (bind y ⇐ nil-or a inn (bind x ⇐ mostly n a inn settled (minus t (y + (y + x))) (pair x y)))

shown : Nat → Nat → Nat → Pair
shown t n a = bind w ⇐ nil-or 0 inn (bind y ⇐ nil-or a inn (bind x ⇐ mostly n a inn settled (minus t (y + (y + x))) (pair x w)))

unquoteDecl mostlyᴸ mostlyᴱ R-mostly = certify R-carried (quote mostly) mostlyᴸ mostlyᴱ R-mostly
unquoteDecl nil-orᴸ nil-orᴱ R-nil-or = certify R-mostly (quote nil-or) nil-orᴸ nil-orᴱ R-nil-or
unquoteDecl lateᴸ lateᴱ R-late = certify R-nil-or (quote late) lateᴸ lateᴱ R-late
unquoteDecl late-twiceᴸ late-twiceᴱ R-late-twice = certify R-late (quote late-twice) late-twiceᴸ late-twiceᴱ R-late-twice
unquoteDecl earlyᴸ earlyᴱ R-early = certify R-late-twice (quote early) earlyᴸ earlyᴱ R-early
unquoteDecl spareᴸ spareᴱ R-spare = certify R-early (quote spare) spareᴸ spareᴱ R-spare
unquoteDecl shownᴸ shownᴱ R-shown = certify R-spare (quote shown) shownᴸ shownᴱ R-shown

unquoteDecl late-offer = hand-over R-shown (quote late) late-offer
unquoteDecl late-twice-offer = hand-over R-shown (quote late-twice) late-twice-offer
unquoteDecl early-offer = hand-over R-shown (quote early) early-offer
unquoteDecl spare-offer = hand-over R-shown (quote spare) spare-offer
unquoteDecl shown-offer = hand-over R-shown (quote shown) shown-offer
