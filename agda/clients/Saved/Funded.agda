{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, opened with a credit. This stands beside Saved.Opening, for a client that wants a
-- limit on all the work of coming back to a number, over all moves to another store. It is for one
-- search alone: the credit belongs to one opened text, and other searches don't share it.
--
--   open-funded C limit w q h text    as `open-text`, which judges the text and says why it is
--                                     refused; C transitions may be made again
--   handle e r                        one event: `work n`, `page r` or `move-to h`. What is seen
--                                     stands with the transitions that were charged
--   text-of r                         the text to store, once the search is at its number
--
-- The texts are Saved's, with nothing about a credit. So either way of opening takes what the other
-- has stored. With C the number in the text, one replay is covered and no move.
--
-- What is seen, beside a page and `there`:
--
--   suspended m       m transitions are missing, and there is credit to go on
--   out-of-credit m   m are missing, and there is none. This says nothing of the number
--   no-such-number    the search ended before the number
--   declined T C      a move could cost T, and C are left. It isn't made, and nothing is lost
--
-- New transitions for pages aren't charged. Each page has a limit of its own.
-- What is proved of this is in Saved.FundedRight.
module Saved.Funded where

open import CA23D.Limited public using (Event; work; page; move-to; Shown; answered; there; suspended; out-of-credit; no-such-number)
open import CA24A.Declining public using (Seen; passed; declined)
open import CA24O.Opening public using (Funded; Opened; refused; opened; open-funded; text-of)
open import CA25T.Opening public using (Handled; _charging_and_; handle; see)
