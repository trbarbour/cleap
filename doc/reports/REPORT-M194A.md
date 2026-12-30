# Report M194A: the message names both searches

This puts step M194's words into `#logic_neg_find`, by Tim's choice "Name both searches" of 30 December 2026 (14:41 UTC). Base: main d87f6f04e with step M193A. Rules fixed before the run: `scripts/m194a/PROTOCOL.md`. Records: `scripts/m194a/data`; tables: `scripts/m194a/summary.txt`.

## Result

Where neither search has an answer, the message names both, with the limits that each one reached and their values, or it says why there was no second one:

> since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)

Before, it was "since the fast search reached one of its own limits". @RESULT@

## 1. What changed

- **`M194Stops.look` is the command's search now.** It gives an answer or the reasons of both searches (`Except Stops Answer`), so there is no open search without its reasons, and no answer with some. `look_same`: the answer is step M182's, so no answer changes.
- **`NegFind.Why.searches`** has the reasons as a value. All messages that say why the table was asked get the new words from it: the plain one, the one for an alternative, and the one where the table stops too.
- The words are in `M194Words`, below `NegFindParts`. The limits that are shown are those that the search had, and not a second copy of the numbers.
- Step M194's private copy of the command is gone. Step M186's copy uses the new search too.

## 2. Replies

Step M194's requests, asked of the command itself, letter for letter against that step's record of its copy:

@TABLE@

In the tests five messages of steps M135B, M144, M178, M181 and M190 have the new words. @GUIDES@ In each the reason is all that changed.

## 3. Limits

- `(changing := x)` has words of its own for a direction that is open: "the fast search reached one of its own limits". There the reason comes from one search out of many, and step M194 left it alone.
- **A limit that is named isn't always the one that a user would have to raise** (step M194, section 4), and these limits have no option.
- `#m144_find` and other studies that search only once keep the old words.
