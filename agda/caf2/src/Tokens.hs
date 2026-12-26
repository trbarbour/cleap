-- The builtins that a source asks for without naming them, by the tokens that Agda's lexer found in it. Agda keeps the kinds
-- of all tokens in the interface, also those of private definitions that it drops from there because nothing uses them
-- (doc/reports/REPORT-CAF10.md). Reader.hs takes the tokens from an interface.
module Tokens (Kind (..), Use (..), uses, builtin, phrase) where

import Control.Monad (foldM)
import Data.Char (isDigit)
import Data.List (isPrefixOf)

-- | The kinds of token that matter here, by Agda's names. A character is a String for Agda, and a bracket is a Symbol.
data Kind = Number | String | Keyword | Symbol
  deriving (Eq, Show)

data Use = Natural | Decimal | Character | Text | Quote | QuoteTerm | WithIn
  deriving (Eq, Ord, Show, Read, Enum, Bounded)

-- | The builtin that Agda needs for it, by Agda's name.
builtin :: Use -> String
builtin u = case u of
  Natural   -> "NATURAL"
  Decimal   -> "FLOAT"
  Character -> "CHAR"
  Text      -> "STRING"
  Quote     -> "QNAME"
  QuoteTerm -> "AGDATERM"
  WithIn    -> "EQUALITY"

phrase :: Use -> String
phrase u = case u of
  Natural   -> "a number"
  Decimal   -> "a decimal number"
  Character -> "a character"
  Text      -> "a text"
  Quote     -> "`quote`"
  QuoteTerm -> "`quoteTerm`"
  WithIn    -> "`with … in`"

-- | What the tokens of one source ask for, each with its place. They come in the order of the source, with the text of each. An
-- error if a text can't be of its kind, or if a bracket has no partner: then the tokens aren't those of this source.
--
-- Two kinds of literal ask for nothing: the number of a fixity, and the text of a warning that a pragma attaches to a name or
-- to the module.
uses :: Show place => [(place, Kind, String)] -> Either String [(place, Use)]
uses = go ([], [])
  where
    -- The first argument has the keywords `let` and `with` that are still open, the last one first: those since the last open
    -- bracket, and a list for each bracket around it. An `in` belongs to the last keyword in its bracket, and after `with` it
    -- asks for the equality. One `with` can have several, as in `with x in p | y in q`. A `let` in a `do` has no `in`; but within
    -- the expressions of a `with` Agda's grammar allows a `do` or a `let` in brackets only, and the bracket's end closes it.
    go (_, outer) [] | null outer = Right []
                     | otherwise  = Left "a bracket has no end"
    go open@(here, outer) ((at, kind, text) : rest) = case kind of
      Number | not (isNumber text)            -> strange
             | isDecimal text                 -> found Decimal
             | otherwise                      -> found Natural
      String | "'" `isPrefixOf` text          -> found Character
             | "\"" `isPrefixOf` text         -> found Text
             | otherwise                      -> strange
      Symbol                                  -> maybe strange (`go` rest) (foldM bracket open text)
      Keyword
        | text `elem` ["infix", "infixl", "infixr"], (_, Number, _) : rest' <- rest -> go open rest'
        | "WARNING_ON_" `isPrefixOf` text, (_, String, _) : rest' <- rest           -> go open rest'
        | text == "quote"                     -> found Quote
        | text == "quoteTerm"                 -> found QuoteTerm
        | text `elem` ["let", "with"]         -> go (text : here, outer) rest
        | text == "in", "let" : before <- here -> go (before, outer) rest
        | text == "in", "with" : _ <- here    -> found WithIn
        | otherwise                           -> go open rest
      where
        found u = ((at, u) :) <$> go open rest
        strange = Left ("no " ++ show kind ++ " at " ++ show at ++ ": " ++ show (take 20 text))
    -- A symbol can have two of them, as in `{{`. That the kinds fit is the parser's business.
    bracket (here, outer) c
      | c `elem` "({⦃⦇"                      = Just ([], here : outer)
      | c `elem` ")}⦄⦈", before : more <- outer = Just (before, more)
      | c `elem` ")}⦄⦈"                      = Nothing
      | otherwise                             = Just (here, outer)
    isNumber t = case dropWhile (== '-') t of c : _ -> isDigit c; _ -> False
    isDecimal t = any (`elem` ".eE") t && not (any (`isPrefixOf` dropWhile (== '-') t) ["0x", "0X"])
