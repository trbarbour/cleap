module Text (splitOn, replaceAll, trim) where

import Data.Char (isSpace)
import Data.List (dropWhileEnd, stripPrefix)

splitOn :: Char -> String -> [String]
splitOn c s = case break (== c) s of
  (a, _ : rest) -> a : splitOn c rest
  (a, [])       -> [a]

replaceAll :: String -> String -> String -> String
replaceAll "" _ s = s
replaceAll old new s = go s
  where go "" = ""
        go t@(c : cs) = maybe (c : go cs) ((new ++) . go) (stripPrefix old t)

trim :: String -> String
trim = dropWhileEnd isSpace . dropWhile isSpace
