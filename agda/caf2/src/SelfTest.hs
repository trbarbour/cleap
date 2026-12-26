{-# LANGUAGE LambdaCase #-}
-- Are the two tools closed against bad input? The classifier is tried on the recorded evidence with every record in turn
-- taken out, repeated or changed. The root checker is tried on copies of the pilot, each with one change far below its root.
module SelfTest (classifierTests, rootTests, tokenTests) where

import Control.Monad (forM)
import Data.List (isInfixOf, isPrefixOf)
import qualified Data.Map.Strict as Map
import System.Directory (createDirectory)
import System.FilePath ((</>))

import Classify
import Evidence
import Roots
import Text (replaceAll)
import Tokens

type Test = (String, Either String ())

expect :: String -> Bool -> String -> Test
expect name ok why = (name, if ok then Right () else Left why)

-- | classifierTests <recorded evidence> <recorded verdicts>
classifierTests :: String -> String -> [Test]
classifierTests evidence verdicts = case (readLog evidence, classify evidence) of
  (Right (compilers, records), Right findings) ->
    let
      count = length records
      put :: Int -> (Record -> [Record]) -> [[Record]]
      put n f = [if i == n then f r else [r] | (i, r) <- zip [0 ..] records]
      relog = showLog compilers . concat
      refused = either (const True) (const False)
      -- All that depends on the record is undecided, and nothing else changes.
      onlyItsOwn r text = case classify text of
        Left _ -> False
        Right after -> and
          [ if touched r f then (case verdict g of Inconclusive _ -> True; _ -> False) else f == g
          | (f, g) <- zip findings after ] && length after == length findings
      touched r f = on f == compiler r && under f == policy r && (case case_ r of Bad d -> d == about f; Good _ -> True)
      each :: String -> (Int -> Record -> Maybe String) -> Test
      each name change = eachOf name (\ n r -> maybe [] pure (change n r))
      eachOf :: String -> (Int -> Record -> [String]) -> Test
      eachOf name change = expect (name ++ ", in turn at " ++ show (length tried) ++ " places")
          (not (null tried) && null bad) ("not noticed at " ++ unlines (map describe (take 5 bad)))
        where tried = [(n, r, text) | (n, r) <- zip [0 ..] records, text <- change n r]
              bad = [r | (_, r, text) <- tried, not (onlyItsOwn r text)]
      describe r = unwords [compiler r, show (policy r), caseName (case_ r), show (stage r)]
      -- One result is changed, and what comes after it is made to fit a failure there.
      with n r new = Just (relog (put' n r new))
      put' :: Int -> Record -> Result -> [[Record]]
      put' n r new = [ if i == n then [r { result = new }]
                       else if fails new && same r r' && stage r' > stage r then [r' { result = NotReached (stage r) }] else [r']
                     | (i, r') <- zip [0 ..] records ]
      fails = \case Exit 0 _ -> False; _ -> True
      same a b = (compiler a, policy a, case_ a) == (compiler b, policy b, case_ b)
      reached r = case result r of Exit _ _ -> True; _ -> False
      output' r = case result r of Exit _ o -> o; _ -> ""
      exit' r = case result r of Exit e _ -> e; _ -> 0
      altered old new n r | reached r, old `isInfixOf` output' r = with' n r (replaceAll old new (output' r)) | otherwise = Nothing
      with' n r o = Just (relog (put n (const [r { result = Exit (exit' r) o }])))
      with'' n r ls = relog (put n (const [r { result = Exit (exit' r) (unlines ls) }]))
      without n = refused (classify (relog (put n (const []))))
    in
    [ expect "the recorded evidence gives the recorded verdicts" (unlines (map showFinding findings) == verdicts) "it gives others"
    , expect ("a record is missing, each of " ++ show count) (and [without n | n <- [0 .. count - 1]]) "not noticed"
    , expect ("a record is there twice, each of " ++ show count) (and [refused (classify (relog (put n (\ r -> [r, r])))) | n <- [0 .. count - 1]]) "not noticed"
    , expect ("the log stops early, after each of its lines") (and [refused (classify (unlines (take n (lines evidence)))) | n <- [0 .. count + 1]]) "not noticed"
    , expect "the log stops within its last line" (refused (classify (init evidence))) "not noticed"
    , expect "the log is empty" (refused (classify "")) "not noticed"
    , expect "a compiler was asked for, and nothing is recorded" (refused (classify (showLog (compilers ++ ["other"]) records))) "not noticed"
    , expect "a compiler wasn't asked for" (refused (classify (showLog (take 1 compilers) records)) || length compilers == 1) "not noticed"
    , expect "a compiler is named twice" (refused (classify (showLog (compilers ++ take 1 compilers) records))) "not noticed"
    , expect "a case is unknown" (refused (classify (replaceAll "\tFaceDistinct\t" "\tFaceSame\t" evidence))) "not noticed"
    , each "another error" $ \ n r -> if stage r `elem` [Source, Claim, Check] && reached r then with n r (Exit 42 "$DIR/Prelude.agda:9.1-2: error: [ParseError]\n") else Nothing
    , each "the right error at another line" $ \ n r -> if exit' r == 42 then altered ".agda:1" ".agda:7" n r else Nothing
    , each "the right error, and a second one" $ \ n r -> if exit' r == 42 then with' n r (output' r ++ "$DIR/Prelude.agda:9.1-2: error: [ParseError]\n") else Nothing
    , each "a crash" $ \ n r -> if reached r then with n r (Exit 154 "An internal error has occurred.\n") else Nothing
    , each "a kill by a signal, after the right output" $ \ n r -> if reached r then with n r (Exit (-9) (output' r)) else Nothing
    , each "empty output" $ \ n r -> if reached r then with' n r "" else Nothing
    , each "no attempt, and no failure before it" $ \ n r -> if reached r && exit' r == 0 then with n r (NotReached Source) else Nothing
    , each "an attempt after a failure" $ \ n r -> if reached r then Nothing else Just (relog (put n (const [r { result = Exit 0 "" }])))
    , each "the other Boolean" $ \ n r -> if stage r == Run then with' n r (if output' r == "true\n" then "false\n" else "true\n") else Nothing
    , each "an unknown Cubical mode" $ altered " Full " " Partial "
    , each "a known mode, but not the module's" $ altered " Full False " " Erased False "
    , each "a module without --safe" $ altered "Prelude True" "Prelude False"
    , each "a module that isn't expected" $ altered "Prelude True" "Postlude True"
    , eachOf "a module's line is missing" $ \ n r -> [with'' n r (take k ls ++ drop (k + 1) ls) | stage r == Modes, reached r, let ls = lines (output' r), k <- [0 .. length ls - 1]]
    , eachOf "a module's line is there twice" $ \ n r -> [with'' n r (l : ls) | stage r == Modes, reached r, let ls = lines (output' r), l <- ls]
    , each "a module of another case" $ \ n r -> if stage r == Modes && reached r && not ("GlueSmall " `isInfixOf` output' r)
        then Just (with'' n r (("GlueSmall True Full False " ++ unwords [show (policy r == Strict), show (policy r == Strict)] ++ " []") : lines (output' r))) else Nothing
    , each "the other policy for warnings" $ \ n r -> if stage r == Modes then case policy r of
        Strict     -> altered " True True []" " False False []" n r
        Diagnostic -> altered " False False []" " True True []" n r else Nothing
    , each "a warning was given" $ altered " []" " [\"UnsupportedIndexedMatch_\"]"
    ]
  (a, b) -> [("the recorded evidence can be read", Left (either id (const "") a ++ either id (const "") b))]

-- | What the tokens of a source ask for. The places are the tokens' own numbers.
tokenTests :: [Test]
tokenTests =
  [ expect ("tokens: " ++ name) (got == want) (show got)
  | (name, tokens, want) <-
      [ ("a number, a negative one, and one in base 16 with an E", [n "3", n "-3", n "0x1E"], Right [(0, Natural), (1, Natural), (2, Natural)])
      , ("decimal numbers", [n "1.5", n "2e3", n "-1.0"], Right [(0, Decimal), (1, Decimal), (2, Decimal)])
      , ("a character and a text", [s "'\"'", s "\"'\""], Right [(0, Character), (1, Text)])
      , ("quote and quoteTerm", [k "quote", k "quoteTerm", k "unquote"], Right [(0, Quote), (1, QuoteTerm)])
      , ("with … in for two values, with a let in the first", map k ["with", "let", "in", "in", "in"], Right [(3, WithIn), (4, WithIn)])
      , ("a let without in, in a do within the brackets of a with", [k "with", y "(", k "do", k "let", y ")", k "in"], Right [(5, WithIn)])
      , ("the same in two brackets, and a let with its in beside it", [k "with", y "{{", k "do", k "let", y "(", k "let", k "in", y ")", y "}", y "}", k "in"], Right [(10, WithIn)])
      , ("a let around a bracket that has a with", [k "let", y "(", k "with", y ")", k "in"], Right [])
      , ("let … in below a with that has no in", map k ["with", "let", "in"], Right [])
      , ("the number of a fixity, and the one after it", [k "infixl", n "6", n "7", k "infix", n "-1", k "infixr", n "2.5"], Right [(2, Natural)])
      , ("the text of a warning, and the one after it", [k "WARNING_ON_USAGE", s "\"t\"", s "\"u\"", k "WARNING_ON_IMPORT", s "\"v\""], Right [(2, Text)])
      , ("nothing", [], Right [])
      ]
  , let got = uses (number tokens)
  ] ++
  [ expect ("tokens: a " ++ show kind ++ " that is " ++ show text) (either (const True) (const False) (uses (number [(kind, text)]))) "accepted"
  | (kind, text) <- [(Number, "x3"), (Number, ""), (String, "t\""), (String, ""), (Symbol, "("), (Symbol, ")"), (Symbol, "{{")] ]
  where n = (,) Number; s = (,) String; k = (,) Keyword; y = (,) Symbol
        number ts = [(i, a, b) | (i, (a, b)) <- zip [0 :: Int ..] ts]

-- | rootTests <tools> <scratch directory>
rootTests :: Tools -> FilePath -> IO [Test]
rootTests tools scratch = do
  createDirectory scratch
  onCopies <- forM (zip [0 :: Int ..] changes) $ \ (n, (name, change, ok)) -> do
    result <- audit tools (scratch </> show n) change [root]
    pure (expect name (ok result) (either id (show . violations) result))
  onRoots <- forM [("no root", []), ("a root that isn't there", ["src/Nowhere.agda"]), ("a root twice", [root, root]), ("a root outside the pilot", ["../caf1/probes/I9032.agda"])] $ \ (name, wanted) -> do
    result <- audit tools (scratch </> replaceAll " " "-" name) (const (pure ())) wanted
    pure (expect name (either (const True) (const False) result) "accepted")
  pure (onCopies ++ onRoots ++ graphs)
  where
    root = "clients/CA9A/Canonical.agda"
    below = "src/Kics/Bag.agda"      -- which the root reaches through other modules only
    edit old new copy = do
      text <- readFile (copy </> below)
      let text' = replaceAll old new text
      if text' == text then ioError (userError ("nothing to change in " ++ below)) else length text `seq` writeFile (copy </> below) text'
    importing m = edit "\nopen import Kics.Base\n" ("\nopen import Kics.Base\nimport " ++ m ++ "\n")
    pragma o = edit "--safe --cubical-compatible" ("--safe --cubical-compatible " ++ o)
    core r = case r of Right x -> null (violations x); _ -> False
    violates m why r = case r of Right x -> not (null (violations x)) && all (\ (m', w) -> m' == m && why `isPrefixOf` w) (violations x); _ -> False
    violatesBoth m whys r = case r of Right x -> violations x == map ((,) m) whys; _ -> False
    stops why = either (why `isInfixOf`) (const False)
    changes =
      [ ("the pilot as it is", const (pure ()), core)
      , ("an indirect import of an allowed module", importing "Agda.Builtin.Char", \ r -> core r && either (const False) (("Agda.Builtin.Char" `Map.member`) . modules) r)
      , ("an indirect import of a forbidden module that Agda accepts", importing "Agda.Builtin.IO", violates "Agda.Builtin.IO" "is a module of Agda's own")
      , ("an indirect import of Glue", importing "Agda.Builtin.Cubical.Glue", stops "[InfectiveImport]")
      , ("an indirect import of the Cubical library", importing "Cubical.Core.Glue", stops "[InfectiveImport]")
      , ("a module below that switches off a warning", pragma "-WnoUnsupportedIndexedMatch", violates "Kics.Bag" "switches off the warning UnsupportedIndexedMatch_")
      , ("a module below with another option that Agda accepts", pragma "--termination-depth=3", violates "Kics.Bag" "_optTerminationDepth")
      , ("a module below with --erasure", pragma "--erasure", stops "[InfectiveImport]")
      , ("a module below that declares a primitive itself", edit "\nopen import Kics.Base\n" ("\nopen import Kics.Base\nopen import Agda.Primitive\nprimitive\n"
          ++ "  primForce : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) → (∀ x → B x) → B x\n"), violates "Kics.Bag" "declares the primitive primForce")
      , ("a new module that writes a number without importing its type, after one that does", \ copy -> writeFile (copy </> "src/Low.agda")
          "{-# OPTIONS --safe --cubical-compatible #-}\nmodule Low where\ndata Box {A : Set} (x : A) : Set where\n  box : Box x\nb = box {x = 3}\n" >> importing "Low" copy,
          violatesBoth "Low" ["uses Agda.Builtin.Nat and doesn't import it", "writes a number in line 5, and nothing that it imports binds the builtin NATURAL"])
      , ("a module that isn't there", importing "Kics.Nowhere", stops "[FileNotFound]")
      , ("a module in two places", \ copy -> createDirectory (copy </> "clients/Kics") >> writeFile (copy </> "clients/Kics/Bag.agda") "module Kics.Bag where\n", either (const True) (const False))
      , ("a library file without -W error", \ copy -> writeFile (copy </> "cleap-agda.agda-lib") "name: cleap-agda\ninclude: src clients test/refused\ndepend: cubical\nflags: --safe\n",
          either (const False) (any (("treats warnings otherwise" `isPrefixOf`) . snd) . violations))
      ]
    graph = "digraph dependencies {\n   m0[label=\"A\"];\n   m1[label=\"B\"];\n   m0 -> m1;\n}\n"
    bad = either (const True) (const False)
    graphs =
      [ expect "a whole graph is read" (not (bad (graphOf graph))) "refused"
      , expect "a graph that is cut anywhere" (and [bad (graphOf (take n graph)) | n <- [0 .. length graph - 2]]) "accepted"
      , expect "an edge to a module without a name" (bad (graphOf (replaceAll "   m1[label=\"B\"];\n" "" graph))) "accepted"
      , expect "two modules of one name" (bad (graphOf (replaceAll "\"B\"" "\"A\"" graph))) "accepted"
      , expect "an unknown line of the graph" (bad (graphOf (replaceAll " -> " " -- " graph))) "accepted"
      , expect "an unknown line of Agda's trace" (bad (traceOf "Skipping A (/x/A.agda).")) "accepted"
      ]
