{-# LANGUAGE LambdaCase #-}
-- Audits primary roots of the pilot: everything that a root imports, however far away, by Agda's own account, against the
-- rules of the compatible core. What can't be established is a failure, not a pass.
module Roots (Tools (..), Report (..), audit, showReport, graphOf, traceOf, Seen (..), allowedBuiltins) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, forM, forM_, unless, when)
import Data.List (intercalate, isPrefixOf, isSuffixOf, nub, sort, stripPrefix, tails, (\\))
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (listToMaybe)
import qualified Data.Set as Set
import Data.Set (Set)
import System.Directory
import System.FilePath

import Interfaces
import Run
import Text (splitOn, trim)

data Tools = Tools { agda :: FilePath, reader :: FilePath, pilot :: FilePath }

data Kind = Project | Builtin | Library
  deriving (Eq, Ord, Show)

data Report = Report
  { roots      :: [(FilePath, [Module])]              -- ^ each root with its closure
  , modules    :: Map Module (Kind, FilePath)         -- ^ with the source that Agda used
  , trusted    :: Map Module [String]                 -- ^ postulates of Agda's own modules
  , violations :: [(Module, String)]
  } deriving (Eq, Show)

-- | The core's options, written here so that a change of the pilot's library file can't change them unseen.
coreFlags, corePragma :: String
coreFlags = "--safe -W error"
corePragma = "{-# OPTIONS --safe --cubical-compatible #-}"

-- | Agda's own modules that the core may import: data types with their primitive functions, and reflection, whose results
-- Agda checks again. Any other, such as Agda.Builtin.IO, needs a decision and a line here.
allowedBuiltins :: Set Module
allowedBuiltins = Set.fromList $ "Agda.Primitive" : map ("Agda.Builtin." ++)
  [ "Bool", "Char", "Equality", "Float", "Int", "List", "Maybe", "Nat", "Reflection", "Sigma", "String", "Unit", "Word" ]

-- | audit <tools> <scratch directory> <change to make in the copy first> <roots, as paths in the pilot>
audit :: Tools -> FilePath -> (FilePath -> IO ()) -> [FilePath] -> IO (Either String Report)
audit tools scratch change wanted = do
  let copy = scratch </> "pilot"; own = scratch </> "core"; home = scratch </> "home"
      call dir args = run dir home (agda tools) args ""
  mapM_ createDirectory [scratch, copy, own, home]
  forM_ ["src", "clients", "test", "cleap-agda.agda-lib"] $ copyInto copy . (pilot tools </>)
  change copy
  -- The options that the core's modules must have, as Agda records them for an empty module.
  writeFile (own </> "core.agda-lib") ("name: core\ninclude: .\nflags: " ++ coreFlags ++ "\n")
  writeFile (own </> "Core.agda") (corePragma ++ "\nmodule Core where\n")
  prim <- (</> "lib/prim") . trim . output <$> call own ["--print-agda-data-dir"]
  version <- trim . output <$> call own ["--numeric-version"]
  empty' <- call own ["Core.agda"]
  own' <- factsOf tools home [own, prim] [(own </> "_build" </> version </> "agda/Core.agdai", own </> "Core.agda")]
  case (code empty', own' >>= maybe (Left "no facts about the empty module") (Right . options) . Map.lookup "Core") of
    (0, Right core) -> go copy home prim version core call
    (0, Left e)     -> pure (Left e)
    _               -> pure (Left ("the empty module isn't accepted: " ++ output empty'))
  where
    go copy home prim version core call
      | null wanted = pure (Left "no root is given")
      | nub wanted /= wanted = pure (Left "a root is given twice")
      | otherwise = foldM one (Right (Map.empty, [])) wanted >>= \case
          Left e -> pure (Left e)
          Right (seen, graphs) -> finish seen (reverse graphs)
      where
        -- One run of Agda for a root. Later runs load what earlier ones checked, so what was seen adds up.
        one (Left e) _ = pure (Left e)
        one (Right (seen, graphs)) root = do
          there <- doesFileExist (copy </> root)
          if not there || ".." `elem` splitDirectories root || isAbsolute root then pure (Left ("no such root: " ++ root)) else do
            let dot = copy </> "graph.dot"
            stale <- doesFileExist dot
            when stale (removeFile dot)
            o <- call copy ["--dependency-graph=" ++ dot, "--trace-imports=3", root]
            fresh <- doesFileExist dot
            if code o /= 0 || not fresh then pure (Left (root ++ " isn't accepted: " ++ output o)) else do
              text <- readFile dot
              pure $ do
                graph <- graphOf text
                seen' <- foldM add seen =<< traceOf (output o)
                root' <- case [m | (m, Checked p) <- Map.toList seen', p == copy </> root] of
                  [m] -> Right m
                  _   -> Left ("Agda doesn't say which module " ++ root ++ " is")
                unless (root' `Map.member` graph) $ Left (root ++ " isn't in its own graph")
                Right (seen', (root, root', graph) : graphs)
        add seen (m, s) = case (Map.lookup m seen, s) of
          (Nothing, _)                      -> Right (Map.insert m s seen)
          (Just (Checked _), Loaded _)      -> Right seen
          (Just old, _) | old == s          -> Right seen
          _                                 -> Left ("Agda found " ++ m ++ " in two places")

        finish seen graphs = do
          let names = sort (nub (concat [Map.keys g | (_, _, g) <- graphs]))
              located = forM names $ \ m -> maybe (Left ("Agda doesn't say where it found " ++ m)) (fmap ((,) m) . place) (Map.lookup m seen <|> alwaysLoaded m)
          case located of
            Left e -> pure (Left e)
            Right places -> do
              candidates <- forM names $ \ m -> filterM' doesFileExist
                [d </> asPath m <.> "agda" | d <- includes ++ [prim]]
              facts <- factsOf tools home (includes ++ [prim]) [(i, s) | (_, (_, i, s)) <- places]
              pure $ do
                forM_ (zip places candidates) $ \ ((m, (kind, _, s)), found) ->
                  unless (kind == Library || found == [s]) $ Left (m ++ " is ambiguous or not where Agda found it: " ++ unwords found)
                known <- facts
                unless (Map.keys known == names) $ Left "the interfaces are of other modules than the graph's"
                forM_ graphs $ \ (root, _, g) -> forM_ (Map.keys g) $ \ m ->
                  unless (reach g m == reach (Map.map imports known) m) $ Left ("the graph of " ++ root ++ " and the interfaces differ in what " ++ m ++ " imports")
                broken <- concat <$> mapM (\ (m, (kind, _, _)) -> map ((,) m) <$> breaches core (reach (Map.map imports known) m) m kind (known Map.! m)) places
                Right Report
                  { roots = [(root, Set.toList (reach g r)) | (root, r, g) <- graphs]
                  , modules = Map.fromList [(m, (kind, s)) | (m, (kind, _, s)) <- places]
                  , trusted = Map.fromList [(m, sort (postulates (known Map.! m))) | (m, (Builtin, _, _)) <- places]
                  , violations = broken }

        -- Agda loads its two primitive modules before every other and doesn't say so.
        alwaysLoaded m = if m `elem` ["Agda.Primitive", "Agda.Primitive.Cubical"]
          then Just (Loaded (prim </> "_build" </> version </> "agda" </> asPath m <.> "agdai")) else Nothing
        asPath = map (\ c -> if c == '.' then '/' else c)
        includes = map (copy </>) ["src", "clients", "clients/main", "test/refused"]
        -- The kind of a module, its interface and its source.
        place = \case
          Checked s | Just rel <- stripPrefix (copy ++ "/") s ->
            let root = if "clients/" `isPrefixOf` rel then copy </> "clients" else copy   -- each has a library file of its own
            in Right (Project, root </> "_build" </> version </> "agda" </> makeRelative root s ++ "i", s)
          Checked s -> Left ("Agda checked a file outside the copy: " ++ s)
          Loaded i | Just rel <- stripPrefix (prim </> "_build" </> version </> "agda/") i, ".agdai" `isSuffixOf` rel ->
            Right (Builtin, i, prim </> init rel)
          Loaded i | (before, _ : after) <- break (== "_build") (splitDirectories i), v : "agda" : rel <- after, v == version, not (copy `isPrefixOf` i) ->
            Right (Library, i, init (joinPath (before ++ rel)))
          Loaded i -> Left ("Agda loaded an interface that it didn't make in this run: " ++ i)

-- | What a module does that the core may not.
breaches :: Map String String -> Set Module -> Module -> Kind -> Facts -> Either String [String]
breaches core reached m kind f = case kind of
  Library -> Right ["is in a library outside the project"]
  Builtin
    | m `Set.notMember` allowedBuiltins -> Right ["is a module of Agda's own that the core may not import"]
    | otherwise -> do
        s <- safe f; k <- mode f; e <- erasure f
        -- Agda.Primitive has the sorts and the levels, and doesn't ask for --safe itself.
        Right (["isn't --safe" | not s, m /= "Agda.Primitive"] ++ ["is in mode " ++ show k | k `notElem` [Plain, Compatible]] ++ ["uses --erasure" | e])
  Project -> do
    unless (Map.keysSet core == Map.keysSet (options f)) $ Left (m ++ " has other options than the empty module")
    Right $ concat [changed n c v | (n, c) <- Map.toList core, let v = options f Map.! n, v /= c]
      ++ ["postulates " ++ p | p <- postulates f] ++ ["replaces " ++ c ++ " in compiled code" | c <- compiled f]
      ++ ["declares the primitive " ++ x ++ " itself" | ("primitive", x) <- bindings f] ++ ["binds the builtin " ++ x ++ " itself" | ("builtin", x) <- bindings f]
      ++ ["uses " ++ x ++ " and doesn't import it" | x <- borrowed reached f]
      ++ ["has text for " ++ b | b <- foreigns f] ++ ["gives the warning " ++ w | w <- warnings f]
  where
    changed "_optWarningMode" c v = case (warningSet c, warningSet v) of
      (Just (cs, cRest), Just (vs, vRest)) -> ["switches off the warning " ++ w | w <- cs \\ vs] ++ ["switches on the warning " ++ w | w <- vs \\ cs]
        ++ ["treats warnings otherwise: " ++ vRest | vRest /= cRest]
      _ -> ["has another mode for warnings: " ++ v]
    changed n c v = [n ++ " is " ++ v ++ ", in the core " ++ c]
    warningSet v = do
      (names, rest) <- break (== ']') <$> stripPrefix "WarningMode {_warningSet = fromList [" v
      Just (splitOn ',' names, drop 1 rest)

factsOf :: Tools -> FilePath -> [FilePath] -> [(FilePath, FilePath)] -> IO (Either String (Map Module Facts))
factsOf tools home includes files = do
  o <- run home home (reader tools) includes (unlines [i ++ "\t" ++ s | (i, s) <- files])
  pure (if code o == 0 then parseFacts (output o) else Left (output o))

filterM' :: (a -> IO Bool) -> [a] -> IO [a]
filterM' p xs = concat <$> forM xs (\ x -> (\ b -> [x | b]) <$> p x)

-- | All that can be reached from a module, itself included.
reach :: Map Module (Set Module) -> Module -> Set Module
reach g = go Set.empty . pure
  where go seen [] = seen
        go seen (m : ms) | m `Set.member` seen = go seen ms
                         | otherwise = go (Set.insert m seen) (Set.toList (Map.findWithDefault Set.empty m g) ++ ms)

-- | Agda's dependency graph. Every line must be understood.
graphOf :: String -> Either String (Map Module (Set Module))
graphOf text = case lines text of
  "digraph dependencies {" : rest | not (null rest), last rest == "}" -> do
    (names, edges) <- foldM line (Map.empty, []) (init rest)
    let name i = maybe (Left ("the graph has an edge at a node without a name: " ++ i)) Right (Map.lookup i names)
    edges' <- forM edges $ \ (a, b) -> (,) <$> name a <*> name b
    when (length (nub (Map.elems names)) /= Map.size names || Map.null names) $ Left "the graph is empty or names a module twice"
    Right (Map.fromListWith Set.union ([(m, Set.empty) | m <- Map.elems names] ++ [(a, Set.singleton b) | (a, b) <- edges']))
  _ -> Left "the graph is empty or cut"
  where
    line (names, edges) l = case words (takeWhile (/= ';') l) of
      [node] | (i, '[' : label) <- break (== '[') node, Just m <- stripPrefix "label=\"" label >>= dropEnd "\"]", i `Map.notMember` names, ok l
        -> Right (Map.insert i m names, edges)
      [a, "->", b] | ok l -> Right (names, (a, b) : edges)
      _ -> Left ("a line of the graph isn't understood: " ++ l)
    ok l = last l == ';'
    dropEnd e s = if e `isSuffixOf` s then Just (take (length s - length e) s) else Nothing

data Seen = Checked FilePath | Loaded FilePath
  deriving (Eq, Show)

-- | What `--trace-imports=3` says: which module was checked from which source, or loaded from which interface.
traceOf :: String -> Either String [(Module, Seen)]
traceOf = fmap concat . mapM line . lines
  where
    line l = case words l of
      ["Finished", _] -> Right []
      ["Checking", m, p] | Just q <- inside p -> Right [(m, Checked q)]
      ["Loading", m, p]  | Just q <- inside p -> Right [(m, Loaded q)]
      _ -> Left ("Agda says something that isn't understood: " ++ l)
    inside p = case p of
      '(' : q | ")." `isSuffixOf` q -> Just (take (length q - 2) q)
      _ -> Nothing

showReport :: FilePath -> Report -> String
showReport scratch r = unlines (map (intercalate "\t") body ++ ["end\t" ++ show (length body)])
  where
    body = [["caf2-roots-1", coreFlags, corePragma]]
      ++ [["root", root, if null (bad ms) then "core" else "NOT CORE", show (length ms) ++ " modules"] | (root, ms) <- roots r]
      ++ [["module", m, show k, place s] | (m, (k, s)) <- Map.toList (modules r)]
      ++ [["trusted", m, unwords ps] | (m, ps) <- Map.toList (trusted r)]
      ++ [["violation", m, v] | (m, v) <- violations r]
    place s = maybe (maybe s ("$AGDA/" ++) (after "/lib/prim/" s)) ("$PILOT/" ++) (stripPrefix (scratch </> "pilot/") s)
    after x s = listToMaybe [t | Just t <- map (stripPrefix x) (tails s)]
    bad ms = [m | (m, _) <- violations r, m `elem` ms]
