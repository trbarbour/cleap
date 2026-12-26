{-# LANGUAGE LambdaCase #-}
-- Collects the evidence for the audit of step CAF3: everything that the given modules of the study import, however far away,
-- by Agda's own account, with each import and with what breaks a rule that holds for every module. Who may import whom isn't
-- judged here: ../gate.py does that. What can't be established ends the program with 2 and without a result.
--
-- The checks are those of ../../caf2/src/Roots.hs, whose readers, copies and list of builtins are used as they are. One run
-- of Agda checks all roots, through a module that imports them in the order given.
module Main (main) where

import Control.Applicative ((<|>))
import Control.Exception (IOException, try)
import Control.Monad (foldM, forM, forM_, unless)
import Data.List (intercalate, isPrefixOf, isSuffixOf, nub, sort, stripPrefix, tails, (\\))
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (listToMaybe)
import qualified Data.Set as Set
import Data.Set (Set)
import System.Directory
import System.Environment (getArgs)
import System.Exit
import System.FilePath
import System.IO

import Interfaces
import Roots (Seen (..), allowedBuiltins, graphOf, traceOf)
import Run
import Text (splitOn, trim)

data Kind = Project | Builtin | Library
  deriving (Eq, Ord, Show)

-- | The options of an audited module, written here so that a change of a library file can't change them unseen.
flags, pragma, top :: String
flags = "--safe -W error"
pragma = "{-# OPTIONS --safe --cubical-compatible #-}"
top = "CLeaPAuditedRoots"

main :: IO ()
main = getArgs >>= \case
  agda : reader : study : scratch : roots -> try (collect agda reader study scratch roots) >>= \case
    Right (Right text) -> putStr text
    Right (Left e)     -> stop e
    Left e             -> stop (show (e :: IOException))
  _ -> stop "see audit.sh"
  where stop e = hPutStrLn stderr ("caf3: no evidence: " ++ e) >> exitWith (ExitFailure 2)

collect :: FilePath -> FilePath -> FilePath -> FilePath -> [FilePath] -> IO (Either String String)
collect agda reader study scratch roots = do
  let copy = scratch </> "study"; own = scratch </> "own"; home = scratch </> "home"
      call dir args = run dir home agda args ""
      factsOf includes files = do
        o <- run home home reader includes (unlines [i ++ "\t" ++ s | (i, s) <- files])
        pure (if code o == 0 then parseFacts (output o) else Left (output o))
  mapM_ createDirectory [scratch, copy, own, home]
  forM_ ["src", "clients", "test", "cleap-agda.agda-lib"] $ copyInto copy . (study </>)
  -- The options that every audited module must have, as Agda records them for an empty module.
  writeFile (own </> "own.agda-lib") ("name: own\ninclude: .\nflags: " ++ flags ++ "\n")
  writeFile (own </> "Empty.agda") (pragma ++ "\nmodule Empty where\n")
  prim <- (</> "lib/prim") . trim . output <$> call own ["--print-agda-data-dir"]
  version <- trim . output <$> call own ["--numeric-version"]
  empty <- call own ["Empty.agda"]
  standard <- factsOf [own, prim] [(own </> "_build" </> version </> "agda/Empty.agdai", own </> "Empty.agda")]
  there <- mapM (doesFileExist . (copy </>)) roots
  taken <- doesFileExist (copy </> "src" </> top <.> "agda")
  let includes = map (copy </>) ["src", "clients", "clients/main", "test/refused"]
      topFile = copy </> "src" </> top <.> "agda"
      dot = copy </> "graph.dot"
      -- The module that a root is expected to be. Agda's trace must say the same.
      nameOf r = intercalate "." . splitDirectories . dropExtension <$> (stripPrefix "src/" r <|> stripPrefix "clients/" r)
      asPath = map (\ c -> if c == '.' then '/' else c)
      interface root s = root </> "_build" </> version </> "agda" </> makeRelative root s ++ "i"
      -- The kind of a module, its interface and its source.
      place = \case
        Checked s | Just rel <- stripPrefix (copy ++ "/") s ->
          Right (Project, interface (if "clients/" `isPrefixOf` rel then copy </> "clients" else copy) s, s)
        Checked s -> Left ("Agda checked a file outside the copy: " ++ s)
        Loaded i | Just rel <- stripPrefix (prim </> "_build" </> version </> "agda/") i, ".agdai" `isSuffixOf` rel -> Right (Builtin, i, prim </> init rel)
        Loaded i | (before, _ : after) <- break (== "_build") (splitDirectories i), v : "agda" : rel <- after, v == version, not (copy `isPrefixOf` i) ->
          Right (Library, i, init (joinPath (before ++ rel)))
        Loaded i -> Left ("Agda loaded an interface that it didn't make in this run: " ++ i)
      -- Agda loads its two primitive modules before every other and doesn't say so.
      alwaysLoaded m = if m `elem` ["Agda.Primitive", "Agda.Primitive.Cubical"] then Just (Loaded (prim </> "_build" </> version </> "agda" </> asPath m <.> "agdai")) else Nothing
  case (code empty, standard >>= maybe (Left "no facts about the empty module") (Right . options) . Map.lookup "Empty", mapM nameOf roots) of
    _ | null roots                  -> pure (Left "no root is given")
      | taken                       -> pure (Left ("the study has a module " ++ top))
      | nub roots /= roots          -> pure (Left "a root is given twice")
      | r : _ <- [r | (r, False) <- zip roots there] ++ [r | r <- roots, ".." `elem` splitDirectories r]
                                    -> pure (Left ("no such root: " ++ r))
    (_, _, Nothing)                 -> pure (Left "a root lies under src/ or clients/")
    (_, Left e, _)                  -> pure (Left ("the empty module isn't accepted: " ++ output empty ++ e))
    (n, _, _) | n /= 0              -> pure (Left ("the empty module isn't accepted: " ++ output empty))
    (_, Right wanted, Just names) -> do
      writeFile topFile (unlines (pragma : ("module " ++ top ++ " where") : map ("import " ++) names))
      o <- call copy ["--dependency-graph=" ++ dot, "--trace-imports=3", topFile]
      drawn <- doesFileExist dot
      if code o /= 0 || not drawn then pure (Left ("Agda doesn't accept the roots: " ++ said (output o))) else do
        text <- readFile dot
        let result = do
              graph <- graphOf text
              seen <- foldM add Map.empty =<< traceOf (output o)
              forM_ (zip names roots) $ \ (m, r) -> unless (Map.lookup m seen == Just (Checked (copy </> r))) $ Left (r ++ " isn't the module that Agda checked as " ++ m)
              places <- forM (Map.keys graph) $ \ m -> maybe (Left ("Agda doesn't say where it found " ++ m)) (fmap ((,) m) . place) (Map.lookup m seen <|> alwaysLoaded m)
              Right (graph, places)
        case result of
          Left e -> pure (Left e)
          Right (graph, places) -> do
            candidates <- forM places $ \ (m, _) -> concat <$> forM (includes ++ [prim]) (\ d -> let p = d </> asPath m <.> "agda" in (\ b -> [p | b]) <$> doesFileExist p)
            facts <- factsOf (includes ++ [prim]) [(i, s) | (_, (_, i, s)) <- places]
            pure $ do
              forM_ (zip places candidates) $ \ ((m, (kind, _, s)), found) ->
                unless (kind == Library || found == [s]) $ Left (m ++ " is ambiguous or not where Agda found it: " ++ unwords (map shown found))
              known <- facts
              unless (Map.keys known == Map.keys graph) $ Left "the interfaces are of other modules than the graph's"
              forM_ (Map.keys graph) $ \ m -> unless (reach graph m == reach (Map.map imports known) m) $ Left ("the graph and the interfaces differ in what " ++ m ++ " imports")
              unless (imports (known Map.! top) == Set.fromList (names ++ [m | m <- Set.toList (imports (known Map.! top)), "Agda.Primitive" `isPrefixOf` m])) $ Left "the module over the roots has other imports than the roots"
              broken <- concat <$> mapM (\ (m, (kind, _, _)) -> map ((,) m) <$> breaches wanted (reach graph m) m kind (known Map.! m)) [x | x@(m, _) <- places, m /= top]
              Right (report [ (m, kind, shown s, known Map.! m) | (m, (kind, _, s)) <- places] (zip roots names) broken)
        where
          shown s = maybe (maybe s ("$AGDA/" ++) (after "/lib/prim/" s)) ("$PILOT/" ++) (stripPrefix (copy ++ "/") s)
          after x s = listToMaybe [t | Just t <- map (stripPrefix x) (tails s)]
          -- Agda's error, without the trace before it and on one line.
          said = unwords . words . unlines . filter (not . traced) . lines
          traced l = take 1 (words l) `elem` [["Checking"], ["Loading"], ["Finished"]]
  where
    add seen (m, s) = case Map.lookup m seen of
      Nothing             -> Right (Map.insert m s seen)
      Just old | old == s -> Right seen
      _                   -> Left ("Agda found " ++ m ++ " in two places")

report :: [(Module, Kind, FilePath, Facts)] -> [(FilePath, Module)] -> [(Module, String)] -> String
report modules roots broken = unlines (map (intercalate "\t") body ++ ["end\t" ++ show (length body)])
  where
    audited = [x | x@(m, _, _, _) <- modules, m /= top]
    body = [["caf3-evidence-1", flags, pragma]]
      ++ [["core-builtin", m] | m <- Set.toList allowedBuiltins]
      ++ sort [["root", r, m] | (r, m) <- roots]
      ++ [["module", m, show kind, s] | (m, kind, s, _) <- audited]
      ++ [["import", m, i] | (m, _, _, f) <- audited, i <- Set.toList (imports f)]
      ++ [["trusted", m, unwords (sort (postulates f))] | (m, Builtin, _, f) <- audited, not (null (postulates f))]
      ++ [["breach", m, b] | (m, b) <- broken]

-- | What no audited module may do, whatever its class. Of Agda's own modules, only their mode is judged here.
breaches :: Map String String -> Set Module -> Module -> Kind -> Facts -> Either String [String]
breaches wanted reached m kind f = case kind of
  Library -> Right []
  Builtin -> do
    s <- safe f; k <- mode f; e <- erasure f
    Right (["isn't --safe" | not s, m /= "Agda.Primitive"] ++ ["is in mode " ++ show k | k `notElem` [Plain, Compatible]] ++ ["uses --erasure" | e])
  Project -> do
    unless (Map.keysSet wanted == Map.keysSet (options f)) $ Left (m ++ " has other options than the empty module")
    Right $ concat [changed n c v | (n, c) <- Map.toList wanted, let v = options f Map.! n, v /= c]
      ++ ["postulates " ++ p | p <- postulates f] ++ ["replaces " ++ c ++ " in compiled code" | c <- compiled f]
      ++ ["declares the primitive " ++ x ++ " itself" | ("primitive", x) <- bindings f] ++ ["binds the builtin " ++ x ++ " itself" | ("builtin", x) <- bindings f]
      ++ ["uses " ++ x ++ " and doesn't import it" | x <- borrowed reached f]
      ++ ["has text for " ++ b | b <- foreigns f] ++ ["gives the warning " ++ w | w <- warnings f]
  where
    changed "_optWarningMode" c v = case (warningSet c, warningSet v) of
      (Just (cs, cRest), Just (vs, vRest)) -> ["switches off the warning " ++ w | w <- cs \\ vs] ++ ["switches on the warning " ++ w | w <- vs \\ cs]
        ++ ["treats warnings otherwise: " ++ vRest | vRest /= cRest]
      _ -> ["has another mode for warnings: " ++ v]
    changed n c v = [n ++ " is " ++ v ++ ", and should be " ++ c]
    warningSet v = do
      (names, rest) <- break (== ']') <$> stripPrefix "WarningMode {_warningSet = fromList [" v
      Just (splitOn ',' names, drop 1 rest)

-- | All that can be reached from a module, itself included.
reach :: Map Module (Set Module) -> Module -> Set Module
reach g = go Set.empty . pure
  where go seen [] = seen
        go seen (m : ms) | m `Set.member` seen = go seen ms
                         | otherwise = go (Set.insert m seen) (Set.toList (Map.findWithDefault Set.empty m g) ++ ms)
