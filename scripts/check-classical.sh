#!/usr/bin/env bash
# Development rule of doc/TASK-A1.md (V6): modules marked migrated use no classical principle
# directly. Rejects `open Classical`, the `classical` tactic, `Classical.byCases`,
# `Classical.em` and `Classical.choice` in the code of every migrated module. Comments are
# removed first, so a comment may name these principles to explain why they are avoided.
#
# This text check only catches mistakes early. The authority is the resolved dependency
# check: rule R9 of `lake exe audit` and check 3 of `#audit_generated` (doc/CHECKS.md).
set -euo pipefail
cd "$(dirname "$0")/.."

# Migrated modules: every module of the verified runtime, all freed of Classical.choice by
# step A1 (doc/reports/REPORT-A1-audit.md), the generator's runtime support, and the source
# semantics of step S1. Listed by name,
# never by pattern, so a new module joins only when someone marks it; each must exist.
migrated=(
  'KicsLean/BoolUnifyMono.lean' 'KicsLean/Accumulated.lean' 'KicsLean/Capability.lean' 'KicsLean/RigidMono.lean' 'KicsLean/GoodGeneric.lean' 'KicsLean/RigidGood.lean' 'KicsLean/MonoSem.lean' 'KicsLean/Fair.lean' 'KicsLean/FairSound.lean' 'KicsLean/Levels.lean' 'KicsLean/FairDiscovery.lean' 'KicsLean/Cost.lean' 'KicsLean/DepthFirst.lean' 'KicsLean/Linear.lean' 'KicsLean/Solver.lean' 'KicsLean/Constrained.lean' 'KicsLean/ExactStore.lean' 'KicsLean/Capsule.lean' 'KicsLean/CapsuleCount.lean' 'KicsLean/Parallel.lean' 'KicsLean/AtomTheory.lean' 'KicsLean/Branch.lean' 'KicsLean/BranchSearch.lean' 'KicsLean/BranchPrune.lean' 'KicsLean/BranchRounds.lean' 'KicsLean/BranchDelivery.lean' 'KicsLean/BranchReserve.lean' 'KicsLean/BranchParTasks.lean' 'KicsLean/SolverProgress.lean' 'KicsLean/RefSolver.lean' 'KicsLean/IntervalCloser.lean' 'KicsLean/IntervalRefine.lean' 'KicsLean/ExtremalCloser.lean' 'KicsLean/LocalDiscovery.lean' 'KicsLean/DeliveryPolicy.lean' 'KicsLean/Counters.lean' 'KicsLean/Schedule.lean' 'KicsLean/IndexedRounds.lean' 'KicsLean/StoreBuilt.lean' 'KicsLean/AltBound.lean' 'KicsLean/Derive.lean' 'KicsLean/Legal.lean' 'KicsLean/KeyShape.lean' 'KicsLean/Prediction.lean' 'KicsLean/BranchPar.lean' 'KicsLean/AtomGuard.lean' 'KicsLean/Answers.lean' 'KicsLean/SortedAnswers.lean' 'KicsLean/ScopedRepair.lean' 'KicsLean/SortedUnify.lean' 'KicsLean/SortedGeneric.lean' 'KicsLean/BranchTransport.lean' 'KicsLean/ParallelTasks.lean' 'KicsLean/Agreement.lean' 'KicsLean/Completeness.lean' 'KicsLean/Canonize.lean' 'KicsLean/AliasBranch.lean' 'KicsLean/AliasMatrix.lean' 'KicsLean/S7Matrix.lean' 'KicsLean/PairField.lean' 'KicsLean/S8Matrix.lean' 'KicsLean/Prepare.lean' 'KicsLean/S9Matrix.lean' 'KicsLean/LegalHole.lean'
  'KicsLean/Core.lean' 'KicsLean/Equality.lean' 'KicsLean/EqualityTests.lean'
  'KicsLean/GoodPrograms.lean' 'KicsLean/Goodness.lean' 'KicsLean/Grounding.lean' 'KicsLean/Invariants.lean'
  'KicsLean/Lifted.lean' 'KicsLean/Meaning.lean' 'KicsLean/MonoGeneric.lean'
  'KicsLean/Order.lean' 'KicsLean/Proofs.lean' 'KicsLean/Reference.lean'
  'KicsLean/Numerals.lean' 'KicsLean/ReferenceMilestone.lean' 'KicsLean/Rigid.lean' 'KicsLean/RigidCond.lean' 'KicsLean/RigidProofs.lean'
  'KicsLean/RigidTests.lean' 'KicsLean/Search.lean' 'KicsLean/SearchSound.lean'
  'KicsLean/SemLemmas.lean' 'KicsLean/Tests.lean' 'KicsLean/Transport.lean'
  'KicsLean/Unification.lean' 'KicsLean/WellScoped.lean'
  # Step R2 (doc/TASK-R2.md): sorts, the sorted model and products.
  'KicsLean/Sorts.lean' 'KicsLean/SortedModel.lean' 'KicsLean/SortedSearch.lean'
  'KicsLean/SortedTests.lean' 'KicsLean/Products.lean' 'KicsLean/ProductQueries.lean'
  # Step R1's two runtime modules, which predate this list's last update.
  'KicsLean/SortCounterexample.lean' 'KicsLean/SearchExamples.lean' 'KicsLean/OpenAnswer.lean'
  'Cleap/Prelude.lean' 'Cleap/PreludeProofs.lean' 'Cleap/PreludeTyping.lean' 'Cleap/PreludeAlts.lean'
  # Step P2 (doc/TASK-P2.md): the owner of the product lift and its tests.
  'Cleap/Std/Prod.lean' 'Cleap/Std/ProdCore.lean' 'Cleap/Bridge/ProdLegA.lean' 'Cleap/Bridge/ProdLegB.lean'
  'Cleap/Bridge/ProdDiamond.lean' 'Cleap/Bridge/ProdNoOwner.lean' 'Cleap/Std/HoleSW.lean'
  'Cleap/Bridge/TypingSourceTests.lean'
  # Step P3 (doc/TASK-P3.md): the product owner's order and bound, the meaning of a pair result.
  'Cleap/Std/ProdJoint.lean' 'Cleap/Source/PairObs.lean' 'Cleap/Bridge/PairIterates.lean'
  # Step P4 (doc/TASK-P4.md): one step of simulation and the common model of a pair.
  'Cleap/Std/ProdStep.lean' 'Cleap/Std/ProdModel.lean' 'Cleap/Tests/ProdP4.lean'
  # Step P5 (doc/TASK-P5.md): the split interface and the product owner's instances.
  'KicsLean/SplitComplete.lean' 'Cleap/Std/ProdInst.lean' 'Cleap/Tests/ProdP5.lean'
  'Cleap/Bridge/PairResultRun.lean'
  # Step P10 (doc/TASK-P10.md): the product owner's demand bound and generator facts.
  'Cleap/Std/ProdDemand.lean' 'Cleap/Std/ProdGen.lean' 'Cleap/Bridge/P10Tests.lean'
  # Step P11 (doc/TASK-P11.md): projections, pair legality, the query, the alias, the mutants.
  'Cleap/Std/ProdProj.lean' 'Cleap/Std/ProdLegal.lean' 'Cleap/Std/ProdProjSem.lean'
  'Cleap/Bridge/CoverJoint.lean' 'Cleap/Bridge/P11Query.lean' 'Cleap/Bridge/P11Alias.lean'
  'Cleap/Bridge/P11Mutants.lean' 'Cleap/Bridge/P11Surface.lean' 'Cleap/Bridge/P11Client.lean'
  # Step B8 (doc/TASK-B8.md): the claims of the milestone query from its joint source theorem.
  'Cleap/Bridge/B8Client.lean' 'Cleap/Bridge/B8Refusals.lean' 'Cleap/Bridge/B8Bypass.lean'
  'Cleap/Bridge/B8Diamond.lean' 'Cleap/Bridge/B8Abbrev.lean'
  # Step V11 (doc/TASK-V11.md): the joint source theorem, generated.
  'Cleap/Bridge/PairEnvJoint.lean' 'Cleap/Bridge/PairEnvAtom.lean' 'Cleap/Bridge/V11Tests.lean'
  # Step V14 (doc/TASK-V14.md): atoms of several terms, the mutant, the first page.
  'Cleap/Bridge/V14Tests.lean' 'Cleap/Bridge/FirstPage.lean'
  # Step P12 (doc/TASK-P12.md): matched pairs, keys and legality.
  'Cleap/Bridge/P12Tests.lean'
  # Step P6 (doc/TASK-P6.md): the generic client, the owner's public and internal modules.
  'Cleap/Bridge/P6Client.lean' 'Cleap/Bridge/ProdOwnerOnly.lean' 'Cleap/Bridge/ProdCoreOnly.lean'
  # The source semantics of step S1 (library CleapSource, doc/TASK-S1.md).
  'Cleap/Source/Axioms.lean' 'Cleap/Source/Controls.lean' 'Cleap/Source/Examples.lean'
  'Cleap/Source/Renaming.lean' 'Cleap/Source/Semantics.lean' 'Cleap/Source/Syntax.lean'
  'Cleap/Source/Value.lean'
  # Step E5.3 (doc/TASK-E5.md J8): what the library uses of the examples.
  'Cleap/Source/Witnesses.lean'
  # Step S3 (doc/TASK-S3.md): unknowns, equality and guards.
  'Cleap/Source/Unknowns.lean' 'Cleap/Source/UnknownControls.lean'
  # Step N3: structural recursion and the checked conditional.
  'Cleap/Source/Recursion.lean' 'Cleap/Source/Checked.lean'
  # Step A5 (doc/TASK-A5.md, Z5): a case refined in its branches, and the step's tests.
  'Cleap/Source/CaseRefine.lean' 'Cleap/Bridge/A5Tests.lean' 'Cleap/Bridge/A6Refine.lean' 'Cleap/Bridge/A6Tests.lean'
  'Cleap/Bridge/A7Case.lean' 'Cleap/Bridge/A7Rules.lean' 'Cleap/Bridge/A7Tests.lean'
  # The bridge of step S2 (library CleapBridge, doc/TASK-S2.md).
  'Cleap/Bridge/Axioms.lean' 'Cleap/Bridge/Capability.lean' 'Cleap/Bridge/Extract.lean' 'Cleap/Bridge/ExtractTests.lean' 'Cleap/Bridge/ExtractRecTests.lean' 'Cleap/Bridge/CheckedOp.lean' 'Cleap/Bridge/CheckedOps.lean'
  'Cleap/Bridge/Mutants.lean' 'Cleap/Bridge/Paired.lean' 'Cleap/Bridge/SourceTrees.lean'
  'Cleap/Bridge/Target.lean'
  # Step S3: faithful encodings, the fixed statement, the open pairings.
  'Cleap/Bridge/Faithful.lean' 'Cleap/Bridge/Statement.lean' 'Cleap/Bridge/CapabilityFixtures.lean'
  'Cleap/Bridge/OpenPaired.lean' 'Cleap/Bridge/AxiomsOpen.lean' 'Cleap/Bridge/AtomPaired.lean'
  # Step N3: the recursive and checked pairings.
  'Cleap/Bridge/RecPaired.lean' 'Cleap/Bridge/CheckedPaired.lean'
  # Step N4: atom pairings from a lemma library.
  'Cleap/Bridge/PVal.lean' 'Cleap/Bridge/PairSound.lean' 'Cleap/Bridge/PairComplete.lean' 'Cleap/Bridge/AtomPairedGen.lean' 'Cleap/Bridge/V2Regressions.lean' 'Cleap/Bridge/PairCompleteF.lean' 'Cleap/Bridge/AtomPairedGenF.lean' 'Cleap/Bridge/PairRec.lean' 'Cleap/Bridge/PairRecGen.lean' 'Cleap/Bridge/PairChecked.lean' 'Cleap/Bridge/PairUnify.lean' 'Cleap/Bridge/PairUnifyGen.lean'
  # Step B2 (doc/TASK-B2.md, B2.3): the open pairing of `sumTo` (after K2, H13), and B2's modules.
  'Cleap/Bridge/SumToOpen.lean' 'Cleap/Bridge/ReadingDiagnosticsTests.lean' 'Cleap/Bridge/MissingReadingTests.lean' 'Cleap/Bridge/CallReading.lean'
  # Step V3 (doc/TASK-V3.md): the refining `let` rule, calls that bind a recursion, `kx` through its choice.
  'Cleap/Bridge/PairLetF.lean' 'Cleap/Bridge/LetFuelCall.lean' 'Cleap/Bridge/KxChoice.lean'
  # Step S4 (doc/TASK-S4.md): generated typing and bounds of atom queries.
  'Cleap/Bridge/GeneratedEvidenceTests.lean' 'Cleap/Bridge/T6Run.lean'
  # Step B3 (doc/TASK-B3.md): certification and coverage as registered statements.
  'Cleap/Bridge/ClaimsTests.lean' 'Cleap/Bridge/ClaimsTypingTests.lean'
  # Step B4 (doc/TASK-B4.md): source soundness, view laws, named positives.
  'Cleap/Bridge/B4Tests.lean'
  # Step E3 (doc/TASK-E3.md): the foundations and rules moved out of the examples, and the clients'
  # census in isolation and in company.
  'Cleap/Std/Peano.lean' 'Cleap/Std/Bool.lean' 'Cleap/Std/Add.lean' 'Cleap/Std/Ground.lean'
  'Cleap/Bridge/Encoding.lean' 'Cleap/Bridge/PairCase.lean' 'Cleap/Bridge/PairRecRules.lean'
  'Cleap/Bridge/PairCheckedEx.lean' 'Cleap/Bridge/E3Census.lean' 'Cleap/Bridge/E3Isolation.lean'
  'Cleap/Bridge/E3CompanyV5.lean' 'Cleap/Bridge/E3CompanyV7.lean'
  # Step NEG1 (doc/TASK-NEG1.md): evidence for two polarities, and its examples.
  'KicsLean/Negation.lean' 'Cleap/Tests/Negation.lean'
  # Step NEG2 (doc/TASK-NEG2.md): signed answers and the projection theorem.
  'KicsLean/NegProjection.lean' 'Cleap/Tests/NegProjection.lean'
  # Step G1 (doc/TASK-G1.md): the observation graph, its query, the mutant and the scratch test.
  'KicsLean/Graph.lean' 'Cleap/Bridge/Graph.lean' 'Cleap/Bridge/GraphGen.lean'
  'Cleap/Bridge/G1Query.lean' 'Cleap/Bridge/G1Mutant.lean' 'Cleap/Bridge/G1Scratch.lean'
  # Step G2 (doc/TASK-G2.md): the user's theorem, named public binders, cuts as events.
  'Cleap/Bridge/G2Query.lean'
  # Step G3 (doc/TASK-G3.md): the selection as data, several named inputs.
  'Cleap/Bridge/G3Query.lean'
  # Step G4 (doc/TASK-G4.md): a public pair, the mutant, the negative side, the tutorial.
  'Cleap/Bridge/GraphPair.lean' 'Cleap/Bridge/GraphPrivs.lean' 'Cleap/Bridge/GraphGenPair.lean' 'Cleap/Bridge/NegReply.lean' 'Cleap/Bridge/G4Query.lean'
  'Cleap/Bridge/G4Tutorial.lean'
  # Step G5 (doc/TASK-G5.md): a private witness beside a public input.
  'Cleap/Bridge/PairEnvAtomMixed.lean' 'Cleap/Bridge/G5Query.lean' 'Cleap/Bridge/G5Pair.lean'
  # Step G6 (doc/TASK-G6.md): one representation of a public binder.
  'Cleap/Bridge/Binder.lean' 'Cleap/Bridge/G6Tests.lean' 'Cleap/Bridge/BitType.lean'
  'Cleap/Bridge/G6OrderA.lean' 'Cleap/Bridge/G6OrderB.lean' 'Cleap/Bridge/G6Mixed.lean' 'Cleap/Bridge/G6T2.lean'
  # Step G7 (doc/TASK-G7.md): mixed readers and graphs generated against hand targets.
  'Cleap/Bridge/TargetCompare.lean' 'Cleap/Bridge/G7Client.lean' 'Cleap/Bridge/G7Tests.lean' 'Cleap/Bridge/G7Regressions.lean'
  # Step G8 (doc/TASK-G8.md): a projection in a result; two private binders.
  'Cleap/Bridge/G8Client.lean' 'Cleap/Bridge/G8Privs.lean' 'Cleap/Bridge/G8Tests.lean'
  # Step G9 (doc/TASK-G9.md): dependent bindings; a readable theorem for two witnesses.
  'Cleap/Bridge/G9Read.lean' 'Cleap/Bridge/G9Observe.lean' 'Cleap/Bridge/G9Dep.lean' 'Cleap/Bridge/G9Client.lean'
  'Cleap/Bridge/DetBind.lean' 'Cleap/Bridge/DetTrack.lean' 'Cleap/Bridge/GraphTele.lean' 'Cleap/Bridge/ChoiceBind.lean'
  # Step NEG3 (doc/TASK-NEG3.md): what a complement is.
  'KicsLean/Complement.lean' 'Cleap/Meta/NegClaim.lean' 'Cleap/Bridge/NEG3Complement.lean'
  # Step NEG4 (doc/TASK-NEG4.md): certified negative answers, absence, the runtime atom.
  'KicsLean/NegCertified.lean' 'Cleap/Bridge/NEG4Absence.lean' 'Cleap/Bridge/NEG4Atom.lean'
  'Cleap/Bridge/NEG4ConflictA.lean' 'Cleap/Bridge/NEG4ConflictB.lean' 'Cleap/Bridge/NEG4Tests.lean'
  # Step R1 (doc/TASK-R1.md): a declared rule table and the reply from one run.
  'Cleap/Bridge/NegTable.lean' 'Cleap/Bridge/NegTableGen.lean' 'Cleap/Bridge/R1Client.lean'
  'Cleap/Bridge/R1Tests.lean'
  # Step A1 (doc/TASK-A1.md): absence by inversion, a library of rules.
  'Cleap/Bridge/AbsRules.lean' 'Cleap/Bridge/AbsTests.lean'
  # Step A2 (doc/TASK-A2.md): a case split, projections through bindings, two private unknowns.
  'Cleap/Bridge/AbsCases.lean' 'Cleap/Bridge/AbsCasesTests.lean'
  # Step R2 (doc/TASK-R2.md): the negative request meets the certificate trees.
  'Cleap/Bridge/AbsSearch.lean' 'Cleap/Bridge/LinBounds.lean' 'Cleap/Bridge/R2Tests.lean'
  # Step M1 (doc/TASK-M1.md): one bounded private query through the public commands.
  'Cleap/Bridge/M1Client.lean' 'Cleap/Bridge/M1Tests.lean'
  # Step E11 (doc/TASK-E11.md): the number owner's bridge part, a client of the moved constants.
  'Cleap/Bridge/PeanoBridge.lean' 'Cleap/Bridge/PairEnvAtomField.lean' 'Cleap/Bridge/E11Client.lean'
  # Step A3 (doc/TASK-A3.md): one certificate language, the linear checker's limits.
  'Cleap/Bridge/AbsLibTests.lean'
  # Step R3 (doc/TASK-R3.md): a request says which question it asks.
  'Cleap/Bridge/R3Tests.lean' 'Cleap/Bridge/ValRule.lean'
  # Step M2 (doc/TASK-M2.md): two public endpoints and a private witness.
  'Cleap/Bridge/M2Client.lean' 'Cleap/Bridge/M2Tests.lean'
  # Step R4 (doc/TASK-R4.md): every selection, computed result, generated witness.
  'Cleap/Bridge/R4Tests.lean' 'Cleap/Bridge/WitnessLaw.lean'
  # Step M3 (doc/TASK-M3.md): a result that isn't the private variable.
  'Cleap/Bridge/M3Client.lean' 'Cleap/Bridge/M3Tests.lean'
  # Step M4 (doc/TASK-M4.md): a result that varies with the public input.
  'Cleap/Bridge/M4Client.lean' 'Cleap/Bridge/M4Tests.lean'
  # Step G12 (doc/TASK-G12.md): a binding that always fails, the description of the bindings, the claims table.
  'Cleap/Bridge/G12Agree.lean' 'Cleap/Bridge/G12Bind.lean' 'Cleap/Bridge/G12Bindings.lean'
  'Cleap/Bridge/G12Claims.lean' 'Cleap/Bridge/G12Read.lean' 'Cleap/Bridge/G12Reason.lean'
  'Cleap/Bridge/G12Same.lean' 'Cleap/Bridge/G12Table.lean' 'Cleap/Bridge/G12Undef.lean'
  'Cleap/Bridge/E5Fixtures/ClaimsTable.lean' 'Cleap/Bridge/E5Fixtures/GraphBindings.lean'
  # Step M5 (doc/TASK-M5.md): a sum of two private numbers, excluded by a cover of its fibre.
  'Cleap/Bridge/M5Fibre.lean' 'Cleap/Bridge/M5Client.lean' 'Cleap/Bridge/M5Tests.lean'
  # Step M6 (doc/TASK-M6.md): a requested value answered with a member or an exclusion.
  'Cleap/Bridge/M6Member.lean' 'Cleap/Bridge/M6Lines.lean' 'Cleap/Bridge/M6Client.lean'
  'Cleap/Bridge/M6Tests.lean'
)

# A new step's modules go into a file of its own, scripts/classical-free/<step>.txt (a path on each line, then any
# comment after '#'), so that two steps never edit the same lines; the list above takes no new entry (step I11).
lists=${CLASSICAL_LISTS:-scripts/classical-free}
mapfile -t added < <(sed -e 's/[[:space:]]*#.*$//' -e '/^$/d' "$lists"/*.txt)
[ "${#added[@]}" -gt 0 ] || { echo "check-classical: no module read from $lists" >&2; exit 1; }
migrated+=("${added[@]}")

pattern='(\bopen\s+Classical\b|(^|[^.[:alnum:]_])classical\b|\bClassical\.(byCases|em|choice)\b)'

# Usage: check-classical.sh [FILE ...]  (default: the migrated modules)
if [ "$#" -gt 0 ]; then
  files=("$@")
else
  files=("${migrated[@]}")
fi

status=0
for f in "${files[@]}"; do
  if [ ! -f "$f" ]; then
    echo "check-classical: $f does not exist" >&2
    exit 1
  fi
  # Remove nested block comments and line comments, keeping line numbers.
  if perl -0777 -ne '
      my $s = $_; my $out = ""; my $depth = 0; my $i = 0; my $n = length $s;
      while ($i < $n) {
        my $two = substr($s, $i, 2);
        if ($depth == 0 && $two eq "--") {
          my $j = index($s, "\n", $i); $j = $n if $j < 0; $i = $j; next;
        }
        if ($two eq "/-") { $depth++; $i += 2; next; }
        if ($depth > 0 && $two eq "-/") { $depth--; $i += 2; next; }
        my $c = substr($s, $i, 1);
        $out .= ($depth > 0 && $c ne "\n") ? " " : $c;
        $i++;
      }
      my $ln = 0; my $bad = 0;
      for my $line (split /\n/, $out, -1) {
        $ln++;
        if ($line =~ /'"$pattern"'/) { print STDERR "'"$f"':$ln: $line\n"; $bad = 1; }
      }
      exit($bad ? 0 : 1);' "$f"; then
    status=1
  fi
done

if [ "$status" -ne 0 ]; then
  echo "check-classical: classical principle used directly in a migrated module (above)" >&2
  exit 1
fi
echo "check-classical: ${#files[@]} migrated modules use no classical principle directly"
