import Cleap.Tests.E13Base

/-!
# Cleap.Tests.E13ProvA: the provider of `tw.toRef_rec` (step E13.2, T2)

doc/TASK-E13.md S1, S3. Derives the lemma and registers itself as its provider.
-/

run_meta discard <| Cleap.Meta.PairGen.recToRef `Cleap.Tests.E13Base.tw.L

#logic_provider Cleap.Tests.E13Base.tw.toRef_rec
