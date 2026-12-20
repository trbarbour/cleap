import Cleap.Bridge.V18KeyBase

/-!
# Cleap.Bridge.V18KeyForge: a second record key under one declaration name (step V18, T4)

A fixture. It writes a key under `V18KeyBase.keyed.G`, as a second generator recording the same
declaration would; its hash is the current body's, so only the duplication is wrong. Imported
together with `V18KeyBase`, the validator must refuse rather than pick one by import order
(`Cleap.Meta.PairGen.findRecordIn`; `V18Tests`, T4).
-/

namespace Cleap.Bridge.V18KeyForge

open Lean

run_cmd do
  let D := ``Cleap.Bridge.V18KeyBase.keyed.G
  let some ci := (← getEnv).find? D | throwError "no {D}"
  let some v := ci.value? | throwError "no body"
  modifyEnv fun env => Cleap.Meta.recordKeyExt.addEntry env
    (D, { lift := `Cleap.Bridge.V18KeyBase.keyed, unit := `Cleap.Bridge.V18KeyBase.keyed,
          module := `Cleap.Bridge.V18KeyForge, hash := v.hash })

end Cleap.Bridge.V18KeyForge
