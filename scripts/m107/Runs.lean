import Cases

/-! # Step M107: the runs. PROTOCOL.md says what is compared. One line for each request and copy: tag, copy, median and largest time in microseconds, whether the theorem is there, the error. -/

open Cleap.Source (Total)
open Cleap.Bridge.NegTable Cleap.Bridge.M19Cert Cleap.Bridge.M23Round Cleap.Bridge.M98Client M107Cases

/-! The sizes that were tried while the repairs were written, then the others. -/
size 1
size 501
size 2001
size 8001
size 1001
size 3001
size 5001
size 12001
size 16001
size 20001

/-! A public number that no line of the evidence uses. -/
trial "unused-2001" (boxes.replyAny (Request.any (boxes.input 2001 1)) runBoxes) by (.guards (by_ 1))
trial "unused-2001-wrong" (boxes.replyAny (Request.any (boxes.input 2001 1)) runBoxes) by (.guards (second 1))

/-! A long derivation, written out and as a function. -/
trial "copies-100" (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards (copies 100 1))
trial "copies-400" (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards (copies 400 1))

/-! Added for step M107A: lengths around the one where the reading stops, and a long derivation at a large number. -/
trial "copies-200" (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards (copies 200 1))
trial "copies-300" (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards (copies 300 1))
trial "copies-100-at-2001" (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.guards (copies 100 2001))

/-! A value. `Total.ofNat` is the proof that the number is total; without it `rfl` counts. -/
trial "value-2002" (oddSame.reply (Request.make oddSame.input (.ofNat 2002) ((isTotal_iff _).mpr (Total.ofNat 2002))) runSame) by (.value (by_ 1))
trial "value-1-line" (oddSame.replyAny (Request.any oddSame.input) runSame) by (.value (by_ 1))

/-! A sum of the guards, and no derivation. -/
trial "sum-2001" (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.rule (.inl (.freeN 3 [0, 1])))

/-! The largest number with the right end, for each copy. -/
edge "accepted" 20000 right
edge "line named" 20000 wrong
