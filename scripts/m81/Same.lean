import Text
import Cleap.Bridge.M81Shown

/-!
# The message that is measured is the message of the theorems (step M81)

Step M65's reader has its own copy of the text of `#logic_neg_show`, which the arms display. The theorems of `Cleap/Bridge/M81Shown.lean` are about the copy there. They are the same function.
-/

open Cleap.Bridge.M65Reply (valueText anyText)

theorem value_text : valueText = Cleap.Bridge.M81Shown.valueText := by
  with_unfolding_all rfl
theorem any_text {a : Cleap.Source.Ty} : (anyText : List String → Cleap.Bridge.M65Reply.AnyReply a → String) = Cleap.Bridge.M81Shown.anyText := by
  with_unfolding_all rfl
