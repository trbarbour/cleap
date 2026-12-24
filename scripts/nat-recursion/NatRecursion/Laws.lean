/-!
# Definitions that changed between the versions, and are equal

A law says of one definition of Lean's library, whose text differs from the baseline's and which the kernel doesn't
convert to it, that both are the same function (doc/TASK-I17E.md J5). The judge puts the baseline's own text on the
left side and lets the kernel check that the law says so. Then a statement about the one is a statement about the
other, by rewriting.

Each needs `propext` and `Quot.sound` at most. The judge checks that, too.
-/

namespace NatRecursion

theorem loop_eq : ∀ (l : List UInt8) (b : ByteArray), List.toByteArray.loop l b = ⟨⟨b.data.toList ++ l⟩⟩
  | [], b => by
    obtain ⟨⟨d⟩⟩ := b
    show (⟨⟨d⟩⟩ : ByteArray) = ⟨⟨d ++ []⟩⟩
    rw [List.append_nil]
  | a :: l, b => by
    obtain ⟨⟨d⟩⟩ := b
    refine (loop_eq l _).trans ?_
    show (⟨⟨d.concat a ++ l⟩⟩ : ByteArray) = ⟨⟨d ++ a :: l⟩⟩
    rw [List.concat_eq_append, List.append_assoc]; rfl

/-- 4.36.0 builds the array byte by byte, and 4.37.1 has it at once. -/
theorem utf8Encode : (fun l : List Char => (l.flatMap String.utf8EncodeChar).toByteArray) = List.utf8Encode :=
  funext fun _ => loop_eq _ _

end NatRecursion
