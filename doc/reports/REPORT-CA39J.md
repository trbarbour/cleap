# CA39J. Replace the stopped transcript before appending

A single writer can discard an incomplete final line without losing a complete record, even if recovery itself stops repeatedly. Keep the original visible while staging the complete prefix. Sync and close that copy, atomically replace the original, sync the containing directory and reopen the public path before appending. Never append through a handle opened before replacement.

[Brief](../TASK-AGDA-CA39.md#ca39j) · [Proof](../../agda/clients/CA39J/Replace.agda) · [Trace](../trace/CA39J.md)

## Contract

The owner supplies a fixed layout and a valid sequence of complete CA38J records followed by a suffix with no newline. CA38J.cut-anywhere yields such a decomposition for any character prefix of a printed transcript. Recovery runs the actual CA38J.read-all and reprints only the complete records. It returns the discarded characters separately. A malformed complete line blocks recovery. The theorem assumes the records came from the printer. Syntactic acceptance alone does not certify the query, rows, command history or transition numbers.

1. Read the public path. Ignore abandoned temporary files. Create a fresh private file on the same filesystem in the same directory. Write the complete prefix, checking all errors. No staging bytes are published during this operation.
2. Sync the new file, close it and replace the public path with a single atomic rename. Sync the directory. An error stops the sequence. Start again from the public path before trying to append.
3. Reopen the public path and append from the recovered record boundary. Sync to acknowledge durability. If interrupted, recover again and decide the next command from the records actually there.

This assumes an existing durable path in a trusted directory, exclusive ownership, no competing writer or link substitution, and a filesystem that honours file and directory sync. Before rename the old path survives. Between rename and directory sync the path after a crash must be either the unchanged old image or the entire new one. A synced rename must persist. Interrupted appends must preserve old content followed by a character prefix of the intended append. These are explicit assumptions. A filesystem that loses both names, publishes torn staged data or reorders appended blocks falls outside the proof. ASCII gives one byte per character here. Metadata preservation, stale temporary file cleanup, failed media and arbitrary UTF-8 byte cuts are outside this study.

## What was proved

[Replace](../../agda/clients/CA39J/Replace.agda) models the public image at each possible interruption. The temporary contents during writing are arbitrary. The staged file has to be complete at publication. `correct` identifies both the prefix and the discarded suffix. `simulates` connects the phase model to the actual parser result. `invariant` and `restart` allow any finite list of interruptions, including a second interruption before or after replacement. A discarded suffix may already be gone after a successful rename. The proof does not promise an enduring log of discarded bytes.

After sync, `append-cut` splits any interrupted append into a prefix of complete new records and an unfinished suffix using CA38J.cut-anywhere. The result satisfies the same invariant. `after-retries` runs the final sync and append from the parser result after any number of interrupted attempts. `published` proves the final parse of a complete append, preserving order and repeated lines. The owner must decide which records are still due. Reissuing a command whose output is already complete can duplicate it.

[Controls](../../agda/clients/CA39J/Controls.agda) reproduces CA38T's glued line. Appending `0,1 | 20 cut` with its newline directly to `0,1 ` yields a parseable page with the row twice. Recovery on the fragment returns an empty prefix and the four discarded characters. The same append to that prefix yields one row.

## Linux observations

Run `python3 agda/ca39j/interrupt.py`. The test owns only a temporary directory. It starts from a complete first page followed by eight characters of the next. A child exits without cleanup after each operation including every single-byte write, the syncs, close, replacement and reopening. The parent reads the public name, checks the expected bytes and repeats with a second interruption at every recovery operation. Each restart uses a fresh staging name. For these known valid ASCII fixtures the harness locates the last newline. The Agda proof separately checks the parser.

All **41 first stops and 836 ordered pairs of stops** reached the exact two-page file on final recovery, appending only when the second page was incomplete. The unsafe control produced the glued line. This tests process interruption on Linux with the kernel still running. The old-after-rename alternative is covered in the model. No machine crash was induced.

For manual recovery, preserve the original separately, inspect the complete lines with the intended layout and keep the unfinished suffix aside. Replace the path with the verified complete prefix before resuming. If a complete line is malformed or the command behind the last page is unknown, stop and verify the source history. The tests do not operate on any user transcript.

## Checks

Base #1761 (`ab819a023895d5cc5451345a831ba019b23b910b`). From agda, `agda clients/CA39J/Controls.agda` passed with Agda 2.8.0.2 and Cubical 0.9, safe mode and fatal warnings. The dependency graph has 48 modules, including CA11B.Strict in verified core and no Agda.Builtin.Strict. The refused module fails with UnequalTerms on the extra row. The inventory and trace checks are listed in the trace. The Nix audit and full CI suite require a separate host.
