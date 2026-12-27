# Step M132: what is compared, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M132. Base: d6dcdf9a6a772216f3024df88c2bca27dafd68fc, which has M116. No command, limit or message changes. `M132Policy.confirm` does the whole work of `#logic_neg_confirm` for supplied evidence, the installation of the theorem included.

## The two policies

After a check that fails, a reason is read by reduction.

- **every**: the kernel proves every reason before it is said (M116).
- **recovered**: only a reason that is read after the check *stopped* is proved. After a finished check that rejected the evidence, the reason is said as read.

## Requirements

- **P1.** Both accept the same evidence, install the same theorem, and leave the same environment as the command.
- **P2.** After a stop both say the same, and a reason only with a proof.
- **P3.** The difference in what a reason rests on is stated as theorems about the function that runs.
- **P4.** A reason that belongs to other evidence is noticed by `every`. By `recovered` it is noticed only after a stop.
- **P5.** An interruption between two phases is thrown on, and nothing is left, not even the lemma of an accepted check.
- **P6.** The same check again and again under a limit that suffices for one gives the same answer each time, as machine code and interpreted.

## The runs

The 46 requests of `scripts/m116`, each by the command, by `every` and by `recovered`, under three settings: Lean's usual limits; a depth of 20,000 for the reading; a depth of 40,000 for the reading and for the proof of the reason. The third is new here: without it no request had a reason
after a stop, since reading at 5,001 needs a depth of about 20,004. The command runs under the first only. Three runs each after one that isn't counted, in an order that rotates. Every run is a whole command from the elaborated terms on, and what it adds is taken back.

For each request: the answer against the truth (M116's rule for a wrong claim), whether accepted evidence leaves what the command leaves, and the median of three.

## The rules

- A wrong claim, an answer that differs between runs, or accepted evidence that leaves something else fails the experiment.
- Expected numbers from M116: the command accepts 9, gives 12 reasons and stops at a limit for 25. With the usual limits 9, 12, 17 without a reason and 8 undecided, and with the deeper reading 9, 29, 0 and 8. Other numbers are reported as a difference.
- **Cost.** Compared at the median over the requests of a group, and by the largest single difference. `recovered` is worth its weaker statement only if it saves 10% or more of a refusal. For accepted evidence 5% more than the command is a loss.
