# Answers: fix the request, or change the input

**The five predictions.**

| Question | Answer | The words that say it |
| --- | --- | --- |
| 1. Ada, 5 shifts | possible | `has a result: 5` |
| 2. Ada, 9 shifts | not possible, and nothing from 7 on is, and nothing up to 4 | `no result is 9 or more`, and for 7 `no result is 7 or more` |
| 3. The desk, 500 euros | 510, ten more. Downwards it is 485 | `exactly` |
| 4. The desk, 201 hours | no: 194 and everything below stays open, down to 1. In fact it works | `is needed`, without "exactly" |
| 5. The desk, 160 hours | the reply doesn't say. In fact there is none | `is needed`, and `whether that is enough is undecided` |

**1. 194 hours.** Ask for the nearest open number by itself:

```sh
cat >> "$work/Fix.lean" <<'LEAN'
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 194) (grant := 4345))) run
LEAN
lake env lean "$work/Fix.lean"
```

```text
has a result: 38, by alternative 1 of 2, with ada = 17, ben = 21 and agency = 0
```

The change of 7 that was "needed" is enough too, and one question settled it. **Lean hadn't said so, and it was right not to:** it hadn't proved it.

**2. 152 hours.** Again seven hours less were needed, and this time they aren't enough:

```sh
cat >> "$work/Fix.lean" <<'LEAN'
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 153) (grant := 3435))) run
#logic_neg_find desk.replyAny (Request.any (desk.input (hours := 152) (grant := 3435))) run
LEAN
lake env lean "$work/Fix.lean"
```

```text
no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 153 ≤ 4·ada + 6·ben + 8·agency
```

```text
has a result: 31, by alternative 1 of 2, with ada = 17, ben = 14 and agency = 0
```

**3. The numbers are 5 euros and 8 hours.** Whether 5 euros or 8 hours are "smaller" is for you to say. Lean doesn't compare them.

```sh
cat >> "$work/Fix.lean" <<'LEAN'
#logic_neg_find (changing := grant) desk.replyAny (Request.any (desk.input (hours := 40) (grant := 1000))) run
#logic_neg_find (changing := hours) desk.replyAny (Request.any (desk.input (hours := 40) (grant := 1000))) run
LEAN
lake env lean "$work/Fix.lean"
```

```text
grant: exactly 5 more is enough (1005), by alternative 1 of 2; exactly 5 less is enough (995), by alternative 1 of 2
```

```text
hours: exactly 8 less is enough (32), by alternative 2 of 2
```

Each line keeps the other input as it is. No line speaks about changing both.

**4. Upwards.** Everything up to 4 is excluded, so ask for more:

```sh
cat >> "$work/Fix.lean" <<'LEAN'
#logic_neg_show (explaining) alone.reply (Request.value (alone.input (hours := 20) (most := 6)) (.ofNat 4)) runAlone
#logic_neg_find (changing := most) alone.replyAny (Request.any (alone.input (hours := 20) (most := 4))) runAlone
LEAN
lake env lean "$work/Fix.lean"
```

```text
how much is excluded: no result is 4 or less
by guard 1 alone:
  guard 1: 20 ≤ 4·ada
```

```text
no result at this input, since these can't hold together:
  guard 1: 20 ≤ 4·ada
  guard 2: ada ≤ 4
most: exactly 1 more is enough (5)
```

With at most 6 shifts the request was wrong. With at most 4 no request can be right, so the input has to change.
