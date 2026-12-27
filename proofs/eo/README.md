# Skepe, the calculus of Eremos's proofs

*Skepe* (σκέπη) is Greek for a cover, and for shelter. A proof in this calculus is made of covers: lists of
facts, one of which must hold. A refutation is a cover with nothing in it.

These files declare the sorts and operators of SMT-LIB in
[Eunoia](https://github.com/cvc5/ethos/blob/main/user_manual.md), for the proofs that Eremos will print. There
are no rules yet, and nothing prints proofs. The [plan](../../docs/plan.md#milestone-7-proof-output) says what
comes next.

| Path | What it holds |
| --- | --- |
| [`theories/`](theories) | sorts and operators, one file for each theory |
| [`programs/`](programs) | the programs that these need |

They declare every operator that the reader accepts, and some that it does not, such as those on tuples
and sequences.

## Where they come from

They are a copy of files of CPC, the calculus in which cvc5 prints proofs, from
[revision `68ebcc2c`](https://github.com/cvc5/cvc5/tree/68ebcc2c1706e2b963ef0ef5c12bac7d330b4542/proofs/eo/cpc)
of cvc5 (2026-12-26). [cvc5's license](../../licenses/cvc5-COPYING) applies to them.

**Eremos maintains its copy separately.** It may change in any way that its own rules need. Nothing compares it
with CPC, so somebody has to bring over a correction that is made there. So far there is one difference:

- `theories/Quantifiers.eo` includes `theories/Strings.eo`, because it uses the sort `String`. Every file loads on
  its own that way.

## Checking them

[Ethos](https://github.com/cvc5/ethos) says `correct` if a file is well-formed:

```sh
ethos --parse-signature proofs/eo/theories/Quantifiers.eo
```

This was done for each file with revision `74756fb0` of Ethos, which is the one that cvc5 uses at the revision
above. CI does not do it yet.
