# Seeing what Eremos does

Five options show how Eremos gets to an answer, and what it does when it does not get there:

- `-o strategy` prints a line for each step of the strategy as soon as it is done: which engine runs, and what its
  parts do. These lines go to standard output, among the answers.
- `--stats` prints numbers about the whole run to standard error at the end. It also does so if the program
  is told to stop, for example by `timeout`. They then say what was running.
- `--proof FILE` writes a proof of the first `unsat` to a file. [Another program can check it](../proofs/eo/README.md).
- `--dump-proofs` prints a proof after each `unsat`, between a line `(` and a line `)`, as in cvc5.
- `--check-proofs` makes a proof after each `unsat` without printing it. It says on standard error if there is none, or
  if some steps have no rule. It does not check the steps, which only Ethos does.

None of them changes the search or an answer. Names and lines can change when the solver does, so a script
that reads them has to be ready for others.

## The trace

```console
$ cat example.smt2
(declare-fun f (Int) Int)
(declare-fun g (Int) Int)
(assert (forall ((x Int)) (! (= (g (f x)) x) :pattern ((f x)))))
(assert (forall ((x Int)) (=> (> x 0) (> (f x) x))))
(assert (or (= (f 3) (f 4)) (< (f 5) 5)))
(check-sat)
$ eremos --engine cover -o strategy example.smt2
(driver read :checks 1 :assertions 3 :terms 23 :quantifiers 2 :time 0.000229)
(driver prepare :terms 23 :time 0.000021)
(engine cover :limit 10000000000)
(cover attempt :way full :limit 10000000000)
(cover search :decisions 1 :propagations 6 :tried 4 :steps 122 :time 0.000314)
(cover e-matching :instances 4 :terms 16 :time 0.000051)
(cover search :conflicts 1 :propagations 54 :tried 2 :steps 374 :time 0.000209)
(cover e-matching :instances 1 :terms 6 :time 0.000021)
(cover search :result refuted :conflicts 1 :propagations 6 :steps 66 :time 0.000028)
(cover check :accepted true :checked 59 :time 0.000082)
(engine cover :answer unsat :time 0.000737)
unsat
```

A line has the engine (or `driver` for what all of them need), the part of it that has worked, and what it has
done. Times are in seconds. That of a part is the time since the line before, and that of an engine is all of
its time. Numbers that are `0` are left out. The form is that of `-o inst-strategy` in cvc5.

| Line | What it says |
| --- | --- |
| `driver read` | a problem was read and its sorts were checked. The numbers are its assertions, its terms (each one once), and its quantifiers |
| `driver prepare` | the problem was [rewritten](../Eremos/Rewrite.lean), and now has `:terms` |
| `driver round` | all engines that are left get a turn, each with more steps than before |
| `engine NAME :limit N` | an engine starts, and gives up after `N` steps |
| `engine NAME :answer A` | it is done. If it does not know, it says the `:reason` |

The **cover** engine goes back and forth between a search and more terms:

| Line | What it says |
| --- | --- |
| `cover attempt` | a search starts from the beginning. The `:way` is `no-new-terms`, `full`, `all-products` (multiply inequalities), `roots` (guess roots of polynomials) or `strategy` (follow the winner of a game) |
| `cover search` | it searched without new terms, and stopped with a `:result` (`refuted`, `model` or `limit`), for a restart, or because it needs more terms |
| `cover e-matching` | instances from terms that matter in the cell and match a pattern |
| `cover e-matching-all` | the same with all terms |
| `cover enumeration` | instances with all terms of the right sorts, whatever the patterns say |
| `cover model-based` | instances that are false in a model |
| `cover strategy` | instances that the winner of a game chooses |
| `cover skolemization` | terms for which quantifiers are false |
| `cover model-check` | a search for terms for which a quantifier is false in the model, which `holds`, is `wrong` or is `unknown` |
| `cover certificate` | a refutation of the quantifiers being false in the model |
| `cover game` | linear real arithmetic with alternating quantifiers, played as a game between two players |
| `cover equations`, `arrays`, `sets`, `datatypes`, `products`, `sums`, `bits`, `strings` | what a theory asked for: equations to split on, reads, members, fields, facts about products or bits, and so on |
| `cover check` | the proven checker looked at the evidence, which has this many steps |

The search inside `model-check` and `certificate` has no lines of its own, because there would be too many. Its
numbers are part of the statistics, and its time is part of these two lines.

The **circuit** engine builds one circuit and refines it:

| Line | What it says |
| --- | --- |
| `circuit build` | gates for all terms |
| `circuit simplify` | the clauses for them, simplified |
| `circuit search` | clause learning. Without a `:result` it only forgot clauses that it had learned, and goes on |
| `circuit refine` | a model was wrong about functions, arrays or numbers. These facts say so |
| `circuit check` | the proven checker looked at the refutation, which has this many learned clauses |

The **repair** engine has one line, `repair search`, with how many times it changed a constant (`:moves`) and
started again (`:restarts`), and the fewest assertions that were `:wrong` at the same time.

## The statistics

Each line has the form `NAME = VALUE`, as in cvc5, and the lines are sorted by their names. A name starts with
the engine. Numbers are sums over all turns of an engine and over all questions in a script. Those with
braces say how much each part has.

| Name | What it counts |
| --- | --- |
| `ENGINE::runs`, `::answers` | how often the engine had a turn, and how often it knew the answer |
| `ENGINE::steps` | the steps that `--steps` limits |
| `ENGINE::time`, `::time::total` | the time of each part. What is between them is `other` |
| `cover::conflicts`, `::decisions`, `::propagations`, `::restarts` | cells that were refuted, cells that were split, facts that followed, and searches that started again without forgetting what they had learned |
| `cover::instances`, `::instances::total` | instances of quantifiers, by the strategy that found them |
| `cover::tried`, `::repeated` | matches that were evaluated in the cell, and how many of the instances were there already |
| `cover::models` | models in which quantifiers were checked |
| `cover::requests` | what theories asked for |
| `cover::terms` | terms that were added |
| `cover::pivots` | pivots of the simplex method |
| `cover::attempts`, `::checked` | searches from the beginning, and steps of evidence that were checked |
| `circuit::gates`, `::clauses`, `::facts` | the size of the circuit, the clauses that the search got, and the facts that refined it |
| `circuit::conflicts`, `::decisions`, `::propagations`, `::restarts`, `::pivots`, `::checked` | as for covers |
| `repair::moves`, `::restarts` | as in the trace |
| `driver::checks`, `::assertions`, `::terms`, `::quantifiers`, `::rounds` | questions to the solver, what they had, and the rounds in which engines took turns |
| `proof::rules`, `::rules::total` | only with `--check-proofs`, `--dump-proofs` or `--proof`: the steps of the proofs, by their rule |
| `proof::assertions` | assertions that the proofs need. `driver::assertions` has all of them |
| `proof::missing`, `::missing::total` | steps with the rule `todo`, by what is missing. Without such steps, there is no such line |
| `proof::made` | proofs |
| `proof::time`, `::time::total` | the time to `explain` the evidence as steps, and to `print` these |
| `driver::filename` | the file with the script |
| `driver::running`, `::pending` | only if the program was stopped: the engine at that time, and the time since the last event |
| `global::totalTime` | the time since the program started |

Some have a counterpart in other solvers. They do not count exactly the same, so compare orders of magnitude.

| Eremos | cvc5 (`--stats --stats-internal`) | z3 (`-st`) |
| --- | --- | --- |
| `cover::instances::total` | `Instantiate::Instantiations_Total` | `:quant-instantiations` |
| `cover::instances` | `theory::quantifiers::inferencesLemma` | |
| `cover::repeated` | `Instantiate::Duplicate_Inst_Eq` | |
| `cover::conflicts`, `circuit::conflicts` | | `:conflicts` |
| `::decisions`, `::propagations`, `::restarts` | | `:decisions`, `:propagations`, `:restarts` |
| `ENGINE::steps` | `resource::resourceUnitsUsed` | `:rlimit-count` |
| `proof::rules`, `::rules::total` (`--check-proofs`) | `finalProof::ruleCount`, `::totalRuleCount` | |
| `proof::made` | `finalProofs::numFinalProofs` | |
| `global::totalTime` | `global::totalTime` | `:total-time` |

A decision of the cover engine can split the values of a number or a bit-vector, and not only those of a Boolean.
Its propagations are changes of what is known about a term.

## Proofs

A proof says why the assertions contradict each other, in steps that each follow from others by a rule. The
[calculus](../proofs/eo/README.md) has an example, and says how to check a proof with Ethos.

- **It is made after the answer.** The search does not know whether somebody wants a proof. The program prints `unsat`
  and then works out the proof from the evidence that the checker accepted. Without one of the three
  options for proofs, this never happens, so `--stats` alone says nothing about them.
- **It has only what the contradiction needs.** Steps on which nothing depends are left out.
- **It can have gaps.** A step without a rule has the rule `todo`, and Ethos then answers `incomplete`.
- **It belongs to one question,** and has the assertions that are in force there. A script can have several, and `push`
  and `pop`. Ethos compares a proof only with a script that has one question.

To see only what a proof is made of:

```console
$ eremos --check-proofs --stats example.smt2 2>&1 | grep proof::
proof::assertions = 3
proof::made = 1
proof::rules = { chain: 1, clash: 2, cong: 1, cover: 3, exclude: 6, instance: 3, linear: 1, linear_goal: 5, read: 3, select: 1 }
proof::rules::total = 26
proof::time = { explain: 0.754ms, other: 0.003ms, print: 0.277ms }
proof::time::total = 1.035ms
```

This proof uses 3 instances of quantifiers, of the 5 that `cover::instances::total` counts for the search.

## How it works

An engine is a pure function, so it cannot print. It returns a [computation that tells events](../Eremos/Traced.lean).
The [program](../Main.lean) runs it, and [makes lines and sums](../Eremos/Statistics.lean) of the events. The
theorems about answers are about the result of that computation, and
[`Traced.run_eq`](../verification/EremosProofs/Traced.lean) says that the program gets the same, whatever it does with
an event. So an engine can tell anything without a new proof, and a new part needs no change to the program.
