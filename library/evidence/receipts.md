# Can you issue a negative receipt?

M028 · [#191](https://github.com/emanuelelongoni/arche/issues/191) ·
[Offline lesson](../study/receipts.html) · [Drafts](../atoms/cat-receipts/) ·
[Blueprint](../clusters/cat-receipts.json) ·
[Lean source](../../lean/Arche/Lessons/Category/Receipts.lean) ·
[Public import](../../tests/receipts.lean)

Opening key `M028/S.p474-477/implication/terminal-arrow`. This guide contains answers.

## Entrances

* [The unsigned form](../study/receipts.html#desk) uses membership and a classical
  split on each desk. The shorter entrance keeps both the assumption and the notation. A receipt names **all** desks where it is valid.
  Merely observing that the first desk lacks a signature does not tell the clerk
  whether it is safe to issue a lasting negative receipt. Keep the table hidden
  while testing this. Each hint is optional. The first asks about persistence,
  the second about greatestness.
* [The arrow category](../study/receipts.html#arrows) needs functions and
  composition. The source of a subobject is itself a function. Try to
  reconstruct each test square. The terminal probe only detects the first
  end and its forced image. Why change probes to detect the other end?
  The Set comparison assumes the order identification by image and
  classical cases. These assumptions are stated before the solution.
  The last paragraphs give orientation for Smith’s later chapters.
* [The fork](../study/receipts.html#fork) starts with three desks.
  Here recovery under two negations at **one input** still leaves a gap.
  What goes wrong if you leave b out of the picture? Each hint uses
  just this task. A reader who has used the two-desk solution is practising
  a related method. The calculation at {s} leaves open whether every
  input in the fork is recovered by double negation. Both this solution
  and the arrow argument link to the start of the two-desk question.
  Writing desk notes adds a link straight to them. Clearing them hides it.
* [The survey key](../study/sierpinski.html#file) uses 1 for the open singleton.
  Compare its permitted sets with the receipts, then close the detour tab
  and follow “Resume my receipts”. The complement of {1} fails the same
  persistence test. Both tasks and notes work with scripts disabled.
  Browser Find may then open native disclosures. The notes are local until
  reload. No grade or durable study history is recorded.

## Identity and scope

The published catalogue, old crosswalk, pending mentions and the local
integration at `f239d10b` have no competing arrow-category calculation.
The open group work was compared at local revisions `965f6f91` and
`96bcf7e5`. No held work, ledger entry or owner status changes.

* [The up-set definition](../atoms/order/grp.order.interval-and-down-set.yaml)
  in G.order.035 gives the order convention. G.order.012 contains the
  [powerset lattice](../atoms/order/grp.order.eg-power-set-lattice.yaml)
  and its [Boolean example](../atoms/order/grp.order.eg-power-set-boolean-algebra.yaml).
  Use the complement part only. The characteristic inclusion test for
  implication and the comparison of the two categories are new here. No
  assessment of the subgroup claims or whole batches is inferred.
* [The two-reading topology](../atoms/top-separation/top.sep.example.yaml)
  already has exactly this enumeration and order of cases. Reuse its
  declaration directly. The [survey](../atoms/top-sierpinski/top.sierpinski.rows.yaml)
  also uses that key. Neither continuity nor open-set vocabulary gates
  the two desk questions.
* [Injections](../atoms/cat-cues/cat.cues.subobject.yaml) and
  [mutual factorisation](../atoms/cat-cues/cat.cues.equivalent.yaml) apply
  in Set. [Classifier in Set](../atoms/cat-cues/cat.cues.classifier.yaml)
  leaves T7 open. The [monic](../atoms/cat-cancel/cat.cancel.mono.yaml)
  cancellation test applies to squares. A test using global elements in groups, as in
  M091 `c99cd041`, cannot settle either probe calculation here.
* M027 uses [classical membership](../atoms/cat-polarity/cat.polarity.classical.yaml)
  in the [book club](../study/polarity.html#return). We use the same
  external assumption twice. For an arbitrary record we split on whether
  desk 0 occurs, then on desk 1 if needed. In Set we split on membership
  in A for the implication formula and the covering equation. Neither
  use grants a classical complement inside the arrow category. In this
  lesson “receipt” means a persistent set of stages, independent of any
  previous key chart.
* The [iteration object](../atoms/cat-recursion/cat.recursion.nno.yaml)
  supplies Smith’s terminology. C1 concerns splitting an
  [epic](../atoms/cat-cancel/cat.cancel.epi.yaml) by a
  [section](../atoms/cat-cancel/cat.cancel.section.yaml). The
  [family version of choice](../atoms/order/grp.order.axiom-of-choice.yaml)
  asks another question. No equivalence or independence claim is made.

## Proof map

Read `Arche.Receipts` in the [module](../../lean/Arche/Lessons/Category/Receipts.lean).
Desk labels 0 and 1 are false and true in Bool. They are indices.
`noneHere`, `signed` and `both` are sets with persistence proofs.
The subobjects belong to Arrow (Type u) for each fixed universe u.

| Argument | Steps to inspect |
| --- | --- |
| [Desk hint 1](../atoms/cat-receipts/x.cat.receipts.desk.yaml) | [Arche.TwoMaps.fourSets](../../lean/Arche/Lessons/TwoMaps.lean#L144) splits first at 0, then at 1 in each branch. This exhausts **all four** subsets before testing persistence. The public import applies it to arbitrary subsets of Bool. |
| [List and bounds](../atoms/cat-receipts/cat.receipts.lattice.proof.yaml) | `listRecords` takes a **persistent** record and uses the 0-first split in [Separation.readings](../../lean/Arche/Lessons/Separation.lean). `chain` uses 1 then 0 as strictness witnesses. `meet` and `join` carry the persistence arguments. `meetTest` and `joinTest` compare both ways. `lattice` assembles these results. |
| [Order test](../atoms/cat-receipts/cat.receipts.implication.proof.yaml) | `implies` tries the whole set first. `greatest` compares X with A in the remaining case. If X is smaller it must fit inside B, otherwise A would fit. `table` checks all nine branches by these inequalities. `implication` includes the equivalence on arbitrary inputs. |
| [Desk](../atoms/cat-receipts/x.cat.receipts.desk.solution.yaml) and [failure](../atoms/cat-receipts/cat.receipts.desk.witness.yaml) | `failure` identifies the ordinary complement, shows why it is inadmissible, reads row P and excludes every rival by greatestness. `desk` includes the list, operations, test, table and witness. Hint 1 continues with the persistence checks for meet and join. Hint 2 uses the two cases in `greatest`. |
| [Terminality](../atoms/cat-receipts/cat.receipts.terminal.proof.yaml) and [two probes](../atoms/cat-receipts/cat.receipts.probes.proof.yaml) | `forget` and `forced` give `terminalForm`. In `probes` cancel m after uniqueness at the target. Evaluate the left component of `firstProbe` and the right component of `secondProbe`. Conversely `sameEnds` compares both functions. |
| [Classes](../atoms/cat-receipts/cat.receipts.order.proof.yaml) | `support` forwards a witness. `placement` uses subtypes of a singleton. `realise` proves monicity. `readClass` descends through Mathlib’s quotient by isomorphism. `forward` and `factor` prove the two comparisons. Classical choice selects an existing element of a subsingleton in each occupied target. `realise_support` and antisymmetry give the two inverses of `records`. |
| [Excluded middle directly](../atoms/cat-receipts/cat.receipts.excluded.proof-direct.yaml) | `excludedDirect` splits by `listRecords`. Its local `ruleOut` takes the signed class itself as a common lower bound for either nonempty candidate and uses `extremes` for strictness above bottom. Bottom works. The proof compares upper bounds to identify the join and shows it lies strictly below top. |
| [Excluded middle via implication](../atoms/cat-receipts/cat.receipts.excluded.proof.yaml) | `transport` translates meet, join and implication tests on arbitrary subobjects. In `excluded`, `meetTest` exhibits the meet as a common lower bound. Disjointness puts that meet below bottom. `greatest` and row P of `table` force the candidate below bottom. The upper bound and strictness tests give the same conclusion as in the direct argument. |
| [Order by image in Set](../atoms/cat-receipts/cat.receipts.image.yaml) | `classicalOrder` quotes Mathlib’s `Types.subobjectEquivSet`. To verify the value on any monic, `imageOfMono` transports range witnesses along the two directions of the isomorphism between the chosen representative and the given injection. The Set statement and proof both require this order correspondence. Since #518 the statement has a [written proof](../atoms/cat-receipts/cat.receipts.image.proof.yaml), certified by `subsets` in `Subobjects.lean` without Mathlib’s correspondence. |
| [Set](../atoms/cat-receipts/cat.receipts.set.proof.yaml) | `classicalCase` splits membership, excludes the outside alternative, then proves disjointness and coverage. `setNegative` substitutes ∅. This is external classical reasoning, separate from a splitting axiom inside the category. |
| [Fork](../atoms/cat-receipts/x.cat.receipts.fork.solution.yaml) and [witness](../atoms/cat-receipts/cat.receipts.fork.witness.yaml) | `Negative` requires persistence of both inputs, disjointness and greatestness against every competitor. `fork` excludes s then b, then r then b, and tests the actual union. Both hints are parts of these two exclusions. |

This external model interprets propositional operations by order. It does
not prove the full topos assertion in T7 or identify the operations with
Smith’s classifier arrows. His equaliser proof of 258 is a separate route.
There is no claim of soundness or completeness for an entire logic.

## Source and continuing assignment

Peter Smith, *Introducing Category Theory*, third edition 3.4a. The supplied
copy matched the commissioned SHA-256. The ten linked maps distinguish
physical PDF pages, print pages, vertical offsets in points and original
practice. The other rows are continuing survey work. All 23 surveys stay
open under #191. Prefix each row with `M028/` and append `/survey/source`.
Include every diagram, argument, informal question and separately located
answer. Carry arguments over the boundary to their end and add backlinks.

| PDF key | Print | Remaining work |
| --- | --- | --- |
| [S.p438-441](../sources/S.p438-441.arrows.json) | 420–423 | Start with `M028/S.p438-441/classifier/arrow`. Preserve the T7 prompt at PDF 440, y 528.4 through 441. Construct its classifier and prove the pullback and uniqueness for every mono, beyond Sub(I). Keep Definition 151, 233–235, all examples, 175* and the slice discussion. |
| S.p442-445 | 424–427 | Finish §45.4. Reconstruct the roadmap, images, 236–238 and start the proof of 236. |
| S.p446-449 | 428–431 | Continue the factorisation proof. Preserve image and epicity steps, 237–238 and the proof sketch for 239. |
| S.p450-453 | 432–435 | Finish the pullback argument and preserve the intuitionistic motivation and deductions. |
| S.p454-457 | 436–439 | Rebuild negation and the conjunction and disjunction diagrams. Keep the challenge attached to 240. |
| [S.p458-461](../sources/S.p458-461.logic.json) | 440–443 | Only the scope of §47.5 is used. Recover the conditional, challenges at 241–242, examples, classical criterion, 243–244 and start of §47.7. |
| S.p462-465 | 444–447 | Pair each supplied calculation for 240–242 to the relevant prompt with its own diagrams. |
| S.p466-469 | 448–451 | Construct meets and joins, justify representative choices, prove 245–246 and develop 159–160. |
| [S.p470-473](../sources/S.p470-473.disjoint.json) | 452–455 | Revisit 247–251, pushouts, Definition 163 and the three notions of complement. Only the two order tests are extracted. |
| [S.p474-477](../sources/S.p474-477.relative.json) | 456–459 | Finish 251 and 252–256. `M028/S.p474-477/conditional/equaliser` retains Definition 165, the challenge on 257, the general 258 proof through 478 and its link to our order test. |
| [S.p478-481](../sources/S.p478-481.classes.json) | 460–463 | Backlink to 258. Keep Definitions 166–168, 259–260, representative checks and the challenges starting with 246–247. |
| S.p482-485 | 464–467 | Preserve supplied solutions to 249, 252 and 257, including the comparison of the two composite pullbacks. |
| [S.p486-489](../sources/S.p486-489.points.json) | 468–471 | Only Definition 169 here. Its condition on arrows is compared with a separating terminal object in [S.p104-107](../sources/S.p104-107.separator.json). Develop 261–268 including the route from well-pointedness to classicality. |
| [S.p490-493](../sources/S.p490-493.choice.json) | 472–475 | Finish membership, 269–270 and relations. Compare C1 with C2 both ways in 271. |
| [S.p494-497](../sources/S.p494-497.arena.json) | 476–479 | Definition 172 and the optional condition are located. Axiom (3) is separated from the other axioms and from choice in [S.p104-107](../sources/S.p104-107.separator.json). Develop the remaining numbered axioms, constructions and alternative examples. Retain the opening of §50.3. |
| [S.p498-501](../sources/S.p498-501.etcs.json) | 480–483 | Reconstruct the two issues of §50.3 and the objections and replies about sets and functions. |
| S.p502-505 | 484–487 | Capture §50.5 and begin the comparison with conventional set theory, including strength assumptions. |
| S.p506-509 | 488–491 | Continue that comparison and distinguish the foundational questions in §51.2. |
| S.p510-513 | 492–495 | Develop interpretations in both directions. Preserve §51.4 and the first question of §51.5. |
| [S.p514-517](../sources/S.p514-517.size.json) | 496–499 | Specify the size convention for the model comparison and finish all three questions. Keep the closing directions for further reading. |
| S.p518-521 | 500–503 | Reconcile bibliography entries with the cited arguments and readings. |
| S.p522-525 | 504–507 | Finish the bibliography and map initial index references back to their uses. |
| S.p526-528 | 508–510 | Finish and reconcile the index. Preserve alternate names. |

Keep M091 [#263](https://github.com/emanuelelongoni/arche/issues/263)
`M091/M091.q03/survey/investigation` through q07 active for topos
examples, choice and points, parameterised recursion, ETCS and foundations,
respectively. Coordinate T7 with q03 and the complement tests with q04.
The object probes here do not close q01 or the product work in q02.

## Reproduction and status

Use the [study setup](../study/README.md#reproduce-the-checks). Run the
heavy checks one at a time.

```sh
python3 tools/source.py cat.receipts.test
python3 tools/source.py cat.receipts.order.proof
python3 tools/source.py cat.receipts.excluded.proof-direct
python3 tools/source.py cat.receipts.image
python3 tools/work.py coverage --edition S --passage S.p474-477 --unit S.p474-477
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_receipts.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/receipts.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/receipts.lean)
```

Writer checks at `1e289e56` on integration base `12c39fac` used an
isolated copy of a matching cache, Lean 4.37.0-rc1, Mathlib `6ebcce37`
and TauCeti `1ecb9b50`. The pinned incremental project build passed
(18,575 jobs). The import through Arche alongside TauCeti’s
ActionAsFunctor.Basic and Yoneda passed. The 19 axiom reports contained
only propext, Quot.sound and Classical.choice. No separate Sage or GAP
replay was run. The finite computations are in Lean. The imported scopes
are indexed for [arrows](../../commission/coverage/S.p438-441.arrows.json),
[records](../../commission/coverage/S.p474-477.relative.json) and
[classes](../../commission/coverage/S.p478-481.classes.json). The direct
import also exercises both solutions and witnesses.

The graph and anchor checks passed. The catalogue reported 38 drafts,
seven proofs with exact targets, 38 prerequisite lists and eight links.
Seven Chromium tests with Playwright 1.65.2 passed at 320 pixels. They
include both tasks in each scripting mode, a direct reading and keyboard
returns with notes intact. Four focused Python tests passed with the
import index. The full Python suite and catalogue-wide declaration check
belong to integration. Independent mathematical review, assembled reading
on the proposed revision and owner acceptance remain pending.

After integrating `294d9296`, the change at `8e4b36c6` attached the
membership assumption at the two statements, both proofs, the desk
exercise, its listing hint and its solution. The two affected import
fingerprints were refreshed after checking that only the prerequisites
of each proof and statement changed. All seven records retain the actual
Lean run at `1e289e56`. The module, its Separation dependency, public test
and Lake inputs were byte-identical. An aggregate build including the
new integration imports remains with the integration check. The focused
catalogue, graph, anchor, browser and Python checks were rerun.

## Review repairs at `7ed21e79`

After integrating `f239d10b`, the direct lower-bound argument and the
argument through implication each have a proof atom, a matching Lean
theorem and a separate application at the full type in the public test.
Desk hint 1 now points to the four-subset enumeration. The Set comparison
quotes its order isomorphism at the entrance and at both consumers.

The incremental pinned build passed (18,583 jobs). The import on this
revision yielded 22 axiom reports containing only propext, Quot.sound
and Classical.choice. All eight proof fingerprints were refreshed against
this same revision. The graph and anchor checks passed. The catalogue
reports 40 drafts with stated prerequisites, eight proofs with exact
targets and eight reasoned links. All four focused Python tests passed,
including verification of the eight import records.

All 11 offline Chromium checks passed at 320 × 640. With scripts enabled
and disabled they exercise direct entries through the fork and the arrow
category, the visible start of the two-desk question, conditional returns
to the notes, clearing the notes and keyboard visits to the evidence.
The repairs await independent recheck and owner acceptance. The
catalogue-wide declaration check and full Python suite remain with
integration.
