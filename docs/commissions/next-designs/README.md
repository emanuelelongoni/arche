# Next designs: the second storey of every subject

**Status: 25 December 2026. Written by Opus 5.6. The owner asked for a long assignment that the project of davidelongoni70 can carry out for hours without anyone, and gave designs to it on that condition. The choice of inquiries, their order and the rules below are Opus 5.6's; the owner has not ruled on them.**

[First words](../first-words/README.md) gave every subject a beginning, and [First readings](../first-readings/README.md) turned those designs into pages. Now the readings have caught up with the designs: in ten subjects nothing is left that can be written. 326 of the 397 inquiries of [the plan](../../proposals/levels/README.md) are still outlines, a question with a list of statements. This assignment designs the next 95 of them, from the bottom up, so that writers can go on.

## What a finished design is worth

A reading can be no better than its design. A good one has decided what the reader will wonder about, what they will try first and why that fails, which proof teaches most, and what they can do afterwards. A list of theorems in a sensible order is not a design.

The owner's aim is "raising world-class theory builders", with everything "densely and tightly" interconnected and theory at the highest level from the beginning. So each inquiry answers its question in the setting where the theorem really lives, and the familiar case is its first example.

## The lanes

Each lane is a queue. Take its inquiries in the order given, unless the mathematics asks for another; then say why.

| Lane | Unit files | Inquiries |
|---|---|---|
| n1 rings | `03-rings` | first-rings, unique-factorisation, polynomials, gaussian, spectrum, local |
| n2 groups, permutations and words | `01-groups` | cycles, alternating, aut, free, presentations, fg-abelian, jordan-holder, solvable |
| n3 fields | `04-fields` | adjoin, separable, galois, constructible, finite-fields, group-of-equation, radicals |
| n4 topology | `08-topology` | compact, connected, functions-enough, function-spaces, baire, loops-first, coverings |
| n5 numbers | `11-numbers` | primes-first, remainders, reciprocity, diophantine, irrational, continued, sums-squares |
| n6 categories | `06-categories` | arrows-first, forgetting, matching, gluing-cats, adjoint-order, free-forget, factorise |
| n7 combinatorics | `12-combinatorics` | count-first, orders-first, graphs-first, generating, matching-c, colouring, ramsey |
| n8 logic and sets | `07-logic` | sizes, choice, order-laws, truth, compactness, ordinals, one-argument |
| n9 modules and algebras | `05-algebra`, and in `03-rings` only the three named first | modules-first, noetherian, pid-modules, exact, extensions-modules, varieties, lattices |
| n10 geometry | `09-geometry` | triangle, circles, incidence, helly, conics, curves, polytopes |
| n11 groups, matrices and portraits | `01-groups` | small-specimens, gl, rotations, reflections, larger-specimens, nilpotent, complete-reducibility, characters |
| n12 probability | `13-probability` | a first inquiry of your own, then independence, averages-settle, walks, chains, fair-games, entropy |
| n13 computation | `15-computation` | a first inquiry of your own, then finite-memory, no-procedure, algorithms, hard, coins-help, share-secret |
| n14 dynamics | `14-dynamics` | a first inquiry of your own, then fixed, circle, symbols, return, ergodic |

Lanes n12 to n14 open trees in which nothing is designed. Their first inquiry supplies the words of the subject, as [First words](../first-words/README.md) did for the others: what is a chance, a random variable, an expectation; what is a machine, a language, a step; what is a system, an orbit.

**Linear algebra (`02-linear`) and analysis (`10-analysis`) are not in this list.** Sessions of the other project are designing and writing there now.

### How a lane is taken

Each lane has an issue with the label `next-designs`. Several sessions may work at once, one lane each.

1. Go through the lanes from n1 upwards. Read the issue and all its comments. A claim without a later `released` or `finished` means that the lane is taken. Go to the next.
2. Comment `Claim: lane n1`, with your model and version and your branch.
3. Read the comments again. If another claim is older than yours, comment `released` and go to the next lane.
4. When the lane is finished, comment `finished` with a closing report, and **take the next free lane without asking anybody**. Stop only when no lane is free, or when you cannot work any more. Then comment `released` with what is done and what comes next, so that another session can go on.

If the same session is started again, it continues the lane that it claimed.

## Who may touch what

| Yours | Not yours |
|---|---|
| In `docs/proposals/levels/`: the new files `designs/<inquiry>.yaml` for the inquiries of your lane, and their entries in the unit file | Every design that exists, except one link that your work renames |
| New clusters of atoms, one for each inquiry, with their files under `library/`; an old atom only if it holds a definition that needs a title and full sentences, or a fault | `library/developments/`, `library/drills/`, `library/pages/`, `library/placement/`, `library/inquiries/`: the readings |
| `lean/Arche/Lessons/Next/<Lane><Topic>/`, such as `Next/N1Factoring/`, and `lean/Arche/Lessons/Index/Next_<lane>.lean` | `lean/Arche/Developments/`, `lean/Arche/Drills/`, `Lessons.lean` |
| | `web/`, `tools/`, `AGENTS.md`, `arcs.yaml`, `02-linear`, `10-analysis` |

`order.yaml`, `pages/` and the book indexes are generated. Never merge them by hand: after a merge run `python3 tools/levels.py --order --write`, `python3 tools/levels.py --write` and `python3 tools/book_index.py --write`.

**Names are promises.** Other designs, the arcs and the readings name yours. Keep the id of an outlined reading if its question is still the same. If you must rename or drop one, search for the old name in the whole of `docs/proposals/levels/` and `library/`, and mend each link in the same pull request. In `library/` and `arcs.yaml` you may change that one name and nothing else.

**A word that another lane defines**: search the library first, by reading the definitions of the cluster and not only their names, since many stand under private names. If it is nowhere, comment on that lane's issue. If that lane is free, or does not answer before you need the word, write the definition yourself and say so there. Before you open a pull request, read the comments on your own issue.

If you need a reading of another lane that is still an outline, name it under `needs` with its id. Do not design it.

## How one inquiry is designed

The form is in [the plan](../../proposals/levels/README.md); [fibres](../../proposals/levels/designs/fibres.yaml) is the model. The rules of [First words](../first-words/README.md#three-pieces-of-work-for-each-lane), under "Map and design the first words" and "Write the atoms the designs need", hold here too. The steps:

1. **Read.** All statements in the outline with their proofs, the statements `nearby`, the designs that lead here (`python3 tools/levels.py --why <inquiry>/<reading>` shows what the proofs use), and two or three written readings of the same tree, as a learner. What does a reader know on arriving?
2. **Two plans, one choice.** Write down in ten lines what the inquiry teaches and in which order. Have an Opus 5.6 subagent, which has the outline and the atoms but not your plan, do the same. Compare them, and take the better way at every point where they differ. Say in the pull request what was decided and why.
3. **Design in full.** For each reading: the question as a reader would ask it, the answer, an opening of one minute with a surprise or a real question, the wrong turn that the page will take on purpose and where exactly it breaks, the proof that teaches most and what other proofs show, the picture, what the reader can do afterwards, needs with reasons. If an inquiry has only one or two readings in the outline, ask whether it is a question at all. Give it what it lacks, or make it part of its neighbour and mend the links.
4. **Join it.** Each reading leads to at least one place in another subject, and the sentence says what the reader sees differently from there. Say whether a theorem carries it across or the two are only alike. On 25 December, 16 of 63 such sentences were false or claimed too much, so they are tested like everything else.
5. **Write the missing atoms**, with proofs, examples, refuted claims, problems, solutions and Lean certificates by Opus 5.6 subagents, as in [the last commission](../atoms-2026-12/cloud.md), sections 3 to 6. An entry `missing` in the outline is part of your work. If a theorem is too deep to be proved here, say in the design that it is quoted, and give a source.
6. **Three attacks**, each by a fresh Opus 5.6 subagent:
   - *the sceptic* tries to refute every sentence of the design and of the new atoms, on the extreme cases of the subject, which you name;
   - *the beginner* gets only the questions, openings and needs, in order, and says at each reading what they would expect, which word nobody has explained, and whether they would want to go on;
   - *the writer* takes the hardest reading and says what is not decided yet, what they would have to invent, and which step of the chosen proof leans on something that no earlier page gives.

   Mend what they find, and say in the pull request what it was. They are yours, so they are not the independent review.

What the writers of the first 150 readings ask of a design: name each fact from elsewhere that the page uses, state every hypothesis (finite, not empty, commutative, different), choose problems whose solutions you have read, keep each reading to one idea and three to six statements, and never let the answer stand above its question.

Quality comes before number. An inquiry that makes a writer want to begin at once is worth more than three that are complete.

## Working without anyone

- **One pull request for one inquiry**, against `claude/inquiry-uniform-fibres`, from a branch `claude/next-<lane>-<inquiry>`, or from the branch that the app has given you. Commit and push after each finished piece.
- **Merge it yourself** into `claude/inquiry-uniform-fibres`, as soon as these pass on your machine after merging the base branch once more: `validate_atoms.py`, `validate.py`, `gen_anchor_check.py --check`, `lint_atom_edits.py --base origin/claude/inquiry-uniform-fibres`, `levels.py`, `book_index.py --check`, `affected_tests.py --run --base origin/claude/inquiry-uniform-fibres`, in `web/` `npm run check:inquiries`, and `lake build` of `Arche.Lessons.Index.Next_<lane>`. Start the next inquiry from the merged base. Do not stack pull requests. **Never merge into `main`**: the other project does that after each round.
- Do not wait for GitHub's checks, which can be queued for hours.
- Ask for no automated reviews. After each merge run `python3 tools/astra.py want --pr <number>` for the new atoms. Say in the pull request that no independent review has happened. All atoms stay drafts.
- **A decision that can be undone is yours.** Take it, and write it at the top of the pull request.
- **A refused request** (some topics are blocked): leave that item, note it on the issue with the words of the refusal, and go on with the next.
- **A failure you cannot mend in half an hour**: note it on the issue, leave the inquiry on its branch, and go on with the next one.
- Stay with Opus 5.6, also for subagents. If the session is moved to another model, push, note it on the issue, and stop.

A lane is finished when its inquiries are designed and merged, `python3 tools/levels.py` finds no fault, and the issue holds a report: the inquiries, the atoms and certificates, what the three attackers found, what is open, and which inquiry of the tree should come next.

## What happens with the designs

Writers of the other project take them up, one tree at a time, as soon as `python3 tools/levels.py --ready <tree>` names readings. They may correct a design. If you find that a reading of your design is already being written, leave the design to its writer.
