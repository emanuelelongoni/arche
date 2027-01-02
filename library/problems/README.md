# Hard problems, and the end of a path

An **exercise** belongs to a reading and stands at its end. A **problem** belongs to itself: nobody tells the reader how to begin. Why it is made like this: [docs/proposals/problems](../../docs/proposals/problems/README.md). On trial on one path, sums of squares.

A problem is hard if somebody who has mastered the readings before it has everything they need, does not see in ten minutes how to begin, and has to decide at least two things that the question does not suggest. It is not cut into (a), (b), (c).

## A hard problem: `<id of the problem>.yaml`

The question and the solution are atoms like any other problem. Title, gist and question give nothing away. This file holds what only the page of a hard problem has.

| Key | Holds |
|---|---|
| `follows` | The readings after which one has everything one needs. They show the problem at their foot, so no reading is edited for it. |
| `size` | Our guess: `minutes`, `evening` or `days`. The reader sees it only after the solution. |
| `lab` | Optional: something to try things out on, from `web/components/study/hands`. It appears with the first help, because it can show what may be varied. |
| `helps` | Three steps: a question back, a smaller question, the idea. None gives the solution. |
| `found` | How one could come to the solution, with what one would try in vain |
| `next` | `ask` and `answer`: a further question |
| `origin` | Where the question comes from. No words of a book or a competition are copied. |

## The end of a path: `paths/<inquiry>.yaml`

| Key | Holds |
|---|---|
| `moves` | Questions from the whole path, mixed. The reader says only what they would try first. `from` names the reading with the tool, or nothing. |
| `review` | Mixed questions that whoever has worked through the path should solve. `back` names the readings. |
| `challenge` | The hard problems of the path |
| `paper` | `minutes`, the questions of part one (`first`) for everybody, and those of part two (`second`), of which one chooses `choose`. They stand nowhere else. |

**The ids never change.** What a reader writes is kept under `practice.<inquiry>/move.<id>`, `review.<id>`, `paper.<id>` and, after the time, `paper.<id>.after`.

`candidates/<id of a reading>.yaml` holds notes on possible problems ([questions.md](../../docs/quality/questions.md), section 3). Nobody has checked them, and no page shows them.

`python3 tools/problems.py` checks the form, and not the mathematics.
