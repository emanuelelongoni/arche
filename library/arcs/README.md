# The arcs

An arc is the fifth level: one idea carried through several subjects. Its steps are in [`docs/proposals/levels/arcs.yaml`](../../docs/proposals/levels/arcs.yaml). An arc with a text of its own has a file here, `<id of the arc>.md`, and its address is `/arc/<id>`. The files have the form of the [treatises](../treatises/README.md), with `arc` in place of `treatise`, and `::steps` lists the steps of the plan.

## What we propose as the form of an arc

- **One thing stays while the subjects change.** In a treatise the scene stays and the argument moves. In a subject one object stays through its history. In an arc *one gauge* stays under every picture, and the paper takes another colour with each subject.
- **The hinge is said once, and exactly.** An arc earns its page if there is a sentence that proves something in several of its subjects at the same time. It stands in the middle.
- **The last station is where the idea fails.**

| Text | What stays | The hinge | What the arc says that no part says |
|---|---|---|---|
| [best](best.md) | two numbers, one from below and one from above | the sum of flow times drop is F times D | Shortest way, greatest flow and the conductance of a net are three uses of one product, and a wall does the same for games. |

Written by Opus 5.6, 26 December 2026. GPT-6.3 Astra reviewed it independently and wrote the Lean certificates of its marked claims, which are in `certificates/best.json`. The scene of `best` was tested by a script on its own code: 3,000 random beginnings on the board all lead to eleven dominoes and eleven marks, the flow and the border meet at 7, and the two numbers of the current agree to twelve digits.

What a reader must bring also stands as a list in `library/requires/arc/<name>.yaml`, from which recommendations are computed: [how to write it](../requires/README.md). `tools/check.py` fails without it.
