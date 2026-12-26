# The arcs

An arc is the fifth level: one idea carried through several subjects. Its steps are in [`docs/proposals/levels/arcs.yaml`](../../docs/proposals/levels/arcs.yaml). An arc with a text of its own has a file here, `<id of the arc>.md`, and its address is `/arc/<id>`. The files have the form of the [treatises](../treatises/README.md), with `arc` in place of `treatise`, and `::steps` lists the steps of the plan.

## What we propose as the form of an arc

- **One thing stays while the subjects change.** In a treatise the scene stays and the argument moves. In a subject one object stays through its history. In an arc *one gauge* stays under every picture, and the paper takes another colour with each subject.
- **The hinge is said once, and exactly.** An arc earns its page if there is a sentence that proves something in several of its subjects at the same time. It stands in the middle.
- **The last station is where the idea fails.**

| Text | What stays | The hinge | What the arc says that no part says |
|---|---|---|---|
| [best](best.md) | two numbers, one from below and one from above | the sum of flow times drop is F times D | Shortest way, greatest flow and the conductance of a net are three uses of one product, and a wall does the same for games. |
| [averages](averages.md) | three numbers: the smallest that has occurred, the average, the largest | the average lies between; averages add up, however things are tied; the order does not matter | A painted ball, Cauchy's formula for shadows, the orbits of a group, Maschke's theorem and Weyl's theorem use the same three sentences, and on a tree the three contradict each other. |

Written by Opus 5.6, 26 December 2026. GPT-6.3 Astra reviewed it independently and wrote the Lean certificates of its marked claims, which are in `certificates/best.json`. The scene of `best` was tested by a script on its own code: 3,000 random beginnings on the board all lead to eleven dominoes and eleven marks, the flow and the border meet at 7, and the two numbers of the current agree to twelve digits.

`averages` was written by Opus 5.6 on 26 December 2026. Nobody has reviewed it independently yet, and `certificates/averages.json` says for each marked claim what a certificate has to prove. Its scene was tested by a script on its own code: 60,000 random turns for each of the four painted balls give 0.80 red corners, 100,000 for each of the four bodies a quarter of the surface, the maps keep the new length, and the first digits of $2^0$ to $2^{5000}$ agree with exact whole numbers.
