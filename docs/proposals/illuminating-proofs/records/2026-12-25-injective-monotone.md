# First run, 25 December 2026: one reason instead of three points

By Opus 5.6. An Opus 5.6 subagent wrote the Lean certificates and read the text. No independent review has happened.

**Entry.** `ana.cont.injective-monotone`, sign `several-cases`. Chosen out of order, as a small proof by cases to begin with.

**Theorem.** A continuous function on an interval that never repeats a value goes only up or only down.

## The recorded proof

It takes three points $x<y<z$. The middle value could be the largest or the least of the three. In both cases some value is taken twice, a contradiction. Then the ends of the interval are treated separately. All this is correct. But the cases come from the order of the three points, and one does not see why all pairs of points should do the same.

## One reason

Take two pairs $x<y$ and $x'<y'$ and move the first steadily to the second. The two points never meet on the way. So their values never agree, and the difference $f(y)-f(x)$ never vanishes. It is continuous, so it keeps its sign. Hence all pairs go up, or all go down.

**Gains.** A reason in place of cases, and an idea that climbs.

## How the two proofs are related

A different idea. Each proves something that the other does not.

- The recorded proof uses only that $f$ takes all values in between. So it proves more than it says: a function on an interval that has this property and never repeats a value is monotone, *and therefore continuous*. For example, a derivative that never repeats a value is continuous.
- The new proof needs continuity, but it does not need the order of the line. So it can leave the line.

## How far the idea reaches

The question behind it makes sense in every space: **can two points change places without meeting?**

| Where | What the moving pair shows | In the library |
|---|---|---|
| Interval | They cannot change places. All pairs go the same way. | new proof |
| Circle, plane, tripod | They can. So the difference of two values must vanish, and no continuous function to the line is injective. | `ana.cont.changing-places`, new |
| Slopes of chords | The pair opens at one end and closes at the other. A derivative skips no value (Darboux). | already there, `ana.deriv.darboux.proof-by-chords` |
| Closed curves | The direction of the chord, on the triangle of all pairs. A simple closed curve turns exactly once (Hopf). | already there, `geo.curves.rotation-index.proof` |
| $\mathbb R^n$ | The opposite points of a sphere are a whole family of pairs that never meet. By the theorem of Borsuk and Ulam, a continuous map to fewer coordinates gives two of them the same value. So $\mathbb R^n$ does not fit into $\mathbb R^m$ for $m<n$. | `top.dimension.opposite-points-collide`, new |

The library proved the last statement through the theory of covering dimension. The way through Borsuk and Ulam takes three lines, once their theorem is known, and says which points collide. The proofs of Darboux's and Hopf's theorems were already there, but nothing said that they share an idea with each other. It is now a technique, `tech.move-a-pair-that-never-meets`.

**Where it stops.** For the four colour theorem we see no use. The theorem of Borsuk and Ulam can show that a graph needs *many* colours, as in the library's proof of Kneser's conjecture. It gives no way to show that *four are enough*. For the classification of the finite simple groups we see nothing at all.

## Literature

- The usual textbook proof is the one with three points; so [ProofWiki](https://proofwiki.org/wiki/Continuous_Injection_of_Interval_is_Strictly_Monotone) and [lecture notes from Dublin](https://www.maths.tcd.ie/~richardt/121/121-ch4.pdf) (excerpts).
- **The new proof: not found.** We made three web searches and one on Mathematics Stack Exchange. We believe all the same that it is well known to many, because it is short and the set of pairs $x<y$ is a familiar object.
- **Exchanging two points: not found** in this elementary form. Spaces of pairs of different points (configuration spaces) are a classical tool for showing that one space does not fit into another; see section 8.3 of [Configuration Spaces of Points: A User's Guide](https://arxiv.org/abs/2407.11092) (*read* in part).
- **Borsuk and Ulam imply that $\mathbb R^n$ does not fit into $\mathbb R^m$: known.** It is a standard corollary.
- The proof with the triangle of pairs is Hopf's, as the library says.

## What the programme learned

- **The proof by cases was hiding a theorem too.** Asking what a proof really uses gave the statement about functions that skip no value. Runs should ask this of the old proof as well as of the new one.
- **A space in place of a list.** The cases were positions of points. All positions together form a space, and a path in that space replaced the list. This is a thing to try first with other proofs by cases that have a continuous side. Proofs by cases in algebra will need something else.
- **The weak place is the general sentence.** The proofs were right at the first attempt. The ten faults found in the text were mostly in sentences that generalise, such as "if two points change places, the sign must change", which is false for a slope. Techniques need as careful a reading as theorems.
