---
id: geo.plane.sylvester-gallai
status: draft
reading:
  - id: dev.geo.incidence.two.cut-out-piece
    says: From a walk that never ends to the smallest distance, and on to the number of lines.
says: |-
  *If finitely many points of the real plane do not all lie on one line, then some line contains exactly two of them.*
needs: 'Two points have one line, and two lines have at most one common point. For the first proof the theorem of Pythagoras, for the second one Euler''s formula.'
techniques:
  - name: Take the smallest
    says: 'Give each configuration a number that can take only finitely many values, and look at the smallest. If something were wrong there, one could make it smaller still.'
  - name: Turn the picture round
    says: 'Exchange points and lines. "A line with exactly two points" becomes "a point on exactly two lines", and lines cut the plane into pieces that one can count.'
  - name: Test it in a small plane
    says: 'Calculate modulo three. A claim that fails there needs order, distance or a drawing in its proof.'
neighbours:
  same:
    items:
      - name: Points on exactly two lines
        says: 'If finitely many lines, no two of them parallel, do not all pass through one point, some point lies on exactly two of them.'
  stronger:
    items:
      - name: At least three such lines
        says: 'This is the claim below, by counting pieces.'
      - name: The theorem of Green and Tao
        says: 'For large $n$ there are at least $\frac n2$ lines with exactly two of the $n$ points. It is quoted here.'
  weaker:
    items:
      - atom: comb.algebraic.lines
        name: At least as many lines as points
        says: 'If the points do not all lie on one line, this is true in every plane. It is even true for clubs with at least two people in all, if any two of them are in exactly one common club and no club has everybody.'
  elsewhere:
    items:
      - name: Circles through exactly three points
        how: the same after an inversion
        says: 'If finitely many points do not all lie on one circle or one line, some circle or some line contains exactly three of them.'
      - name: Every row has three
        how: what is still possible
        says: 'One cannot make all lines have three points. But one can plant nine trees in ten rows of three.'
  confused:
    items:
      - atom: geo.plane.false-sylvester
        name: Over every field
        says: 'Modulo three, all nine points together have only lines with three points.'
      - name: Infinitely many points
        says: 'All crossings of endless squared paper are a counterexample. The points must be finitely many.'
      - name: Two of the points at the shortest distance
        says: 'The line through two points that are closest to each other can contain many others. What is smallest in the proof is the distance of a point from a line.'
  next:
    items:
      - atom: comb.probabilistic.incidences
        name: How often points and lines meet
        says: 'Not whether there is a poor line, but how many rich ones there can be.'
---

## Nine trees in ten rows

:::note
![trees]
*Nine trees.* Ten lines contain three of them. The dashed lines contain only two.
:::

A gardener wants to plant nine trees such that they stand in ten straight rows, with three trees in each row. This is an old puzzle, and it can be done. Take the points

$$\begin{gathered}(0, 2),\ (2, 2),\ (4, 2),\\ (1, 1),\ (2, 1),\ (3, 1),\\ (0, 0),\ (2, 0),\ (4, 0).\end{gathered}$$

Now the gardener is proud and wants more. *Whenever two trees are chosen, a third one shall stand in line with them.*

There are $36$ pairs of trees, and each row of three takes three of them. The ten rows take $30$. Six pairs are left, and each of them has a line of its own. Perhaps one can move the trees, or plant more of them?

It cannot be done, with nine trees or with nine thousand. Whatever the gardener does, some line has exactly two trees, unless all trees stand in a single row. *With nine trees and no longer rows one would need twelve rows of three, and [modulo three](/atom/geo.incidence.eg-nine-points) there are twelve. But a garden is not a small plane.*

:::pause
The gardener has only seven trees. How many rows of three would be needed such that each pair is in a row? And how many rows can one really get?
+++
There are $21$ pairs, so seven rows would be needed. By the theorem seven rows are impossible. Six can be had: take the corners of a triangle, the middles of its sides, and the point where the three medians meet. The three sides and the three medians have three trees each. The other three pairs are the pairs of middles.
:::

::drills rows

## Two proofs

**The smallest distance.** Take a line through at least two of the points and a point $P$ beside it, such that the distance is as small as possible. If the line contained three points, two of them, $X$ and $Y$, would be on the same side of the foot of the perpendicular from $P$, say $X$ nearer to the foot. But then $X$ is closer to the line $PY$ than $P$ was to the first line. So the line has exactly two points.

**Counting pieces.** First turn the picture round: exchange points and lines. In the projective plane, which has a point at infinity for each direction, this can be done such that a point lies on a line exactly if its line passes through the point of the line. So now we have $n$ *lines*, not all through one point, and look for a point that lies on exactly two of them.

The lines cut the projective plane into pieces. Let $t_k$ be the number of points through which exactly $k$ of the lines pass, for $k \ge 2$. These points are the corners of the pieces. A line with $m$ corners on it is cut into $m$ edges, because it is closed at infinity. So there are

$$V = \sum_k t_k \text{ corners}, \qquad E = \sum_k k\,t_k \text{ edges},$$

and by Euler's formula for the projective plane, $V - E + F = 1$, the number $F$ of the pieces is known. Now each piece has at least three sides. From this one gets a surprise:

:::claim three-lines | At least three
Let $n \ge 3$ points of the real plane be given that do not all lie on one line, and let $t_k$ be the number of lines that contain exactly $k$ of them. Then
$$t_2 \ge 3 + t_4 + 2t_5 + 3t_6 + \cdots .$$
In particular at least three lines contain exactly two of the points.

(Here Euler's formula for the projective plane is used without a proof, and that lines which do not all pass through one point cut it into pieces which are discs.)
+++
Exchange points and lines as above. Then $t_k$ is the number of points through which exactly $k$ of the $n$ lines pass, and the lines do not all pass through one point. So each line contains at least two corners, and every edge has two different ends.

*Each piece has at least three sides.* Suppose first that all sides of a piece lie on one line $\ell$. The projective plane without $\ell$ is connected, so the piece would be all of it. But the other lines pass through it. So a piece with at most two sides would have exactly two, on two different lines. They have the same two ends, and both lines would contain both of them. But two lines have only one common point.

Each edge is a side of two pieces, or counts twice for one. So $3F \le 2E$. With $F = 1 + E - V$ this gives $3 + 3E - 3V \le 2E$, that is, $E \le 3V - 3$. So
$$\sum_k (3 - k)\,t_k \ge 3 ,$$
and the summand for $k = 3$ is zero, for $k = 2$ it is $t_2$, and for $k \ge 4$ it is $-(k - 3)\,t_k$.
:::

*Three is not always beaten.* The seven trees above have exactly three lines with two of them.

| | The smallest distance | Counting pieces |
|---|---|---|
| What it uses | lengths, and that a line has two sides of a point | that lines cut the plane into pieces |
| What it gives | one line, and a way to walk there | at least three lines, and more if some lines are rich |
| Where it breaks modulo three | there is no distance | nothing is cut into pieces |

::proofs ordinary-line

::drills proofs

## What it does not say

*Which* line has two points is not said. It may be far from what you expect. If one walks as in the first proof, one finds one. But the pair with the smallest distance need not be the only good one, and most lines of a random set are good.

*How many* there are is a harder question. For seven points three are possible, and this is less than $\frac72$. For thirteen points there is an example with six. No others are known with fewer than $\frac n2$. For large $n$ Green and Tao proved that there are none.

*Colours.* If each point is red or blue, and they do not all lie on one line, then some line with at least two of the points contains points of only one colour. This is the theorem of Motzkin and Rabin. It is quoted here, and it is much harder to find by walking.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.geo.plane.many-lines

:::write planes-in-space proof | Points in space
Finitely many points of space are given that do not all lie on one line. Show that some line contains exactly two of them.
+++ hint
Look at their shadow on a wall.
+++
Choose a direction that is not the direction of a line through two of the points. There are finitely many such lines, so this is possible. Project the points in this direction on a plane.

Different points have different images. If all images lay on one line, all points would lie in one plane, and we could apply the theorem in this plane. So suppose that they do not. Then some line $\ell'$ of the wall contains exactly two images, and the points $p, q$ with these images lie on a line $\ell$. If a third point lay on $\ell$, its image would be a third one on $\ell'$. So $\ell$ contains exactly two of the points.
:::

:::write one-more-tree proof | Trees with a rich row
$n$ trees do not all stand in one row, but some row has exactly $n - 1$ of them, $n \ge 4$. Another garden has $n$ trees with two rows of $a$ and $b$ trees, $a, b \ge 3$, without a common tree, and $n = a + b$. Count in both gardens the lines with exactly two trees at least, and compare with the claim "at least three".
+++ hint
In the second garden each line through a tree of each row meets each row only once.
+++
In the first garden the lines from the single tree to the $n - 1$ others contain exactly two trees each. So there are exactly $n - 1$ such lines.

In the second garden each of the $ab$ pairs of a tree from the first row and one from the second has its own line. It contains no other tree of the first row, because it meets that row in one point, and none of the second. So exactly $ab$ lines contain exactly two trees, and $ab \ge 9$.

The claim gives $t_2 \ge 3 + (n - 4) = n - 1$ in the first garden, since $t_{n-1} = 1$ and the summand for $k = n - 1$ is $(n - 4)\,t_{n-1}$. *This is exactly the truth.* In the second garden it gives $3 + (a - 3) + (b - 3) = a + b - 3$, which is less than $ab$.
:::
