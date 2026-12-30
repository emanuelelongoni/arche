---
id: geo.curves.four-vertex
status: draft
reading:
  - id: dev.geo.curves.oval.up-once-down-once
    says: Build an oval from its radii, and see why two vertices are not enough.
  - id: dev.geo.curves.rollers.not-round
    says: Why a shape that rolls like a circle has six vertices.
  - id: dev.geo.curves.centres.star-in-the-park
    says: Why the vertices become the tips of a star.
says: |-
  *On a closed curve without crossings that bends to one side everywhere, the curvature has at least four places where its derivative is $0$.* They are called vertices. An ellipse with different axes has exactly four.
needs: 'The curvature of a plane curve, and that the direction of such a curve makes one full turn.'
techniques:
  - name: Choose the weight against the function
    says: 'If all integrals of a function with weights of a certain kind are $0$, choose a weight that changes its sign at the same places. Then the integral cannot be $0$.'
  - name: Look at the smallest circle around a figure
    says: 'It touches the figure at several places. There the figure bends at least as much as the circle, and between them somewhere less.'
neighbours:
  same:
    items:
      - atom: geo.roads.oval
        name: In terms of the radii
        says: 'The radius of curvature, as a function of the direction, rises at least twice and falls at least twice.'
  stronger:
    items:
      - atom: geo.roads.six-vertices
        name: Six on a roller
        says: 'If the curve has the same width in all directions and is no circle, there are at least six.'
  weaker:
    items:
      - name: Two are clear
        says: 'On every closed curve the curvature has a largest and a smallest value. This needs no theorem on curves.'
  elsewhere:
    items:
      - atom: ana.waves.sign-changes
        name: Functions without slow waves
        how: the reason behind it
        says: 'A periodic function that lacks the constant and the first $n$ waves changes its sign at least $2n + 2$ times in a period.'
  confused:
    items:
      - atom: geo.roads.eg-two-vertices
        name: Every closed curve?
        says: 'No. A curve with a small loop inside bends to one side everywhere and has only two vertices. Its direction makes two full turns.'
  next:
    items:
      - atom: geo.curves.nested
        name: Between two vertices
        says: 'There the curvature only grows or only falls, and the circles of curvature lie one inside the other.'
---

## The smallest circle around a curve

:::note
![smallest-circle]
*The smallest circle around an egg.* It touches at two places. There the egg bends more than the circle, and on the two flanks less.
:::

Lay the smallest possible ring around an egg. It touches the egg at some places. What does one know about the curvature there, and what between them?

Around each oval there is a smallest circle that contains it. Let $R$ be its radius. At a place of contact the oval lies inside the circle and touches it, so it bends at least as much: $\kappa \ge \frac1R$.

:::claim spread | The places of contact are spread out
No open half of the smallest circle contains all places of contact. So between two neighbouring places of contact there is never more than half of the circle.
+++
Suppose that all places of contact lie in an open half, say the right one. Move the circle a little to the right. The points of the oval near the places of contact are now strictly inside the circle. (The places of contact form a closed set, so they stay away from the ends of the half circle, and all of them have a positive distance from the vertical diameter.) All other points of the oval had a positive distance from the circle, and this does not get lost by a small movement. So the oval lies strictly inside a circle with the radius $R$, and a smaller circle would do. This is a contradiction.
:::

:::claim flat | Between two places of contact it is flatter
Let $p$ and $q$ be places of contact with no other one between them. Then there is a point between them with $\kappa < \frac1R$.
+++
Use the angle $\theta$ of the direction as the parameter, both for the oval and for the circle. At $p$ and at $q$ they have the same direction and the same point. Let these angles be $\alpha < \beta$. By the claim before, $\beta - \alpha \le \pi$. From $p$ to $q$ the oval and the circle lead from the same point to the same point. So with $\varrho = \frac1\kappa$
$$\int_\alpha^\beta(\varrho(\theta) - R)\,e^{i\theta}\,d\theta = 0 .$$
Take the part along the middle direction $e^{i\mu}$ with $\mu = \frac{\alpha + \beta}2$. The weight $\cos(\theta - \mu)$ is positive between $\alpha$ and $\beta$. If $\varrho \le R$ held everywhere there, the integral could be $0$ only for $\varrho = R$. Then the oval would follow the circle, and there would be more places of contact. So $\varrho > R$ somewhere.
:::

Now go around. At each place of contact the curvature is at least $\frac1R$, and between two neighbours it falls below. If there are at least two places of contact, and none of them belong to a whole common arc, this gives at least two highest and two lowest values. (By the first claim there is more than one place of contact. If the oval follows the circle on a whole arc, the curvature is constant there, and there are infinitely many vertices.)

*So there are four vertices. And if the ring touches at three places, there are six.*

::drills ring

## Three proofs

| | With waves | With a line | With the smallest circle |
|---|---|---|---|
| The idea | the slope of the radius lacks three waves | the slope of the curvature is orthogonal to all functions $px + qy + r$ | compare the oval with a circle |
| The weight | $\sin\frac{\theta - a}2\sin\frac{\theta - b}2$ | the line through two vertices | $\cos(\theta - \mu)$ on one piece |
| Who | from the theory of Fourier series | Herglotz | Osserman |
| What one gets besides | six for a roller | the shortest calculation | more places of contact give more vertices |

All three compare the bends with a weight, and all three need that the direction makes one full turn.

:::claim contacts | More places of contact
Let the smallest circle around an oval touch it at exactly $n$ places. Then $n \ge 2$, and the oval has at least $2n$ vertices.
+++
If there were no place of contact or one, all would lie in an open half of the circle, against the first claim. Between each two neighbours the curvature has a value below $\frac1R$, and at the places of contact values of at least $\frac1R$. So on each closed piece from one place of contact to the next the smallest value of $\kappa$ is taken inside, and between two neighbouring ones of these $n$ places the largest value is taken inside, too, since the place of contact lies between them. These are $2n$ different places with $\kappa' = 0$.
:::

::drills count

## And backwards?

Prescribe a curvature that rises and falls twice, and let both peaks be higher than both valleys. Is there a closed curve without crossings that bends like this? Not with every choice of the lengths between them. But if one may stretch some pieces and shrink others, the answer is yes. Herman Gluck proved this in 1971 for positive curvature. Björn Dahlberg proved it in general, also with bends to both sides, and this was published only in 2005, after his death. [This article](https://arxiv.org/abs/math/0609268) tells the story with many pictures.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write turned proof | An oval that fits into itself
An oval that is no circle goes to itself if one turns it by $\frac{2\pi}k$ about a point, with $k \ge 2$. Show that it has at least $2k$ vertices. For which ovals from the reading is the number exactly $2k$?
+++ hint
What does the turn do with the smallest circle and with its places of contact?
+++
There is only one smallest circle. (If there were two with the radius $R$ and different centres, the oval would lie in their common part, and this lies in a smaller circle, whose centre is the middle of both.) So the turn carries it to itself, and it carries places of contact to places of contact. So with each one there are at least $k$. If there are finitely many, there are at least $2k$ vertices by the claim.

Let there be infinitely many. If the oval follows the circle on an arc, $\kappa$ is constant there, and every point of the arc is a vertex. If not, there are infinitely many gaps between places of contact, and each gap contains a point with a smallest value of $\kappa$. So in both cases there are infinitely many vertices.

The oval with the radius $2 + \cos k\theta$ goes to itself under this turn, and it has exactly $2k$ vertices.
:::

:::write mirror-axis proof | The axis of an egg
An oval is symmetric to a line. Show that both points in which it meets the line are vertices, and that there are at least two others. Can there be exactly four in all?
+++ hint
Let $s = 0$ be one of the two points. What does the mirror do with $\kappa(s)$?
+++
Let $s = 0$ at a point on the axis. The mirror image is the same oval, run through backwards, so $\kappa(-s) = \kappa(s)$. The derivative of an even function is $0$ at $0$. So both points on the axis are vertices.

By the theorem there are at least four, so there are at least two outside of the axis. They come in pairs that are mirror images. The ellipse has exactly four, two on each axis. *So an egg has at least two vertices on its flanks, one on each side.*
:::

:::write inner-circle proof | The largest circle inside
Somebody wants to do the proof with the largest circle inside an oval, of radius $r$. State and prove what is true at a place of contact, and what one expects between two of them. How does one then get four vertices?
+++ hint
Turn all inequalities around. You may use that the places of contact are again not all in an open half circle.
+++
At a place of contact the circle lies inside the oval and touches it, so the oval bends at most as much: $\kappa \le \frac1r$.

Between two neighbouring places of contact there is a point with $\kappa > \frac1r$. For if the directions there are $\alpha < \beta$ with $\beta - \alpha \le \pi$, then $\int_\alpha^\beta(\varrho - r)\cos(\theta - \mu)\,d\theta = 0$ as before. If $\varrho \ge r$ held everywhere between them, then $\varrho = r$, and the oval would follow the circle.

So the curvature is alternately at most $\frac1r$ and greater than $\frac1r$, at least twice each. *This gives four vertices again.* For an ellipse both circles touch at two places: the outer one at the ends of the long axis, the inner one at the ends of the short axis.
:::
