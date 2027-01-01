title: The shrinking island
question: How does a shrinking coast come to its end?
design: curves
needs: derivative and integral, length and curvature of a curve, inner product
colour: #8a1c3b
form: chapters

# Two islands
@ Which one is gone first?

The sea gnaws at an island. It does so by a simple rule. Where the coast bends sharply around the land, at a cape, the land is lost quickly. Where it bends only a little, slowly. A beach has no speed as long as it is straight. And in a bay, where the coast bends the other way, the sea throws up sand and the land grows.

Now take two islands with the same area. One is round. The other is a star with five long capes, and its coast is more than twice as long.

:::piece first
:::

:::answer 0
The tips of the star run fast, and its bays fill up. The round island loses a little everywhere. **How does a shrinking coast come to its end?** Is the star gone earlier, later or at the same time, and what does it look like just before?
:::

To make the rule exact we need a number for the bend. On a circle of radius $r$ it is $\frac1r$. At any place of a smooth curve one takes the circle that fits best there, and the bend is one over its radius. (Where a straight line fits best, the bend is $0$.) This is the *curvature* $\kappa$. It says at the same time how fast the direction of the coast turns: on the circle one turns by $2\pi$ on a way of the length $2\pi r$, so by $\frac1r$ on each unit of length. We count it positive where the coast bends around the land, as at a cape, and negative in a bay. **The rule: each place of the coast moves at a right angle to the coast, towards the land, with the speed $\kappa$.** (A negative speed means that it moves towards the sea.) If we walk along a coast, we always have the land on our left. Then we turn to the left at a cape and to the right in a bay. And if no lake is mentioned, the whole coast of an island is one smooth closed line without crossings, and the land is its inside.

:::try circle
A round island has the radius $R$ at the beginning. How large is its radius at the time $t$? When is it gone? How does its area change?
+++ A hint
A round island stays round, since no direction is preferred. Its radius satisfies $r' = -\frac1r$. What is the derivative of $r^2$?
+++ Ours
$(r^2)' = 2rr' = -2$. So $r^2 = R^2 - 2t$, and the island is gone at the time $\frac{R^2}2$. The area $\pi r^2 = \pi R^2 - 2\pi t$ falls evenly, by $2\pi$ in each unit of time. *The radius falls faster and faster, and the area does not.*
:::

:::try stadium
An island has the shape of a running track: two straight beaches of length $a$, joined by two half circles of radius $r$. How fast does its area fall at the first moment? What does the length $a$ do for it?
+++ A hint
In a short time $h$ a piece of coast of length $\ell$ with the speed $v$ loses a strip. How large is it?
+++ Ours
A piece of length $\ell$ that moves with the speed $v$ takes about $\ell v h$ from the island in a short time $h$. The beaches have the speed $0$ at this moment. The two half circles have together the length $2\pi r$ and the speed $\frac1r$. So the area falls with the speed $2\pi r \cdot \frac1r = 2\pi$. (At the four places where a beach meets a half circle the bend jumps. Single places have no length, so they do not count in the sum. How these places themselves move we do not ask here.) *Neither $a$ nor $r$ is in the result.*
:::

Again $2\pi$. A chance?

:::try corners
An island has straight beaches and, between them, corners that are rounded by arcs of circles. At a corner the direction of the coast turns by the angle $\alpha$, and the arc has the radius $r$. Some corners belong to bays. How fast does the area fall at the first moment? (For a corner in a bay $\alpha$ is negative.)
+++ A hint
How long is the arc, and what is its speed?
+++ Another hint
Walk once around the island. By how much do you turn in all, if turns to the right are counted negative?
+++ Ours
The arc has the length $r|\alpha|$ and the speed $\frac1r$ at a cape and $-\frac1r$ in a bay. So at this moment the corner adds $\alpha$, with its sign, to the speed at which the area falls, and the radius cancels. (Later its share is the angle by which it turns then.) A bay gives back its angle. The straight beaches have the speed $0$ at this moment, and the places where they meet the arcs have no length. Together the loss is the sum of all turns, where those in the bays count negative. Whoever walks once around an island has turned by one full turn, $2\pi$. *So the area falls with the speed $2\pi$, for a star as for a disc.*
:::

What is true for corners is true for every smooth coast. As $\kappa$ says how fast the direction turns on each unit of length, the loss in a unit of time is $\int\kappa\,ds$, the sum of all turns, and [a closed line without crossings makes exactly one full turn](A:geo.curves.rotation-index).

:::law The area falls evenly
As long as the coast of an island is a smooth closed line without crossings, the area of the island falls by $2\pi$ in each unit of time.
:::

:::try area_law
Prove it without strips. Let the coast at the time $t$ be run through by $\gamma(u, t)$, with the land on the left, where $u$ goes around once. The area is $A = \frac12\int\det(\gamma, \gamma_u)\,du$, because the triangle with one corner at $0$ over a small piece $\gamma_u\,du$ of the coast has the area $\frac12\det(\gamma, \gamma_u)\,du$, counted negative if it is run through to the right, and the pieces outside the island cancel. (An index means a derivative.)
+++ A hint
Take the derivative by $t$ under the integral, and integrate by parts, so that $\gamma_t$ has no derivative by $u$ any more.
+++ Another hint
$\gamma_t = \kappa N$ and $\gamma_u = |\gamma_u|T$, where $T$ is the direction of the coast and $N$ points to the left. What is $\det(N, T)$?
+++ Ours
$2A' = \int\det(\gamma_t, \gamma_u)\,du + \int\det(\gamma, \gamma_{ut})\,du$. The coast is closed, so there are no terms at the ends if we integrate the second one by parts: it is $-\int\det(\gamma_u, \gamma_t)\,du = \int\det(\gamma_t, \gamma_u)\,du$. So $A' = \int\det(\gamma_t, \gamma_u)\,du = \int\kappa\det(N, T)\,ds = -\int\kappa\,ds$. This is $-2\pi$, because the direction makes one full turn to the left.
:::

So an island of area $A$ cannot live longer than $\frac A{2\pi}$. *If the two islands both live until nothing is left of them, they are gone at the same moment.* The capes run fast, but the bays give back exactly what is needed.

:::piece islands
:::

:::try lakes
An island has a lake with the same rule: its shore moves with the speed of its bend. What happens to the area of the land? And if there are two lakes, or three?
+++ A hint
Seen from the lake, what does its shore do?
+++ Ours
The shore of a lake is a closed line without crossings, and it moves towards the side around which it bends. Seen from the lake it is the coast of an island of water. So the lake loses the area $2\pi$ in each unit of time, and this becomes land. With one lake the land loses $2\pi$ at the sea and gains $2\pi$ at the lake. *Its area does not change until the lake is gone.* With two lakes the land grows by $2\pi$, and with $k$ lakes by $2\pi(k - 1)$.
:::

:::found
The speed is written at each single place of the coast, and yet the sum over all places knows only that one has gone around once. But the word "if" is still there: does every island live until its area is used up?
:::

# The shortest way down
@ Why this rule and no other?

A sea does not obey such a simple rule. But there are lines that do. If a piece of metal is heated, the borders between its grains wander, and William Mullins described this in 1956 by exactly this law. Such a border costs energy, and the more, the longer it is. So let us look at the length.

:::try length_rate
A closed smooth line moves in such a way that each place has the speed $v$ in the direction $N$, to the left. The function $v$ may be any smooth one. Show that its length changes by
$$L' = -\int\kappa v\,ds .$$
+++ A hint
Test it with a circle first. Then take the derivative of $L = \int|\gamma_u|\,du$ under the integral.
+++ Another hint
The derivative of $|\gamma_u|$ is $\langle T, \gamma_{ut}\rangle$, and $\gamma_{ut}$ is the derivative of $vN$ by $u$. Which part of it has the direction $T$?
+++ Ours
We have $|\gamma_u|_t = \langle T, \gamma_{ut}\rangle = \langle T, (vN)_u\rangle = v_u\langle T, N\rangle + v\langle T, N_u\rangle$. The first term is $0$. As $N$ is $T$, turned by a right angle, it turns with the same speed, so $N_u = -\kappa|\gamma_u|T$. So $|\gamma_u|_t = -\kappa v|\gamma_u|$, and this is integrated over $u$.
:::

:::try steepest
Two moves $v$ of the same line are equally strong if $\int v^2\,ds$ is the same number. Show that among all moves that are as strong as $v = \kappa$ this one makes the line shorter the fastest.
+++ A hint
The inequality of Cauchy and Schwarz.
+++ Ours
$\bigl(\int\kappa v\,ds\bigr)^2 \le \int\kappa^2\,ds \cdot \int v^2\,ds$, and the right side is $\bigl(\int\kappa^2\,ds\bigr)^2$ for a move that is as strong as $\kappa$. So $-L' \le \int\kappa^2\,ds$, with equality for $v = \kappa$. (And only for this one. Equality in the first step needs that $v$ is a multiple of $\kappa$, and of the same strength are only $\kappa$ and $-\kappa$. The second one makes the line longer.)
:::

So our coast does not only *get* shorter. It is a line that goes down the steepest way, if one thinks of all closed lines as a landscape and of the length as the height. *It wants to be shorter, and nothing else.*

One can write the rule in still another way. If $s$ is the length along the coast, then $\gamma_s = T$ and $T_s = \kappa N$. So the rule says $\gamma_t = \gamma_{ss}$. This looks like the equation for warmth in a wire: each place moves towards the middle between its neighbours on both sides. But it is not quite the same, for the length $s$ is measured on the line itself, and the line gets shorter.

How fast is it? For our rule $L' = -\int\kappa^2\,ds$. The numbers $\kappa$ may be spread along the coast in many ways, but their sum is $2\pi$.

:::try length_bound
Show that $(L^2)' \le -8\pi^2$ for every island. When does equality hold?
+++ A hint
Compare $\int\kappa^2\,ds$ with $\int\kappa\,ds$.
+++ Ours
By Cauchy and Schwarz $4\pi^2 = \bigl(\int\kappa \cdot 1\,ds\bigr)^2 \le \int\kappa^2\,ds \cdot L$. So $L' \le -\frac{4\pi^2}L$ and $(L^2)' = 2LL' \le -8\pi^2$. Equality holds exactly if $\kappa$ is constant, so for a circle.
:::

Now put two numbers beside each other. The area gives $(4\pi A)' = -8\pi^2$, always. The length gives $(L^2)' \le -8\pi^2$. *The square of the length falls at least as fast as $4\pi$ times the area.*

:::law The surplus
As long as the coast of an island is a smooth closed line without crossings, the number $L^2 - 4\pi A$ never grows.
:::

:::piece pull
:::

:::try best_shape
Suppose that an island lives until its area is $0$. What follows for $L^2 - 4\pi A$ at the beginning? What do you know about the island if this number is $0$ at the beginning?
+++ A hint
What sign has the number at the last moment?
+++ Another hint
For the second question: how can a number that never grows and is never negative stay at $0$?
+++ Ours
Shortly before the end $A$ is as small as one likes, and $L^2$ is positive. So $L^2 - 4\pi A$ is then greater than each negative number that one names. As it has never grown, it was at least $0$ at the beginning: $L^2 \ge 4\pi A$.

If it is $0$ at the beginning, the same argument, begun at any later moment, says that it is never negative. So it stays $0$, and its derivative is $0$. Then equality holds in $(L^2)' \le -8\pi^2$ at the first moment, and the island is a disc.
:::

This is the old theorem of Dido: *among all islands with a coast of the length $L$ the round one is the largest.* It has [other proofs](A:ana.fourier.isoperimetric), and so it is safe. But look at what has happened here. No shapes were compared, and nobody has looked for the best one. The island only had to live, and to shrink to the end.

It is a strange proof, because it needs the whole future of the island. A coast could touch itself before the end and tie off a cape. It could get a corner. It could wear thin somewhere and tear. Then the calculation stops in the middle.

:::answer 1
You know when an island of the area $A$ must be gone at the latest, and that the surplus $L^2 - 4\pi A$, which is $0$ only for a disc, never grows. **How does a shrinking coast come to its end?** What could still go wrong?
:::

:::found
Time and shape hang together. An island that lives to its natural end carries a proof in itself that its coast encloses no more than a circle of the same length does.
:::

# Nobody meets anybody
@ Can a coast touch itself?

First take two coasts. A large island has a lake, and in the lake lies a small island. Or two islands lie side by side in the sea. All shores move at the same time. Can two of them ever meet?

Let $P$ and $Q$ be a place on the first coast and a place on the second one, as close to each other as two such places can be. We look only at these two and ask whether they come nearer.

:::try nearest
Let the distance $d$ of $P$ and $Q$ be the smallest between the two coasts, with $d > 0$. Put $P$ at $(0, 0)$ and $Q$ at $(0, d)$. Show that both coasts are level there, so that near $P$ and $Q$ they are graphs $y = f(x)$ and $y = d + g(x)$ with $f(0) = g(0) = 0$ and $f'(0) = g'(0) = 0$. Then show that $g''(0) \ge f''(0)$. What does this say about the speeds of $P$ and $Q$?
+++ A hint
If the first coast had a slope at $P$, one could go a little along it and come nearer to $Q$.
+++ Another hint
For the second part compare the places above one another at $x$. How far apart are they at least?
+++ Ours
The distance from $Q$ to a moving place of the first coast has a smallest value at $P$. So its derivative is $0$ there, and this says that the coast at $P$ is perpendicular to $PQ$. In the same way for $Q$.

The places $(x, f(x))$ and $(x, d + g(x))$ lie on the two coasts, so their distance is at least $d$. For small $x$ this distance is $d + g(x) - f(x)$. So $g - f$ has a smallest value at $0$, and $g''(0) \ge f''(0)$.

Where a graph $y = f(x)$ is level, it moves upwards with the speed $f''$. (If $f''(0) > 0$, the coast bends upwards and moves upwards, on whatever side the land is. The curvature $\kappa$ is $f''$ or $-f''$ there, but the direction $N$ changes its sign along with it.) *So $Q$ runs away from $P$ at least as fast as $P$ follows.*
:::

At the moment at which two places are the nearest ones, their distance does not fall. Does this mean that the smallest distance never falls? The pair of nearest places can change from moment to moment. One has to look more closely, and it is worth doing it once.

:::try first_time
Let $d(t)$ be the smallest distance of the two coasts at the time $t$. Suppose that $d(b) < d(a)$ for some $a < b$, and lead this to a contradiction.
+++ A hint
Leave yourself some room: look at $h(t) = d(t) + \varepsilon(t - a)$ with a small $\varepsilon > 0$, for which still $h(b) < h(a)$.
+++ Another hint
Take a height $m$ between $h(b)$ and $h(a)$, and the first moment $t^\ast$ at which $h$ has come down to $m$. Follow the two places that are nearest to each other at this moment back in time.
+++ Ours
We may suppose that $d > 0$ up to the time $b$. For if the coasts meet, $d$ comes down continuously to $0$ before their first meeting, and we take for $a$ the beginning and for $b$ a moment shortly before the meeting.

Choose $\varepsilon$ and $m$ as in the hints, with $h(b) < m < h(a)$. As $h$ is continuous, there is a first moment $t^\ast$ with $h(t^\ast) = m$, and before it $h > m$.

At the moment $t^\ast$ let $P$ and $Q$ be nearest places, and let $D(t)$ be the distance of these two moving places at other moments. Always $D(t) \ge d(t)$, and $D(t^\ast) = d(t^\ast)$. So for $t < t^\ast$
$$D(t) + \varepsilon(t - a) \ge h(t) > m = D(t^\ast) + \varepsilon(t^\ast - a) .$$
So the left side comes down to its value at $t^\ast$, and its derivative there is at most $0$: $D'(t^\ast) \le -\varepsilon$. But by the last task $D'(t^\ast) \ge 0$. This is a contradiction.
:::

:::law Two coasts keep their distance
Let two closed smooth coasts move by the rule, and let them have no common point at the beginning. Then their smallest distance never falls, as long as both exist.
:::

:::piece between
:::

This is a strong instrument, because one of the two coasts may be a circle, and for circles we know everything.

:::try sandwich
An island contains a disc of radius $r$ in its inside, and it lies inside a disc of radius $R$. When is it gone at the latest? For how long is it safe?
+++ A hint
Let the two circles shrink too.
+++ Ours
The three coasts do not touch at the beginning, so they never do. The large circle is gone at the time $\frac{R^2}2$, and the island is always inside it. So the island is gone or has broken its smoothness by then. As long as the coast is smooth and the time is less than $\frac{r^2}2$, the small disc is still there and inside the island. So the area cannot be used up before. That the coast does not break before either is a part of the theorem of Gage, Hamilton and Grayson, to which we come soon.
:::

:::try spiral
A narrow island winds around like a clock spring, a thousand times, inside a disc of radius $1$. Its coast is thousands of units long. How long does it live at most? Give two different bounds.
+++ A hint
One bound comes from the disc and one from the area.
+++ Ours
By the disc it lives at most for the time $\frac12$. By the area at most $\frac A{2\pi}$, and the area is at most half of $\pi$ if the water covers at least half of the disc, so then the time is at most $\frac14$. These are bounds for the time in which its coast is smooth. The theorem of Gage, Hamilton and Grayson, to which we come soon, says more: the coast does not break before the area is used up, and it becomes round. *So in this short time the whole spiral unwinds.*
:::

And one coast with itself? The trick with the nearest places does not work at once, because each place has neighbours on the same coast as near as one likes. In 1998 Gerhard Huisken found what to look at. Take two places of the coast with the straight distance $d$, and let $\ell$ be the way between them along the coast. On a circle of the same length $L$ two such places would have the distance $\frac L\pi\sin\frac{\pi\ell}L$. He compared $d$ with this number. The quotient is $1$ for every pair on a circle, and it is small where a coast nearly touches itself. If two places of a smooth coast come together, it tends to $1$, everywhere equally well, because the direction of the coast changes continuously. So with the value $1$ for two equal places it is a continuous function of the pair, and positive if the coast does not cross itself. The pairs of places form a closed and bounded set, so there is a smallest quotient, and it is positive. *He proved that the smallest quotient never falls.* The proof looks at the worst pair, as we did, with second derivatives. One finds it in the [lectures of Robert Haslhofer](https://arxiv.org/abs/2604.01981), Section 5.

So a coast never touches itself. But does the motion go on at all? For some time it does, from every smooth coast, and there is only one way on. It can stop only if somewhere the bend grows beyond all bounds (both are in Section 2 of the same lectures). With this, and with much more work, one comes to the end of the story, which was first reached in another way. In 1986 Michael Gage and Richard Hamilton proved it for convex islands, and in 1987 Matthew Grayson for all of them.

:::law What Gage, Hamilton and Grayson proved
Every island with a smooth coast lives exactly for the time $\frac A{2\pi}$. At some moment all its bays are filled. Then it shrinks to one point, and it becomes round while it does so.
:::

*So the star and the disc are gone at the same moment, and just before it both are nearly round.* We do not prove this theorem here. But we can see much of it with our own means, and also where it ends.

:::found
Two coasts never meet, because at each moment the distance of the two nearest places has no tendency to fall. So a circle can be a watchman for any island.
:::

# A shape on its way
@ How does a long cape retreat?

A long cape with parallel shores gets shorter from its tip. Where its shores are straight, their speed is $0$. How fast does the tip run, and which shape does it take? After a while one may expect that the shape stays and only moves.

:::try reaper
Look for a coast that is a graph $y = f(x)$ and that our rule moves upwards with the speed $1$ without any change. The land lies above it. Let $\theta(x)$ be the angle of its direction, so $f' = \tan\theta$. Find $\theta$ and then $f$.
+++ A hint
If the whole graph moves up with the speed $1$, how fast does it move at a right angle to itself, at a place with the direction $\theta$?
+++ Another hint
The curvature is $\frac{d\theta}{ds}$, and $dx = \cos\theta\,ds$.
+++ Ours
At a right angle to itself the graph moves with the speed $\cos\theta$. The curvature is $\frac{d\theta}{ds} = \theta'(x)\cos\theta$. So the rule says $\theta'\cos\theta = \cos\theta$, that is, $\theta' = 1$. With $\theta(0) = 0$ we get $\theta = x$. So $f' = \tan x$ and $f = -\ln\cos x$, for $-\frac\pi2 < x < \frac\pi2$.
:::

The direction is equal to the place: there is hardly a simpler equation. The curve comes down from infinitely high along one wall, turns at the bottom, and goes up along the other. The land between is a cape of the width $\pi$ without end, and its tip retreats with the speed $1$. Mathematicians call this curve the *grim reaper*: whatever is in its way must go.

:::try width
How fast does the tip of a cape of the width $w$ retreat, if it has this shape? How does the area fall there?
+++ A hint
Enlarge the whole picture by the factor $\lambda$. How do speeds change if the rule stays the same?
+++ Ours
If all lengths are multiplied by $\lambda$, the curvature is divided by $\lambda$, and so are the speeds. For the width $w$ we need $\lambda = \frac w\pi$. So the speed is $\frac\pi w$. *A cape half as wide retreats twice as fast.* In a unit of time the graph rises by $\frac\pi w$ at each $x$. So over each $x$ in the strip of the width $w$ an upright piece of the length $\frac\pi w$ is lost, and together this is the area $\pi$, for every width.
:::

This is half of $2\pi$, and one sees why: at the tip the direction makes only half a turn. A long narrow island has two ends. If both look nearly like this curve, each of them takes about $\pi$, and together this is the $2\pi$.

:::piece cape
:::

Now we can see what Huisken's quotient is good for. Suppose that a coast breaks before its end. Then somewhere the bend grows beyond all bounds. One takes a magnifying glass to well chosen places and moments and enlarges the picture more and more, so that the bend there is always about $1$. One can prove that only two pictures are possible: a closed coast that becomes round, or a reaper.

:::try huisken
For two places of the reaper let $d$ be their straight distance and $\ell$ the way between them along the curve. Show that $\frac d\ell$ becomes as small as one likes. Why can a coast without crossings never look more and more like a reaper under the magnifying glass?
+++ A hint
Take two places at the same height, far up on the two walls.
+++ Another hint
Huisken's quotient is $d$ divided by $\frac L\pi\sin\frac{\pi\ell}L$, where $\ell$ is the shorter way. Compare $\frac L\pi\sin\frac{\pi\ell}L$ with $\ell$, for $\ell \le \frac L2$. And what does an enlargement do to the quotient?
+++ Ours
Two places at the height $h$ have a distance less than $\pi$, and the way between them goes down and up again, so $\ell > 2h$. So $\frac d\ell < \frac\pi{2h}$.

For $\ell \le \frac L2$ we have $\frac L\pi\sin\frac{\pi\ell}L \ge \frac{2\ell}\pi$, because the sine lies above its chord up to the right angle. So the quotient is at most $\frac{\pi d}{2\ell}$. An enlargement changes it nowhere, since all lengths grow by the same factor. If the coast looked more and more like a reaper, it would have pairs of places with quotients as close to $0$ as one likes. (Under the glass the whole coast gets longer beyond all bounds, for it looks like a longer and longer piece of the reaper. So the way over the tip is in the end the shorter one.) But the smallest quotient is positive at the beginning, as we have seen, and it never falls. *So the reaper is excluded.* What is left is a closed coast that becomes round under the glass. Such a coast shrinks to a point, so its area is used up, and it did not break before its end.
:::

This is the proof of the great theorem in Haslhofer's lectures, Section 6, up to the part with the magnifying glass, which is the hard one.

Does an island exist that looks more and more like two reapers, one from each side, the further one goes back in time? Since the rule is not linear, one cannot simply add two solutions. All the more surprising is the next one.

:::try paperclip
Show that the closed curve
$$\cosh y = e^{-t}\cos x, \qquad -\tfrac\pi2 < x < \tfrac\pi2,$$
moves by the rule for all $t < 0$.
+++ A hint
Let $F(x, y, t) = \cosh y - e^{-t}\cos x$. The curve is the set $F = 0$, and the land is where $F < 0$. How fast does the curve move outwards, in terms of $F_t$ and the length of $\nabla F = (F_x, F_y)$?
+++ Another hint
Where $\nabla F \ne 0$, the curvature of a curve $F = 0$ around the set $F < 0$ is $\frac{F_{xx}F_y^2 - 2F_{xy}F_xF_y + F_{yy}F_x^2}{|\nabla F|^3}$. (Differentiate $F(\gamma(s)) = 0$ twice, with $\gamma_{ss} = \kappa N$ and $N = -\frac{\nabla F}{|\nabla F|}$.) Use that $e^{-t}\cos x = \cosh y$ on the curve.
+++ Ours
If a place of the curve moves outwards with the speed $v$, then $F$ stays $0$ along it, so $F_t + v|\nabla F| = 0$. Here $F_t = e^{-t}\cos x$, and on the curve this is $\cosh y$. So $v = -\frac{\cosh y}{|\nabla F|}$.

For the curvature we have $F_{xx} = e^{-t}\cos x = \cosh y$ on the curve, $F_{yy} = \cosh y$ and $F_{xy} = 0$. So the numerator is $\cosh y\,(F_y^2 + F_x^2)$, and $\kappa = \frac{\cosh y}{|\nabla F|}$. *So $v = -\kappa$, and this is the rule.* (The gradient $(e^{-t}\sin x, \sinh y)$ is $0$ only for $x = y = 0$, and this point is not on the curve for $t < 0$.)
:::

At the time $t = 0$ the curve is only the point $(0, 0)$. And long before, for $t = -20$, it is an island nearly as wide as $\pi$ and about $41$ units long, and each end looks nearly like a reaper. (If one shifts the lowest point to $(0, 0)$ and goes back in time without end, this end tends to the reaper $y = -\ln\cos x$. For $\operatorname{arcosh}z - \ln2z$ goes to $0$ for large $z$.) It is called the paperclip.

:::piece clip
:::

:::try integral
How large is the area of the paperclip at the time $t = -\tau$? Use this to find the integral
$$\int_{-a}^a\operatorname{arcosh}(e^\tau\cos x)\,dx, \qquad \cos a = e^{-\tau}, \quad 0 < a < \tfrac\pi2,$$
for $\tau > 0$.
+++ A hint
You do not have to integrate. When is the island gone?
+++ Ours
The island is gone at the time $0$, and its area falls by $2\pi$ in each unit of time. So its area is $2\pi\tau$. For each $x$ it reaches from $-y$ to $y$ with $y = \operatorname{arcosh}(e^\tau\cos x)$. So twice the integral is $2\pi\tau$, and *the integral is $\pi\tau$*.

(One has to know that the area goes to $0$ at the end. On the curve $\cosh y \le e^\tau$ and $\cos x \ge e^{-\tau}$, so for $\tau \to 0$ the whole island comes to the point $(0, 0)$.)
:::

Try it with a table of integrals, if you like. The island computes it by dying.

:::try missing
The paperclip is $2\operatorname{arcosh}(e^\tau)$ long, and this is $2\tau + 2\ln2$ up to a number that goes to $0$. A rectangle of the width $\pi$ with this length has an area of about $2\pi\tau + 2\pi\ln2$. So about $2\pi\ln2$ is missing at the two rounded ends. Which integral of the logarithm have you computed with this?
+++ A hint
How far is the reaper $y = -\ln\cos x$ from its lowest line $y = 0$?
+++ Ours
For large $\tau$ the rounded end looks near its tip more and more like a reaper. Between the reaper and the line through its lowest point lies the area $\int_{-\pi/2}^{\pi/2}-\ln\cos x\,dx$. There are two ends, so this should be $\pi\ln2$, and this is its true value. 

This can be made a proof. On the whole strip $|x| < \frac\pi2$ let $g_\tau(x) = \operatorname{arcosh}\bigl(\max(1, e^\tau\cos x)\bigr) - \tau$. By the last task its integral is $\pi\tau - \pi\tau = 0$. For $z \ge 1$ we have $\ln z \le \operatorname{arcosh}z \le \ln2z$, and so $\ln\cos x \le g_\tau(x) \le \ln2$ everywhere. These bounds do not depend on $\tau$. The lower one has a finite integral: put $u = \frac\pi2 - |x|$. The sine lies above its chord, so $\cos x = \sin u \ge \frac{2u}\pi$ and $0 \le -\ln\cos x \le -\ln\frac{2u}\pi$. And the integral of $\ln u$ from $0$ is finite, because $u\ln u - u$ goes to $0$ with $u$. For $\tau \to \infty$ the functions $g_\tau$ tend to $\ln2 + \ln\cos x$. By the theorem on dominated convergence the integral of this limit is the limit of the integrals, so it is $0$, too.
:::

:::found
There are islands whose whole life one can write down. The time to the end depends on the area alone. Of two capes that have the form of a reaper the narrower one retreats faster, but both lose the same area in each unit of time.
:::

# Rounder
@ Is the end always round?

Take an island that is nearly round. Its coast is a circle with small waves, $r = R + \varepsilon\cos n\theta$, where $\varepsilon$ is much smaller than $R$. The number $n$ says how many teeth there are. It is a whole number, at least $1$, and it stays fixed.

:::try waves
Calculate with $\varepsilon$ only to first order, so leave out everything with $\varepsilon^2$. In polar coordinates a curve $r(\theta)$ has the curvature $\frac{r^2 + 2r'^2 - rr''}{(r^2 + r'^2)^{3/2}}$. Show that for $r = R + \eta(\theta)$ this is $\frac1R - \frac{\eta + \eta''}{R^2}$ to first order. Then show that the rule keeps the form of the coast, with
$$R' = -\frac1R, \qquad \varepsilon' = -\frac{n^2 - 1}{R^2}\,\varepsilon .$$
Then find $\varepsilon$ as a function of $R$.
+++ A hint
To first order the coast moves inwards along the radius with the speed $\kappa$.
+++ Another hint
Divide $\varepsilon'$ by $R'$.
+++ Ours
Without the squares of $\eta$, $\eta'$ and $\eta''$ the numerator is $R^2 + 2R\eta - R\eta''$ and the denominator $R^3 + 3R^2\eta$. The quotient is $\frac1R\bigl(1 + \frac{2\eta - \eta''}R - \frac{3\eta}R\bigr) = \frac1R - \frac{\eta + \eta''}{R^2}$.

For $\eta = \varepsilon\cos n\theta$ we have $\eta + \eta'' = (1 - n^2)\varepsilon\cos n\theta$. So $\kappa = \frac1R + \frac{n^2 - 1}{R^2}\varepsilon\cos n\theta$. The coast has a slope against the circle, but this changes the speed along the radius only in second order. So $R' + \varepsilon'\cos n\theta = -\kappa$ for every $\theta$. As $n \ge 1$, the mean over all $\theta$ gives the first equation, and what is left gives the second. (For $n = 0$ there would be no teeth, only another radius.)

$\frac{d\varepsilon}{dR} = \frac{\varepsilon'}{R'} = (n^2 - 1)\frac\varepsilon R$. So $\varepsilon = c\,R^{n^2 - 1}$ with a constant $c$.
:::

What counts is the height of the teeth compared with the island, $\frac\varepsilon R = c\,R^{n^2 - 2}$. For $n = 5$ the exponent is $23$. When the radius has fallen by only a tenth, the teeth are relatively eleven times lower. For an oval, $n = 2$, the exponent is only $2$. For $n \ge 2$ this says: *the finer the teeth, the faster they get low compared with the island.* The oval is the slowest of these, but it gets lower, too. (In this calculation no teeth are ever quite gone.) (And $n = 1$? A circle with $\varepsilon\cos\theta$ is, to first order, the same circle, shifted a little. It keeps its shift.)

:::piece ripples
:::

This is a calculation for small waves. What is true for an island that is not nearly round? We need a number that measures roundness and does not depend on the size. Take $\frac{L^2}A$. For a disc it is $4\pi$, and for every other island it is larger.

:::try ratio
Show that $\frac{L^2}A$ does not grow as long as
$$\int\kappa^2\,ds \ge \frac{\pi L}A .$$
Is this a consequence of $\int\kappa^2\,ds \ge \frac{4\pi^2}L$?
+++ A hint
The rule for quotients.
+++ Ours
$$\Bigl(\frac{L^2}A\Bigr)' = \frac{2LL'A - L^2A'}{A^2} = -\frac{2L}A\Bigl(\int\kappa^2\,ds - \frac{\pi L}A\Bigr),$$
because $L' = -\int\kappa^2\,ds$ and $A' = -2\pi$. So the sign depends on the inequality.

It does not follow from it. As $L^2 \ge 4\pi A$, we have $\frac{\pi L}A \ge \frac{4\pi^2}L$. So more is asked than what Cauchy and Schwarz have given us.
:::

Is it always true?

:::try unrounder
Two round islands of radius $1$ are joined by a straight tongue of land of the length $\ell$ and the width $\frac1\ell$. Where its shores meet the two coasts, the four corners are rounded by arcs of radius $\frac14$, each of which turns by less than a right angle. Show that $\frac{L^2}A$ grows at first, if $\ell$ is large.
+++ A hint
How large can $\int\kappa^2\,ds$ be? On an arc of radius $r$ that turns by the angle $\alpha$ it is $\frac{|\alpha|}r$, also in a bay.
+++ Another hint
The whole island has less area than $8$.
+++ Ours
On the straight shores $\kappa = 0$. The two round coasts give at most $2 \cdot 2\pi = 4\pi$, and the four arcs less than $4 \cdot \frac\pi2 \cdot 4 = 8\pi$. So $\int\kappa^2\,ds < 12\pi$, however long the tongue is.

The discs have together the area $2\pi$, the tongue at most $1$, and what is filled in at the four corners is less than the four squares over the radius $\frac14$, so less than $\frac14$. So $A < 8$. And $L > 2\ell$, since each of the two shores of the tongue is shorter than $\ell$ by less than $1$, and the round coasts are longer than that. So $\frac{\pi L}A > \frac{\pi\ell}4 \ge 12\pi$ for $\ell \ge 48$. *So such an island gets less round at first:* its area falls evenly, and its length falls at a speed below $12\pi$, however long it is. So for a large $\ell$ it loses only a tiny share of its length, for nearly the whole coast is straight and has the speed $0$ at first. (The bend of this coast jumps at some places, and our rule was for smooth coasts. So let $\gamma(s)$ run through it with the speed $1$, and replace each place $\gamma(s)$ by a mean of the places $\gamma(s + u)$ with $|u| < \delta$, with a fixed smooth weight that is made narrower with $\delta$. The new coast is smooth. If $\delta$ goes to $0$, its places and directions go to the old ones, everywhere equally well, so it has no crossings for small $\delta$. Its second derivatives stay bounded and go to the old ones except at the jumps. So $L$, $A$ and $\int\kappa^2\,ds$ go to their old values. The inequality is strict, so it holds for a small $\delta$, too, and there $\frac{L^2}A$ really grows at first.)
:::

:::piece tongue
:::

For convex islands, that is, for those without bays, the inequality is true, and it has a proof with a game. *Throw rings at the island.*

:::piece rings
:::

A ring is a circle of radius $r$. We throw it anywhere and count the points in which it meets the coast. Let $n(c)$ be this number for a ring with the centre $c$.

:::try ring_count
Show that $\int n(c)\,dc = 4rL$, where the integral is over the whole plane.
+++ A hint
Describe a meeting by two numbers: the place $s$ on the coast, and the angle $\varphi$ of the direction from this place to the centre of the ring.
+++ Another hint
The centre is $c = \gamma(s) + r(\cos\varphi, \sin\varphi)$. How much area do small steps in $s$ and $\varphi$ cover?
+++ Ours
A step $ds$ moves $c$ by $ds$ in the direction $T$ of the coast. A step $d\varphi$ moves it by $r\,d\varphi$ at a right angle to the direction $\varphi$. The two steps span a parallelogram of the area $r|\cos\beta|\,ds\,d\varphi$, where $\beta$ is the angle between the direction $\varphi$ and $T$. (If the ring crosses the coast at a right angle to it, that is for $\varphi$ in the direction $\pm T$, the parallelogram is a rectangle.) Each centre $c$ is covered as often as the ring meets the coast, so $n(c)$ times, because each meeting belongs to one pair $(s, \varphi)$. For a map that is not one to one the usual rule for new variables becomes the *area formula*, which we quote: the integral of the factor $r|\cos\beta|$ over all pairs is the integral over the plane of the number of pairs that go to $c$. (Pairs with the factor $0$ do no harm. Their images have together the area $0$.) So the integral is $\int_0^L\int_0^{2\pi}r|\cos\beta|\,d\varphi\,ds = 4rL$, because the integral of $|\cos|$ over a full turn is $4$.
:::

:::try two_hits
Let the island $K$ be convex. Let $a$ be the radius of the largest disc in $K$, and $b$ the radius of the smallest disc that contains $K$. Take a ring of radius $r$ with $a \le r \le b$. Show that
$$rL \ge A + \pi r^2 .$$
+++ A hint
For which centres does the full disc of the ring meet the island? The area of the set of these centres is [$A + rL + \pi r^2$](A:geo.integral.steiner).
+++ Another hint
Can the ring miss the coast for such a centre? And how often does a closed line meet a ring, if it meets it at all and does not only touch it?
+++ Ours
Let the disc of radius $r$ around $c$ meet the island, and suppose that the ring does not meet the coast. Then one of the two lies in the inside of the other. If the disc lies in the inside of $K$, there is a larger disc in $K$, against $r \ge a$. If $K$ lies in the open disc, there is a smaller disc around $K$, against $r \le b$. So the ring meets the coast.

Whoever walks once along the coast crosses the ring as often outwards as inwards. So $n(c) \ge 2$, except for the centres for which the ring only touches the coast, and these fill no area. (Such a centre is $\gamma(s) + rN(s)$ or $\gamma(s) - rN(s)$ for the place $\gamma(s)$ at which the ring touches, and these are only two curves.) So
$$4rL = \int n(c)\,dc \ge 2(A + rL + \pi r^2),$$
and this is the claim.
:::

:::piece hits
:::

This is the inequality of Bonnesen. It says more than Dido's theorem: for the number $r$ the parabola $\pi r^2 - rL + A$ is not positive, so it has a zero, and $L^2 - 4\pi A \ge 0$. But we want to use it for a whole interval of radii at once.

:::try support
Let the island be convex and symmetric about the point $0$. For a place $\gamma(s)$ of the coast let $p(s)$ be the distance of the tangent there from $0$. Show that $a \le p(s) \le b$, with the two radii of the last task, and then that $\int p^2\,ds \le \frac{LA}\pi$.
+++ A hint
With each tangent there is a second one on the other side. So the island lies in a strip.
+++ Another hint
Use $rL \ge A + \pi r^2$ for $r = p(s)$, and integrate over the coast. What is $\int p\,ds$?
+++ Ours
The tangent at $\gamma(s)$ and its mirror image are parallel and have the distance $2p(s)$. The island lies between them, so no disc in it has a radius greater than $p(s)$. And $p(s) \le |\gamma(s)|$. The smallest disc around $K$ has its centre at $0$: if a disc with the centre $c$ contains $K$, the one with the centre $-c$ does so, too, and with $|x - c|, |x + c| \le b$ also $|x| \le b$. So $|\gamma(s)| \le b$.

By the last task $p(s)L \ge A + \pi p(s)^2$ for every $s$. The triangle with the corner $0$ over a small piece $ds$ of the coast has the area $\frac12p\,ds$, so $\int p\,ds = 2A$. Integrate over the coast: $2AL \ge AL + \pi\int p^2\,ds$.
:::

:::try gage
Go on from there: show that $\int p\kappa\,ds = L$, and then that $\int\kappa^2\,ds \ge \frac{\pi L}A$.
+++ A hint
$p = -\langle\gamma, N\rangle$ and $T_s = \kappa N$.
+++ Another hint
Cauchy and Schwarz with $p$ and $\kappa$.
+++ Ours
$\int p\kappa\,ds = -\int\langle\gamma, T_s\rangle\,ds = \int\langle T, T\rangle\,ds = L$, by parts, because the coast is closed. So
$$L^2 = \Bigl(\int p\kappa\,ds\Bigr)^2 \le \int p^2\,ds \cdot \int\kappa^2\,ds \le \frac{LA}\pi\int\kappa^2\,ds .$$
Divide by $\frac{LA}\pi$.
:::

Does the island stay convex and symmetric while it shrinks? Symmetric, yes: the turned island moves by the same rule, and [from one coast there is only one way on](https://arxiv.org/abs/2604.01981). For convex we ask how the curvature changes.

:::try stays_convex
Let $\theta$ be the angle of the direction of the coast. In the task on the change of the length we saw that $|\gamma_u|_t = -\kappa^2|\gamma_u|$ for our rule. So for every function $g$ on the moving coast $(g_s)_t = (g_t)_s + \kappa^2g_s$. Show that $\theta_t = \kappa_s$ and then $\kappa_t = \kappa_{ss} + \kappa^3$. Conclude that a coast without bays never gets one: if $\kappa \ge 0$ everywhere at the beginning, this stays so.
+++ A hint
Use the rule for $g = \gamma$ first: $T_t = (\gamma_s)_t$. And $\kappa = \theta_s$.
+++ Another hint
Look at the place where $\kappa$ is smallest. What sign has $\kappa_{ss}$ there? To have some room, look at $\kappa + \varepsilon e^{\lambda t}$ with a small $\varepsilon > 0$ and a large $\lambda$.
+++ Ours
$T_t = (\kappa N)_s + \kappa^2T = \kappa_sN - \kappa^2T + \kappa^2T = \kappa_sN$. A direction that changes by $\kappa_sN$ turns with the speed $\kappa_s$, so $\theta_t = \kappa_s$. And $\kappa_t = (\theta_s)_t = (\theta_t)_s + \kappa^2\theta_s = \kappa_{ss} + \kappa^3$.

Look at the coast up to a moment before its end. There $\kappa^2 \le C$ for some number $C$. Take $\lambda > C$. The sum $\kappa + \varepsilon e^{\lambda t}$ is positive at the beginning. Suppose that it is $0$ somewhere later, and take the first moment and a place where this happens. There $\kappa = -\varepsilon e^{\lambda t}$ is smallest and negative. So $\kappa_{ss} \ge 0$, and $\kappa_t \ge \kappa^3 \ge C\kappa > \lambda\kappa$. But at this place the sum has just come down to $0$, so $\kappa_t \le -\lambda\varepsilon e^{\lambda t} = \lambda\kappa$. This is a contradiction. So $\kappa > -\varepsilon e^{\lambda t}$ all the time, for every $\varepsilon > 0$, and this means $\kappa \ge 0$.
:::

:::law Rounder and rounder
For a convex island that is symmetric about a point the number $\frac{L^2}A$ never grows while it shrinks.
:::

Michael Gage proved in 1983 that this is true for all convex islands, without symmetry, and in 1984 that $\frac{L^2}A$ really goes to $4\pi$, the number of the disc.

:::answer 2
You have seen that coasts do not meet, that on a nearly round island fine teeth get low faster than coarse ones, and that a convex island becomes rounder. **How does a shrinking coast come to its end?** Which part of your answer uses that the coast is one closed line without corners?
:::

:::found
Roundness can be measured by throwing rings. And in the equation $\kappa_t = \kappa_{ss} + \kappa^3$ the first term smooths the differences of the bend, as warmth spreads evenly. The second one makes large bends larger. That in the end the shape becomes round all the same is a theorem of its own.
:::

# Three walls meet
@ When does a bubble grow?

Press soap foam between two plates of glass, so that only one layer of bubbles is left. From above one sees a net of walls. The bubbles exchange air through the walls, and after an hour some are large and many are gone. Which ones grow?

In the net three walls meet at each corner. Each wall pulls with the same force, as each is as eager to be short as the others. *So they stand at $120^\circ$ to each other,* for only then three forces of the same size hold the balance. (In a triangle whose angles are all smaller than $120^\circ$, one sees the three sides under the same angle from [the point with the smallest sum of distances](A:geo.plane.fermat).)

Let each wall move by our rule, with the speed of its bend, and let the corners go along in such a way that the three angles stay at $120^\circ$. We look at a cell that is bounded and has no hole: its edge is one closed chain of $n$ smooth walls without crossings, and at each of its $n$ corners the inner angle is $120^\circ$.

:::try cell_rate
How fast does the area of a cell with $n$ walls change?
+++ A hint
The loss is $\int\kappa\,ds$ over its walls, as before. How much of the full turn happens in the walls, and how much in the corners?
+++ Another hint
At a corner the angle inside the cell is $120^\circ$. By how much does one turn there?
+++ Ours
Whoever walks around the cell turns by $2\pi$ in all, if one counts the turns at the corners, too. (Put a very small arc in the place of each corner, and one has a smooth line without crossings.) At each corner the inner angle is $120^\circ$, so one turns by $60^\circ = \frac\pi3$. For the walls $2\pi - n\frac\pi3$ is left, and this is the sum of $\kappa\,ds$. So the area changes with the speed
$$A' = -\Bigl(2\pi - n\frac\pi3\Bigr) = \frac\pi3(n - 6) .$$
(The corners themselves move, but this only changes where the walls end. The strip that a wall sweeps over depends on its speed at a right angle to itself.)
:::

:::law The law of von Neumann and Mullins
In such a net the area of a cell with $n$ walls changes with the speed $\frac\pi3(n - 6)$. Cells with fewer than six walls shrink, those with more than six grow, and those with six keep their area.
:::

*Neither the size of the bubble counts nor its shape, but only the number of its walls.* A tiny bubble with seven walls grows, and a huge one with five shrinks. And our island is the case $n = 0$, without a single corner: it loses $2\pi$.

John von Neumann said this in 1952 about foam. There the walls do not follow our rule: they are arcs of circles, and air goes slowly through them. In the ideal model one measures the air by the area that it fills, and one supposes: the area that passes through a piece of wall in a unit of time is its length times the difference of the pressures on its two sides, up to a factor that is the same for all walls. And this difference is the curvature, with its sign, again up to a common factor. So the wall itself obeys another law. But in suitable units of time a cell of this model loses the area $\int\kappa\,ds$ over its walls, too, and this is the same law. In 1956 Mullins found it for the grains in a metal.

:::piece cell
:::

:::try average
A foam covers a sheet that is closed up like the screen of an old computer game: what leaves on the right comes in on the left, and what leaves above comes in below. For such a net one has $V - E + F = 0$ for the numbers of corners, walls and cells, if each cell is a disc, so that none has a hole and none winds around the sheet. Show that the average number of walls of a cell is exactly $6$. Compare this with the law.
+++ A hint
How many walls end at a corner, and how many cells lie at a wall?
+++ Ours
Three walls end at each corner, and each wall has two ends, so $3V = 2E$. Each wall belongs to two cells (or twice to the same one, and then it counts twice for this cell, as one passes it twice on the way around), so the numbers of walls of all cells add up to $2E$. From $F = E - V = E - \frac23E = \frac13E$ we get the average $\frac{2E}F = 6$.

By the law the areas of all cells change together with the speed $\frac\pi3\sum(n - 6) = 0$. This must be so, since the sheet does not grow. *One could have found the six in this way without counting corners.*
:::

So all areas in such a foam rest only in one case: if all cells have six walls, as in a honeycomb. As soon as there is one cell with seven walls, there is somewhere one with five or fewer, and it shrinks as long as it has so few. (The number can change. If a wall between two cells shrinks to nothing, the net finds a new order there, and other cells gain a wall.)

:::try three_walls
A cell with three walls and the area $A$ keeps its three walls until its end, and it has three different neighbours. The three outer walls at its corners remain, and nothing else happens to the neighbours at the last moment. When is the cell gone? What happens to its three neighbours at that moment, and what does this mean for their future?
+++ A hint
How many walls does each neighbour lose?
+++ Ours
It loses $\frac\pi3 \cdot 3 = \pi$ in each unit of time, so it is gone after $\frac A\pi$. At this moment its three walls vanish, and the three outer walls meet in one new corner. So each neighbour has one wall less. *Each has moved one step down in the law:* one that had seven walls and was growing now keeps its area, and one with six begins to shrink.
:::

This is why foam becomes coarser and coarser. The vanishing of one cell takes walls from its neighbours, and those that are left with fewer than six begin to shrink, too. There are fewer and fewer cells, and those that are left are larger on average.

:::try two_walls
A cell can also have two walls, like a lens, or five. How long does each of them live, if it has the area $1$ and keeps its number of walls? Which number of walls below six gives the longest life?
+++ Ours
The time is $\frac{3}{\pi(6 - n)}$. For $n = 2$ it is $\frac3{4\pi} \approx 0.24$, and for $n = 5$ it is $\frac3\pi \approx 0.95$, the longest. For comparison: an island in the sea with this area lives for the time $\frac1{2\pi} \approx 0.16$. *Whoever has corners lives longer.*
:::

In space the question was open for a long time. There the number of neighbours is not enough. In 2007 Robert MacPherson and David Srolovitz [found the right law](https://www.nature.com/articles/nature05745) for grains in three and more dimensions.

:::found
The full turn of $360^\circ$ was the reason that every island dies at a fixed speed. A corner of $120^\circ$ takes a sixth of it on itself. Six corners take all of it. Then the turns of the walls add up to zero, and the area stays as it is, even if the walls still move.
:::

# Where it breaks
@ What does it need?

We have used three things again and again: the line has *no crossings*, it lies in a *plane*, and time runs *forwards*. Take away one after the other.

## With crossings

A line may cross itself, and the rule still makes sense at each place. Take a figure eight.

:::try eight
A smooth figure eight has two loops with the areas $A_1 > A_2$. At the crossing point the inner angle of each loop is $\varphi$. How fast do the two areas change? What can one say about the end?
+++ A hint
Walk around one loop from the crossing point back to it. At the crossing there is a corner.
+++ Another hint
What happens to $A_1 - A_2$?
+++ Ours
One loop is a closed line without crossings, with one corner of the inner angle $\varphi$, where one turns by $\pi - \varphi$. With this corner the full turn is $2\pi$, as for the cells. So for the smooth part $\int\kappa\,ds = 2\pi - (\pi - \varphi) = \pi + \varphi$. Both loops have the same angle, because it lies between the same two lines. So at each moment both areas fall with the same speed $\pi + \varphi$, and $A_1 - A_2$ does not change. (The angle $\varphi$ can change in time, unlike the $120^\circ$ of a foam. For example, let the two branches near the crossing be $y = \pm(x + x^3)$, closed smoothly into two unequal loops. A graph $y = f(x)$ moves with $f_t = \frac{f_{xx}}{1 + f_x^2}$. At $x = 0$ we have $f_{xx} = 0$, so the crossing rests at this moment, and the slope $f_x = 1$ changes with the speed $\frac{f_{xxx}}{1 + f_x^2} = \frac62 = 3$. So $\varphi = 2\arctan f_x$ grows with the speed $3$. Then the speed of the loss is not constant either.)

The speed is more than $\pi$. So the smooth motion with its one crossing ends before the time $\frac{A_2}\pi$, for otherwise the smaller loop would lose more than it has. As long as it lasts, the larger loop has an area greater than $A_1 - A_2 > 0$. *So the line does not shrink to a point.*
:::

:::piece loop
:::

What one sees here we do not prove: the small loop is pulled together at one place, there the curvature grows beyond all bounds while the rest of the line is still large, and a sharp tip is left. The second line has its small loop inside the large one. There the inner angles at the crossing are $\varphi$ for the inner loop and $2\pi - \varphi$ for the outer one. So at each moment the inner loop loses area with the speed $\pi + \varphi$ and the outer one with $3\pi - \varphi$, and the difference does not stay the same.

## On a globe

On a sphere a straight line is a great circle, and $\kappa$ says how fast a coast turns away from the great circle in its direction. The rule is the same. But walking around an area $A$ on a globe of radius $1$, one turns only by $2\pi - A$, by [the theorem of Gauss and Bonnet](A:geo.surfaces.gauss-bonnet). (A smooth closed line without crossings divides the globe into two parts, and each of them is a smooth disc. We take this from topology. The curvature of the globe is $1$, so its integral over the part is $A$.)

:::try globe
How does the area on one side of a coast change on the globe? What happens if the coast divides the globe into two parts of the same area?
+++ A hint
The whole globe has the area $4\pi$.
+++ Ours
$A' = -\int\kappa\,ds = -(2\pi - A) = A - 2\pi$. If $A = 2\pi$, half of the globe, then $A$ does not change. If $A$ is smaller, it falls, and faster and faster, and if it is larger, it grows: then the other side is the smaller one, and it is the island. *A coast that halves the globe halves it for ever.* So it can never shrink to a point.
:::

Where can it go? If it is not a great circle already, it gets shorter, and it must not vanish. Grayson proved in 1989 for every closed surface: a line without crossings either shrinks to a point or lives for ever. And he and Gage proved that one that lives for ever comes, again and again, as close as one likes to a closed way that is straight in the surface. On the globe these are the great circles. They asked whether the line decides for one of these ways. In [a preprint of August 2026](https://arxiv.org/abs/2608.04855) Shrey Aryan and Tang-Kai Lee answer: not always. They build a surface on which the line wanders for ever among a whole family of such ways.

## In space

A wire loop in space can move by the same rule, each place in the direction of its bend. It gets shorter, too. But two wires in space can run into each other. Take a level circle of radius $1$ around $(0, 0, 0)$ and an upright one of radius $1$ around $(1, 0, 0)$, in the plane of the first and the third axis. At first they have no common point. At the time $\frac38$ both have the radius $\frac12$, and they meet in $(\frac12, 0, 0)$. At two nearest places wires need not be parallel, and then one cannot compare their bends as we did. And what does the end look like? For a long time people supposed that a loop that never meets itself has a harmless end, as in the plane. On 18 December 2026 [Qi Sun posted a proof](https://arxiv.org/abs/2612.31052) that this is false. There are loops that never meet themselves and shrink to a point, and yet their bends grow faster than those of any round end would. One finds such loops for which the sum of all bends at the beginning is as close to $2\pi$ as one likes, so [hardly more than a closed way needs at all](A:geo.curves.fenchel).

And the skin of a body in space? There one adds the bends in two directions perpendicular to each other.

:::try dumbbell
A ball of radius $R$ shrinks with the speed $\frac1R + \frac1R$, and a cylinder of radius $r$ without ends with the speed $\frac1r + 0$. How long do both live? What do you expect of a dumbbell, two large balls that are joined by a long thin handle?
+++ Ours
For the ball $(R^2)' = -4$, so it lives for the time $\frac{R^2}4$. For the cylinder $(r^2)' = -2$, so it lives for the time $\frac{r^2}2$. If $\frac{r^2}2$ is much smaller than $\frac{R^2}4$, one expects that the handle is gone while the balls are still large. *Then the dumbbell tears into two.* (This is an expectation and no proof, as the handle has ends. Grayson proved in 1989 that such dumbbells exist.)
:::

So in space even a surface without crossings can tear before its end. In the plane a neck cannot tear, by the great theorem. One sees it at the neck, too: where its shores are straight, they have no speed at that moment, and where they bulge towards each other, they run apart. In space the neck is also bent around itself, and this bend grows without bound when it gets thin.

## Backwards

:::try past
A photograph shows an island that looks round. Can one compute from it what the island looked like some time ago? Take a circle of radius $1$ whose waves with $n = 10$ have the height $\varepsilon = 10^{-25}$. How high were they, by the calculation for small waves, when the radius was $2$?
+++ A hint
$\varepsilon = c\,R^{n^2 - 1}$.
+++ Ours
The factor is $2^{99} \approx 6.3 \cdot 10^{29}$. So the calculation gives a height of about $63\,000$, for an island of radius $2$. This is nonsense as a height, since the calculation holds only for small waves. But it shows the point: *backwards each error is multiplied by this factor.* An error far smaller than an atom in the picture is enough, and after a while the calculation says nothing about the earlier coast. So from a photograph, which is never exact, one cannot compute the past in this way. Forwards the rule makes such differences tiny.
:::

:::found
In the plane, for one line without crossings, forwards in time: there, and only there among our cases, every end is the same.
:::

# The last moment
@ What have you got in your hands?

:::try which_tool
An island lies in a rectangle that is $100$ units long and $2$ units wide, and it contains a disc of radius $\frac9{10}$. Between which times is its end, if it lives until its area is used up? Which of our instruments gives the better bounds?
+++ A hint
There are the area, the discs, and for each of them a lower and an upper bound.
+++ Ours
The disc inside is safe up to the time $\frac{0.81}2 = 0.405$. The area of the island is at least that of the disc, $0.81\pi$, and this gives the same time $\frac{0.81\pi}{2\pi} = 0.405$. The area is at most $200$, so the end comes at the latest at $\frac{200}{2\pi} = \frac{100}\pi < 31.84$. The smallest disc around the rectangle has the radius $\sqrt{2501}$ and gives only the time $1250.5$. So the end lies between $0.405$ and $31.84$. *For long narrow islands the area is the better clock.* For an island that nearly fills a disc the two clocks say almost the same.
:::

:::try fire
A meadow is on fire all around, and the fire eats its way inwards everywhere with the speed $1$, however the border is bent. How do $L$ and $A$ of the part that is not yet burnt change, and what happens to $L^2 - 4\pi A$? Does the meadow become rounder? (Take a time in which the border is one smooth closed line without crossings.)
+++ A hint
You know $L'$ for every speed $v$.
+++ Ours
With $v = 1$ we get $L' = -\int\kappa\,ds = -2\pi$ and $A' = -\int1\,ds = -L$. So $(L^2 - 4\pi A)' = -4\pi L + 4\pi L = 0$. *The surplus stays exactly as it is, while the meadow gets smaller.* So $\frac{L^2}A - 4\pi$ grows, if it is not $0$: compared with its size the meadow becomes less and less round. (The border of the fire is the inner lane of [the running track](R:dev.geo.curves.turn.outer-lane), and here you meet its $2\pi$ again.)
:::

:::try keeps_area
Change the rule so that the island keeps its area: each place moves inwards with the speed $\kappa - \frac{2\pi}L$. Show that the area really stays the same and that the length does not grow. Which islands rest under this rule?
+++ A hint
Both derivatives are integrals that you know.
+++ Ours
$A' = -\int\bigl(\kappa - \frac{2\pi}L\bigr)ds = -2\pi + 2\pi = 0$. And
$$L' = -\int\kappa\Bigl(\kappa - \frac{2\pi}L\Bigr)ds = -\int\kappa^2\,ds + \frac{4\pi^2}L \le 0$$
by Cauchy and Schwarz. An island rests if $\kappa = \frac{2\pi}L$ everywhere, so if it is a disc. *Now the rule lifts sand from the capes and spreads it along the whole coast.*
:::

:::try foam_rest
A foam on a closed sheet, as in a computer game, all of whose cells are discs, does not change at all any more. Show that all its walls are straight and all its cells have six walls. Must all cells have the same size?
+++ A hint
If nothing moves, what is $\kappa$?
+++ Another hint
For the last question: take a honeycomb and in it one row of cells that goes once around the sheet. Between the cells of this row there are only walls of one direction. What if all of them become longer?
+++ Ours
The speed of a wall is its curvature, so all walls are straight. Then the area of no cell changes, and by the law $n = 6$ for all.

The sizes may differ. All angles are $120^\circ$, so there are only three directions of walls. In a honeycomb whose rows go around the sheet a level row has only upright walls between its cells. Make all of them longer by the same amount. The angles stay, and only the cells of this row become larger. (The sheet becomes a little higher by this. If it is to keep its size, make the upright walls of another row shorter by the same amount.) *There are resting foams with cells of different sizes, but none in which one cell has five walls.*
:::

:::piece honey
:::

## Still open

**What does an old foam look like?** If one lets a computer follow a net of many thousand cells that began without order, it seems to come to the same mixture, up to its size: the same share of cells with five walls, with six, with seven, from very different beginnings. (A honeycomb, of course, stays what it is.) In their study of 2015 [Jeremy Mason and three others](https://arxiv.org/abs/1507.03379) say that this is commonly supposed. We have found no proof.

**Which loops in space have a harmless end?** The supposition that all loops without a crossing have one is false, if Qi Sun's proof of December 2026 stands. For loops with a convex shadow on some plane, where no two places of the loop have the same shadow, he had proved before, in [several](https://arxiv.org/abs/2410.08399) [papers](https://arxiv.org/abs/2510.14863), that they shrink to a point and become round. Where the border lies between these two is not known to us.

:::answer 3
You have two islands, a cape, a ring, a foam and a globe. **How does a shrinking coast come to its end?**
:::

:::ours
It comes to its end at a time that one can read from its area, and in a shape that comes as close to a disc as one likes, however it began. The time comes from a count: along the coast the direction turns by $360^\circ$, and this is what the area loses in each unit of time, at the capes more and in the bays less than nothing. The wish to be short gives the best shape. The square of the length falls at least as fast as $4\pi$ times the area, and since the area is used up at the end, the length has at the beginning at least what a circle needs. That the end is round needs more: $\frac{L^2}A$ has to go down to $4\pi$, too. On the way it may even grow for a while, if the island has bays.

For this the coast has to come through to the end, and here it is the plane that helps. The smallest distance of two coasts never falls, a cape retreats from its tip and does not tear, and on a nearly round island fine teeth get low faster than coarse ones. Take away the plane and a neck can tear. Allow a crossing and a small loop is strangled. Let three lines meet in corners, and the corners take over a part of the turning, so that a cell with more than six walls even grows.

That every island in the plane comes through was proved by Gage, Hamilton and Grayson. What we have proved is what one gets for it: the time, the best shape, and for symmetric convex islands that they become rounder all the way.
:::

:::found
A rule that looks only at one place at a time, and a full turn that no single place knows of: from these two come the hour of the end, the circle and the law of the foam.
:::
