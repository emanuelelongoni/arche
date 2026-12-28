title: Count the ways in
question: Can a thing be known by the maps into it?
design: arrows-first
needs: pairs and lists, polynomials, remainders; groups in one section of the second, third and seventh chapters
colour: #2f5d50
form: chapters

# A net in a box
@ What can be found out by counting?

In a box there is a net: some points, and lines that join some pairs of them. No point is joined to itself, and two points are joined by one line at most. You may not open the box. But you may hold another net against it, a small one that you know, and ask in how many ways it can be laid into the net in the box.

To *lay* a net $T$ into a net $G$ means to send each point of $T$ to a point of $G$, so that joined points go to joined points. Nothing else is asked. Different points may land on the same point, if they are not joined. We call this a *map* from $T$ to $G$, and write
$$[T \to G]$$
for the number of all maps. Nets have finitely many points, and at least one, unless we say otherwise.

:::piece hidden
:::

*The net in the box has four points, and it is one of the eleven that are drawn below.* Press a test and you are told the number of maps. When you know what is in the box, press it.

:::try begin
What do the single point and the single line tell you? And what does the hook, two lines that meet in a point?
+++ A hint
For the hook, first decide where the middle point goes.
+++ Ours
The point can go anywhere. So $[\text{point} \to G]$ is the number of points of $G$. The line can go to any line of $G$, in two directions, so its number is twice the number of lines.

For the hook choose a place $v$ for the middle point. If $v$ has $d$ neighbours, each of the two ends can go to any of these $d$, and both may go to the same. That gives $d^2$ maps. So $[\text{hook} \to G]$ is the sum of all $d_v^2$, where $d_v$ is the number of neighbours of $v$.
:::

The box has eleven possible contents, and each answer throws some of them out. So it is a game, and one can play it better or worse.

:::try once
Among the six tests there is one that decides at the first question, whichever of the eleven nets is in the box. Which one?
+++ A hint
It must give eleven different numbers. The point always gives $4$, and the triangle gives $0$ very often.
+++ Ours
The star with three rays. As for the hook, its number is the sum of all $d_v^3$. For the eleven nets with four points one gets
$$0,\ 2,\ 4,\ 10,\ 18,\ 24,\ 30,\ 32,\ 44,\ 70,\ 108,$$
and no number occurs twice. The hook gives $12$ for two different nets: for the triangle with a loose point beside it, $4 + 4 + 4 + 0$, and for the star itself, $9 + 1 + 1 + 1$. The cubes separate them, $24$ and $30$.
:::

## All stars

With larger nets one star will not do. But take them all, with $1, 2, 3, \dots$ rays. A star with $k$ rays gives the sum of all $d_v^k$, and a star without rays is a point.

:::try stars
Suppose that you know the number for every star. Show that you know how many points have $0$ neighbours, how many have $1$, how many have $2$, and so on.
+++ A hint
Suppose that two different lists of numbers $d_v$ gave the same sums for every $k$. Strike out what occurs in both.
+++ Another hint
Look at the largest number that is left, and let $k$ be very large.
+++ Ours
Let two nets have the same number for every star. Strike out of their two lists of $d_v$ whatever occurs in both, one for one. The sums of the $k$-th powers of what is left are still equal. Suppose that something is left, and let $D$ be the largest number that is left. It is left in one list only, let us say the first.

If $D \geq 1$, the first list has a sum of at least $D^k$. The second has only numbers up to $D - 1$, so its sum is at most $m\,(D-1)^k$, where $m$ is their number, and for large $k$ this is smaller than $D^k$. That is a contradiction. If $D = 0$, only zeros are left, all of them in the first list. Then the two nets do not have the same number of points, though the star without rays says that they have. So nothing is left.
:::

That is a lot of news from counting. Nobody has seen a single point of the net, and still one knows how many neighbours the points have. But it is not everything.

:::try blind
A ring of six points, and two separate triangles. Show that stars cannot tell them apart. Then show that no *tree* can, where a tree is a net that one gets from a point by adding, one after the other, a new point with one line to an old one.
+++ A hint
In both nets every point has two neighbours. Lay the tree in the order in which it was built.
+++ Ours
A star is a tree, so it is enough to look at trees. Lay the first point: there are $6$ places. Each new point hangs at one line from a point that has been laid already, and it can go to any of the two neighbours of that place. So for a tree with $e$ lines there are $6 \cdot 2^e$ maps, into the ring and into the two triangles alike.
:::

But the triangle itself sees the difference at once. Into the two triangles there are $12$ maps, and into the ring none. So it matters what one asks with. Some tests are blind to some differences, and one may fear that there are differences to which all tests are blind.

:::answer 0
A first answer, however rough. **Can a thing be known by the maps into it?** What would two nets be like that cannot be told apart by any test?
:::

# Points that fall together
@ Are all the numbers together enough?

We say that two nets are *the same* if the points of one can be matched with the points of the other, one to one, so that joined points correspond to joined points, and points that are not joined to points that are not joined. The names of the points and the places where we draw them do not count.

Now let $G$ and $H$ be nets such that $[T \to G] = [T \to H]$ for *every* net $T$. Somebody may have found this out with endless patience. We want to conclude that $G$ and $H$ are the same.

The difficulty is that maps are so careless. They let points fall together. If we could count only the maps that keep different points apart, the *faithful* ones, everything would be easy. Let us write $[T \hookrightarrow G]$ for the number of faithful maps.

:::try faithful
Suppose that there is a faithful map from $G$ to $H$, and that $G$ and $H$ have equally many points and equally many lines. Show that they are the same.
+++ Ours
The map sends different points to different points. As there are equally many, every point of $H$ is reached, exactly once. So it is a matching of the points. Different lines go to different lines. As there are equally many of these too, every line of $H$ comes from a line of $G$. So if two points are not joined in $G$, their partners are not joined in $H$.
:::

Equally many points and equally many lines, that is what the point and the line tell us. So all we need is one faithful map from $G$ to $H$.

## Sort the maps by what falls together

Take any map from $T$ to $G$, and put those points of $T$ into a group that land on the same point. Then forget $T$ and look at the groups. They are the points of a new net: join two groups if some point of one is joined to some point of the other. And from this smaller net the map goes on to $G$, now *faithfully*, because different groups land on different points.

:::piece groups
:::

*The test on the left is laid into the net on the right.* Press the points of the test to change their groups. Two joined points can never be in one group. For each grouping the piece tells how many faithful maps the smaller net has. Find all groupings, and look at the sum.

:::try split
Show that $[T \to G]$ is the sum of $[T/\theta \hookrightarrow G]$ over all groupings $\theta$ of the points of $T$ in which no two joined points are together. Here $T/\theta$ is the net of the groups.
+++ Ours
Each map from $T$ to $G$ makes one grouping $\theta$: two points are together if they land on the same point. Joined points land on joined points, and in $G$ no point is joined to itself. So joined points are never together. Sending each group to the place where its points land is a faithful map from $T/\theta$ to $G$: if two groups are joined, then some point of one is joined to some point of the other, and so the places are joined.

Conversely, a grouping $\theta$ and a faithful map from $T/\theta$ to $G$ give a map from $T$: send each point to the place of its group. The two ways are inverse to each other. So the maps from $T$ are counted by the sum, each of them once.
:::

One of these groupings is the one in which every point is alone. For it $T/\theta$ is $T$ itself. All other groupings have fewer points. So
$$[T \to G] = [T \hookrightarrow G] + \text{(faithful maps of smaller nets)} .$$

:::try unmix
Let $[T \to G] = [T \to H]$ for all $T$. Show that $[T \hookrightarrow G] = [T \hookrightarrow H]$ for all $T$.
+++ A hint
Begin with a net $T$ that has one point only. Then go on to larger ones.
+++ Ours
If $T$ has one point, every map is faithful, and there is nothing to show. Suppose that it is true for all nets with fewer points than $T$. In the formula
$$[T \hookrightarrow G] = [T \to G] - \sum_\theta\, [T/\theta \hookrightarrow G],$$
where the sum goes over the groupings that put at least two points together, everything on the right is the same for $H$ as for $G$. So the left side is too.
:::

And now comes the step for which all this was made. Among the tests there is one that nobody has mentioned. *Take $T = G$.*

:::try itself
Finish the proof.
+++ A hint
Can $[G \hookrightarrow G]$ be $0$?
+++ Ours
There is at least one faithful map from $G$ to $G$, the one that leaves every point where it is. So $[G \hookrightarrow H] = [G \hookrightarrow G] \geq 1$, and there is a faithful map from $G$ to $H$. By the tests with a point and with a line, $G$ and $H$ have equally many points and lines. So they are the same.
:::

:::law The numbers are enough (Lovász)
Let $G$ and $H$ be finite nets with $[T \to G] = [T \to H]$ for every finite net $T$. Then $G$ and $H$ are the same. It is enough to know this for the nets $T$ that have at most as many points as $G$.
:::

The second sentence is seen by reading the proof again: the largest test was $G$ itself. László Lovász found this in 1967. It says that a finite net is nothing more than the list of the numbers $[T \to G]$. If somebody has burnt the net and kept the list, nothing is lost.

## The same words for groups

Look at what was used. Maps can be put one after the other. Every map falls into two parts, first things are put together, and then the result is laid in faithfully. And everything is finite. That is true elsewhere.

:::try finitegroups
A map between groups is a homomorphism, $f(xy) = f(x)f(y)$. Let $G$ and $H$ be finite groups that receive equally many homomorphisms from every finite group. Show that they are isomorphic.
+++ A hint
What falls together under a homomorphism is decided by its kernel. So what takes the place of the groupings?
+++ Ours
A homomorphism from $T$ to $G$ with the kernel $N$ is the same thing as an injective homomorphism from $T/N$ to $G$. So $[T \to G] = \sum_N [T/N \hookrightarrow G]$, where $N$ runs through the normal subgroups of $T$. For $N = \{1\}$ this is $[T \hookrightarrow G]$, and the other groups $T/N$ are smaller. As before, the numbers of injective homomorphisms are equal for $G$ and $H$, by induction on the size of $T$.

So $[G \hookrightarrow H] = [G \hookrightarrow G] \geq 1$ and $[H \hookrightarrow G] = [H \hookrightarrow H] \geq 1$. So neither group is larger than the other, and an injective homomorphism from $G$ to $H$ is bijective.
:::

For nets one had to look at lines too, because a faithful map can match all points and still miss a line. For groups a bijective homomorphism is always an isomorphism.

# Multiply and cancel
@ What can one calculate with the numbers?

If a net is a list of numbers, then one can do with nets what one does with numbers. Here is a multiplication. The points of the *product* $G \times H$ are the pairs $(g, h)$ of a point of $G$ and a point of $H$. Two pairs $(g, h)$ and $(g', h')$ are joined if $g$ is joined to $g'$ *and* $h$ is joined to $h'$.

:::try pairs
Show that $[T \to G \times H] = [T \to G] \cdot [T \to H]$ for every $T$.
+++ Ours
A map from $T$ to $G \times H$ sends each point $t$ to a pair $(a(t), b(t))$. If $t$ and $t'$ are joined, the pairs must be joined, and by the definition this says that $a(t)$ is joined to $a(t')$ and $b(t)$ to $b(t')$. So it is the same as a map $a$ to $G$ together with a map $b$ to $H$, chosen independently.
:::

Lists of numbers are multiplied entry by entry. And here is something that one would not like to prove by looking at pictures.

:::try root
Two nets $A$ and $B$ have the property that $A \times A$ and $B \times B$ are the same. Show that $A$ and $B$ are the same.
+++ A hint
What is $[T \to A \times A]$?
+++ Ours
For every $T$ we have $[T \to A]^2 = [T \to A \times A] = [T \to B \times B] = [T \to B]^2$. The numbers $[T \to A]$ and $[T \to B]$ are not negative, so they are equal. By Lovász' law $A$ and $B$ are the same.
:::

Think of what this says without the numbers. Somebody matches the pairs of points of $A$ with the pairs of points of $B$, in a way that respects joining, and in this matching the two places of a pair may be mixed up completely. Out of it one gets a matching of $A$ with $B$. The proof does not tell how the matching of the points comes from the matching of the pairs. It only tells that there is one.

## May one cancel?

From $5a = 5b$ one concludes $a = b$. Let $G \times K$ and $H \times K$ be the same. Are $G$ and $H$ the same?

For finite *groups* this is a famous question with a short answer. The product of groups is made of pairs, multiplied place by place, and again $[T \to G \times K] = [T \to G]\,[T \to K]$.

:::try cancelgroups
Let $G$, $H$ and $K$ be finite groups, and let $G \times K$ and $H \times K$ be isomorphic. Show that $G$ and $H$ are isomorphic.
+++ A hint
One wants to divide by $[T \to K]$. When is this allowed?
+++ Ours
There is always a homomorphism from $T$ to $K$, the one that sends everything to the neutral element. So $[T \to K]$ is at least $1$, and one can divide $[T \to G]\,[T \to K] = [T \to H]\,[T \to K]$ by it. So $[T \to G] = [T \to H]$ for every finite group $T$, and the groups are isomorphic.
:::

If you know another way to prove this, compare the lengths. Usually one takes the groups apart into factors that cannot be taken apart any further, and shows that they are determined.

For nets the same proof needs a map from $T$ to $K$, for every $T$. And there is not always one.

:::piece product
:::

*On the left stands the product of a net with the single line. Its points are written in two rows.* Press a point, and everything that hangs together with it walks out into a ring. Compare the different nets.

:::try rings
Find two different nets whose products with the line are the same. Then say what the product of the line with a ring of $n$ points looks like, for each $n \geq 3$.
+++ A hint
Going along a line of the product, one always changes the row. What does one need to come back to the place where one started?
+++ Ours
The ring of six points and the two triangles: both products are two separate rings of six points.

In the product of the ring with the line every point has two neighbours. From $(0, \text{up})$ one goes to $(1, \text{down})$, $(2, \text{up})$ and so on. After $n$ steps one is again at $0$. If $n$ is even, one is also in the same row, and the ring is closed. So the product consists of two rings of $n$ points. If $n$ is odd, one is in the other row, and has to go round once more. So the product is one ring of $2n$ points.
:::

So nets cannot be cancelled in general. We know exactly where the proof breaks. A test $T$ that has no map to the line says $0 = 0$, and nothing about $G$ and $H$. These are the tests that contain a ring with an odd number of points. (Whoever lays a ring into the line goes to and fro, and comes home only after an even number of steps. If there is no odd ring, begin anywhere and lay the points by turns.)

:::try half
What does it say about $G$ and $H$ that their products with the line are the same?
+++ Ours
That $[T \to G] = [T \to H]$ for every net $T$ that can be laid into the line, so for every $T$ without odd rings. For such $T$ one can divide by $[T \to \text{line}]$, which is not $0$. And the converse is true too: if the numbers agree for these $T$, then $[T \to G \times \text{line}] = [T \to H \times \text{line}]$ for *all* $T$, because for the others both sides are $0$. By Lovász' law the two products are then the same.
:::

This is more than a failure. It turns a family of tests into a thing. To ask only with tests that have no odd ring is to look at $G$ through one pair of glasses, and what one sees is the net $G \times \text{line}$.

:::answer 1
**Can a thing be known by the maps into it?** For finite nets you have a proof. What did it need, and what does it say about a thing to have only some of the numbers?
:::

# Who gives the answer?
@ Which questions are asked by a net?

Up to now $G$ was in the box and we changed $T$. Let us turn this round. Take a *question* that one can ask about every net $T$, with a number as the answer. In how many ways can the points of $T$ be coloured red, green and blue, so that joined points have different colours?

Take a triangle, and call its points red, green and blue. A colouring sends each point of $T$ to a point of the triangle, and joined points to joined ones. So the number of colourings is $[T \to \text{triangle}]$. We say that the triangle *answers* the question.

Here it is useful to allow in $G$ that a point is joined to itself. We draw this as a small loop. Then two joined points of $T$ may both land there.

:::piece who
:::

*Build a net that answers the question.* Press two points one after the other to draw a line or to take it away. Press the same point twice for its loop. The table shows six tests, the numbers that are wanted, and the numbers that your net gives.

:::try answers
Find nets that answer the first five questions.
+++ A hint
What can happen at a single point of $T$? These are the points of your net. Which two things may happen at two joined points? These are the lines.
+++ Ours
- *Three colours.* The triangle, without loops.
- *No two joined.* Two points, "chosen" and "not chosen", with a line between them. Two joined points may both be not chosen, so "not chosen" has a loop. They may not both be chosen, so "chosen" has none.
- *No line leaves.* Two points, both with a loop, and no line between them.
- *Steps of one.* Four points in a row, $1, 2, 3, 4$, without loops.
- *Fire and ice.* Three points in a row, hot, warm and cold, all with loops.
:::

The rule is always the same. A net answers those questions in which every point of $T$ gets one of finitely many states, and in which there is a law only for two states that meet at a line. It is a world in which only neighbours speak to each other. The last of the five describes two gases that do not bear each other's company, with empty space as the middle state. Physicists count such states.

And the sixth question? There one also has to use all three colours.

:::try six
Show that no net answers the question "colour with three colours, and use each at least once".
+++ A hint
What does your net have to give for the single point?
+++ Ours
A single point cannot have all three colours. So the answer for the point is $0$, and a net that gives $0$ for the point has no points at all. Then it gives $0$ for every test. But the triangle can be coloured in $6$ ways with all three colours.
:::

Questions which are answered by a net obey laws, and one can read them off from the maps.

:::try laws
Let $Q(T)$ be a question that is answered by some net $G$. Write $S + T$ for the net in which $S$ and $T$ lie side by side, with no line between them. Show that
- $Q(S + T) = Q(S) \cdot Q(T)$, and
- $Q$ does not become larger when one adds a line between two points of $T$.

Use this to show that none of the following questions is answered by a net: into how many pieces does $T$ fall? How many trees can be drawn with lines of $T$, through all its points?
+++ Ours
A map from $S + T$ is a map from $S$ and a map from $T$, chosen independently. So the numbers are multiplied. If one adds a line to $T$, there is one more condition on the maps, so there are not more of them.

The number of pieces is $1$ for a point and $2$ for two points without a line, and $1 \cdot 1$ is not $2$. For the hook there is one tree through all points, the hook itself. If one adds the third line, one gets the triangle, which has three such trees. So the number grows when a line is added.
:::

:::try only
Can two different nets answer the same question? Loops are allowed, in $T$ too.
+++ A hint
Go through the proof of Lovász' law and see what loops change. Which test counts the loops?
+++ Ours
No, they are always the same. Suppose that $[T \to G] = [T \to H]$ for every $T$. Sort the maps again by what falls together. Now joined points may land on the same point, if it has a loop. So all groupings are allowed, and a group gets a loop if two points in it are joined, or if one of them had a loop. The rest is as before: the numbers of faithful maps agree, so there is one from $G$ to $H$.

It matches the points, because there are equally many. A point with a loop, taken as a test, gives the number of loops. A line gives twice the number of ordinary lines plus the number of loops. So $G$ and $H$ have equally many of both. Under a faithful map loops go to loops and lines to lines, different ones to different ones. So all of them are reached.
:::

So a question that is answered by a net *knows* the net. One may even forget that there is a net and keep the question. "In how many ways can one colour with three colours?" is a triangle, seen from outside. And if a question about all nets comes to us, we can ask whether somebody stands behind it, and there is at most one who can.

# How they fit together
@ What is left when the numbers are infinite?

Everything rested on counting, and counting rests on finite things. Let us take away this support. Nets may now have infinitely many points, but the tests are still finite.

:::try paths
Let $G$ consist of separate paths with $1, 2, 3, 4, \dots$ points, one of each length. Let $H$ consist of separate paths with $2, 3, 4, \dots$ points, one of each length. Show that for every finite test $T$ there are equally many maps into $G$ and into $H$, and that $G$ and $H$ are not the same.
+++ A hint
Which finite nets can be laid into a path at all?
+++ Ours
If $T$ has an odd ring, there is no map into $G$ and none into $H$, because one can walk along paths only to and fro. If $T$ has no odd ring, it can be laid into a single line, and so into each of the infinitely many paths with at least two points. So there are infinitely many maps. There are not more than can be numbered $1, 2, 3, \dots$, because the points of $G$ can be numbered, and so can all lists of finitely many of them. The same holds for $H$. So in both cases the maps can be matched one to one.

But $G$ has a point without neighbours, and $H$ has none.
:::

So the numbers are not enough any more. They say "infinitely many" and nothing else. Is there something else about the maps that we have not used?

Up to now each test stood alone. We counted the maps from the hook, and we counted the maps from the line, as if they had nothing to do with each other. But there is a line inside the hook, even two. If you lay the hook into $G$, then you have also laid the line into $G$. In general, let $x$ be a map from $T$ to $G$, and let $h$ be a map from $S$ to $T$. First $h$, then $x$: this is a map from $S$ to $G$, and we write $x \circ h$ for it.

Now suppose that somebody has a dictionary. For every net $T$ and every map $x$ from $T$ to $G$ the dictionary gives a map $\tau(x)$ from $T$ to $H$. We say that the dictionary *fits together* if always
$$\tau(x \circ h) = \tau(x) \circ h .$$
In words: it does not matter whether one looks at a part first and then translates, or translates first and then looks at the part.

:::piece oracle
:::

*Three dictionaries translate walks in the left net into walks in the right one.* Choose the walk $a, b, c$ by pressing points on the left. You see its translation as a whole. Then choose a part, and you see what the same dictionary says about this part alone.

:::try liars
Two of the three dictionaries do not fit together. Which ones? For the third, find out where it sends each point.
+++ A hint
One of the two is hard to catch. Try walks that turn round and come back, $a = c$.
+++ Ours
The first turns every walk round. The walk $1, 2, 3$ goes to $2, 1, 3$, but the point $1$ alone goes to $3$. (Walks that look the same from both ends do not show it.) The second looks honest nearly always. But when a walk goes to the point $1$ and straight back, it gives a wrong last point.

The third fits. It sends $1, 2, 3, 4$ to $3, 5, 4, 5$, and every walk goes where its points go.
:::

## One question is enough

If $f$ is a map from $G$ to $H$, one gets a dictionary that fits: translate $x$ by $f \circ x$. This is what the third dictionary does. Are there others?

:::try yoneda
Let $G$ and $H$ be any nets, finite or not, and let now all nets be allowed as tests, finite or not. Show that every dictionary that fits together comes from exactly one map $f$ from $G$ to $H$.
+++ A hint
You may ask the dictionary one single question. For which test $T$ and which map $x$ do you ask?
+++ Another hint
Take $T = G$, and for $x$ the map $1_G$ that leaves every point where it is. Write any map $x$ from $T$ to $G$ as $1_G \circ x$.
+++ Ours
Let $f = \tau(1_G)$. This is a map from $G$ to $H$. For any $T$ and any map $x$ from $T$ to $G$ we have $x = 1_G \circ x$, and since the dictionary fits together,
$$\tau(x) = \tau(1_G \circ x) = \tau(1_G) \circ x = f \circ x .$$
So the dictionary comes from $f$. And only from $f$: if it comes from $f'$, then $\tau(1_G) = f' \circ 1_G = f'$.
:::

:::law Ask the thing itself (Yoneda)
Let all nets be allowed as tests. For each test $T$ let a map $\tau(x)$ from $T$ to $H$ be given for every map $x$ from $T$ to $G$, such that $\tau(x \circ h) = \tau(x) \circ h$ whenever $h$ is a map into $T$. Then there is exactly one map $f$ from $G$ to $H$ with $\tau(x) = f \circ x$ for all $x$. If $\tau$ is for every $T$ a one-to-one matching, then $G$ and $H$ are the same.
:::

:::try inverse
Prove the last sentence.
+++ Ours
Turn the dictionary round: for a map $y$ from $T$ to $H$ let $\sigma(y)$ be the map $x$ with $\tau(x) = y$. It fits together too, because $\tau(\sigma(y) \circ h) = \tau(\sigma(y)) \circ h = y \circ h$, so $\sigma(y \circ h) = \sigma(y) \circ h$. So it comes from a map $g$ from $H$ to $G$. First $f$ and then $g$ translates every $x$ to itself, so also $1_G$, and that means $g \circ f = 1_G$. In the same way $f \circ g = 1_H$. So $f$ matches the points one to one, and both $f$ and $g$ respect the lines.
:::

Again the thing itself was the test that decided. When we counted, it came as $[G \hookrightarrow G] \geq 1$. Now it does not need to be finite, and nothing about points or lines was used. The proof speaks only of maps that can be put one after the other, and of $1_G$, which does nothing. So the law is true for groups, for spaces, for whatever has maps.

:::read R:dev.cat.maps.known-by-maps.ask-the-identity | Do all the maps into a thing together determine it?
The same law for groups, with a game about a hidden group of eight elements, and with places from which one sees too little.
:::

The thing itself is a very large test. Is there a cheaper way? For nets there is.

:::try two
Show that it is enough to ask with two tests, the point and the line. Precisely: let $\tau$ translate all maps from the point and from the line, and let it fit together with the two maps from the point into the line. Then it comes from exactly one map from $G$ to $H$.
+++ Ours
A map from the point to $G$ is a point $p$ of $G$. Its translation is a point of $H$, which we call $f(p)$. A map from the line to $G$ is a pair $(p, q)$ of joined points. Its translation is a pair of joined points of $H$. The two ends of the line are the two maps from the point into the line, and as the dictionary fits together, the first point of the new pair is $f(p)$ and the second is $f(q)$. So $f(p)$ and $f(q)$ are joined whenever $p$ and $q$ are. So $f$ is a map from $G$ to $H$, and it gives the dictionary. There is no choice for $f$, as it is what $\tau$ does with points.
:::

This is worth a comparison. The *numbers* for the point and the line say how many points and lines there are, and hardly anything else. For the numbers to be enough we needed every test up to the size of the net. But *the maps themselves, with the way they hang together*, need only these two. A net is its points, its lines, and which points are the ends of which line. All other tests are glued from points and lines, and what they see is glued too.

:::answer 2
**Can a thing be known by the maps into it?** There are now two ways to know: by numbers, and by maps that fit together. What does each of them need?
:::

# Points that are not there
@ What does an equation look like from elsewhere?

Two equations: $x = 0$ and $x^2 = 0$. Among the real numbers both have the one solution $0$. If an equation were nothing but its solutions, these would be the same. But a small test shows a difference. Calculate with remainders on division by $4$. There $2 \cdot 2 = 0$, so $x = 2$ is a solution of the second equation and not of the first.

Let us call a *world* any system of numbers in which one can add, subtract and multiply by the usual rules, with $0$ and $1$ and with $ab = ba$. Division is not demanded. The whole numbers are a world, and so are the real numbers, the remainders on division by $m$, and the polynomials. An equation with whole coefficients can be asked in every world. The worlds are our tests now, and the solutions in a world are what the test sees.

There is another world of which one does not think at once. Its numbers are $a + b\varepsilon$, with $\varepsilon^2 = 0$, though $\varepsilon$ is not $0$. So
$$(a + b\varepsilon)(c + d\varepsilon) = ac + (ad + bc)\,\varepsilon .$$

:::piece worlds
:::

*Choose two equations and a world, and compare the solutions.* The world consists of the remainders on division by $m$, with $\varepsilon$ or without.

:::try tell
For which of the five pairs do you find a world that tells the two apart? For the fourth pair remainders alone never do it. Why not, and why does $\varepsilon$?
+++ A hint
When does $2 = 0$ hold among the remainders on division by $m$?
+++ Ours
The first two pairs are told apart by $m = 4$, the third by $m = 5$, where $2^4 = 1$ and $2^2 \neq 1$.

In the fourth pair, $2 = 0$ holds only for $m = 1$ and $m = 2$. In all other worlds of remainders neither side has a solution. For $m = 1$ and $m = 2$ every number satisfies $x^2 = x$. So both sides have the same solutions. But with $m = 2$ and $\varepsilon$ we have $\varepsilon^2 = 0 \neq \varepsilon$.

The two equations of the last pair are the same: if one multiplies out $(x-1)(x+2)$, one gets $x^2 + x - 2$. No world can tell them apart.
:::

One gets the impression that worlds see everything that there is to see. Is it true?

## The world that an equation makes

Let $f$ be a polynomial in $x$ with whole coefficients. We are looking for the world that knows most about the equation $f = 0$. Think of $1_G$: the thing itself was the test that decided. So we want a world that is made from the equation.

Take all polynomials in $x$ with whole coefficients, and treat two of them as the same number if their difference is a multiple $f \cdot q$ of $f$, with $q$ also a polynomial with whole coefficients. One can add, subtract and multiply, and it does not matter which polynomial one has chosen: if $p$ is changed by a multiple of $f$, sums and products are changed by a multiple of $f$. So this is a world. Call it $W_f$.

:::try generic
Let $g$ be another polynomial with whole coefficients. Suppose that in every world each solution of $f = 0$ is also a solution of $g = 0$. Show that $g$ is a multiple of $f$.
+++ A hint
In the world $W_f$ there is a solution of $f = 0$ that one does not have to look for.
+++ Ours
In $W_f$ the number $x$ is a solution of the equation. For if one puts $x$ into $f$, one gets the polynomial $f$, and it is a multiple of $f$, so it counts as $0$ there. By the assumption $x$ is also a solution of $g = 0$ in this world. If one puts $x$ into $g$, one gets $g$. So $g$ counts as $0$, and that means that $g$ is a multiple of $f$.
:::

:::law An equation is its solutions, seen from everywhere
Let $f$ and $g$ be polynomials with whole coefficients, in one unknown or in several. If in every world all solutions of $f = 0$ are solutions of $g = 0$, then $g = f \cdot q$ with a polynomial $q$ with whole coefficients. If $f = 0$ and $g = 0$ have the same solutions in every world, then $g = f$ or $g = -f$.
:::

:::try sign
Prove the second sentence.
+++ Ours
We have $g = fq$ and $f = gr$, so $f = f\,qr$. If $f$ is the polynomial $0$, then $g = fq$ is $0$ too. Otherwise $f\,(1 - qr) = 0$, and a product of polynomials with whole coefficients is $0$ only if one of the factors is. So $qr = 1$. The degrees of $q$ and $r$ add up to $0$, so both are constants, whole numbers with the product $1$. So $q$ is $1$ or $-1$.
:::

In $W_f$ stands a solution about which nothing is known except that it is one. Every other solution is a picture of it. If $r$ solves the equation in some world, then one can translate all of $W_f$ into that world by putting $r$ for $x$, and multiples of $f$ become $0$. So a solution of $f = 0$ in a world is a map from $W_f$ to it.

If one looks from the complex numbers only, one sees less, and one can say exactly how much less.

:::try complex
Let $f$ be a polynomial in one unknown, not constant, and let every complex solution of $f = 0$ be a solution of $g = 0$. Show that some power of $g$ is a multiple of $f$, if complex coefficients are allowed in the factor. Give an example in which $g$ itself is not a multiple.
+++ Ours
Over the complex numbers $f = c\,(x - r_1)(x - r_2)\cdots(x - r_n)$, with $c \ne 0$, where the same $r_i$ may occur several times. Each $r_i$ is a solution of $g = 0$, so $x - r_i$ divides $g$. So the product of all $x - r_i$ divides $g^n$, and $g^n$ is a multiple of $f$. For $f = x^2$ and $g = x$ the square of $g$ is a multiple of $f$, but $g$ is not.
:::

The complex numbers miss how often a solution counts. The world with $\varepsilon$ is there to see this.

## What the small number sees

:::try circle
Look at the circle $x^2 + y^2 = 1$ from the world of the numbers $a + b\varepsilon$ with real $a$ and $b$. What are its solutions?
+++ A hint
Put in $x = a + u\varepsilon$ and $y = b + v\varepsilon$, and sort by $\varepsilon$.
+++ Ours
$(a + u\varepsilon)^2 + (b + v\varepsilon)^2 = a^2 + b^2 + 2(au + bv)\,\varepsilon$. So we need $a^2 + b^2 = 1$ and $au + bv = 0$. The first says that $(a, b)$ is a point of the circle. The second says that the arrow $(u, v)$ is perpendicular to the radius to this point. So a solution is a point of the circle *together with an arrow along the tangent there*.
:::

One point of view sees the points of the curve, another sees the points with a direction in them. The world with $\varepsilon$ stands to the real numbers a little like the line to the point: it sees two places that are so near to each other that ordinary numbers do not notice.

For one kind of question, finally, a single world is enough.

:::try identity
Somebody has verified an identity between polynomials with whole coefficients, such as
$$(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2,$$
for all whole numbers. Show that it holds in every world.
+++ A hint
Take the difference of the two sides. Show that a polynomial with whole coefficients that is $0$ at all whole numbers has only zeros as coefficients. Begin with one unknown.
+++ Ours
Let $p$ be the difference of the two sides. In one unknown a polynomial that is not zero has at most as many zeros as its degree says, so not all whole numbers. In several unknowns, sort by the powers of the last one, $p = p_0 + p_1z + \dots + p_kz^k$, where the $p_i$ contain the other unknowns. Put whole numbers for these. What remains is a polynomial in $z$ that is $0$ at all whole numbers, so all its coefficients are $0$. So each $p_i$ is $0$ at all whole numbers, and by induction on the number of unknowns $p_i$ has only zeros as coefficients.

So the two sides are the same polynomial. If one puts in the numbers of any world, the same thing comes out on both sides.
:::

And a single world can also be deceived. Among the remainders on division by a prime $p$ every number satisfies $x^p = x$. That is Fermat's theorem. From there the equation $x^p - x = 0$ looks like $0 = 0$. In the world of polynomials with such coefficients $x^p$ and $x$ are different. *Where one has to stand depends on what one wants to see.*

# From where must one look?
@ How few places are enough?

A list of all numbers $[T \to G]$ is endless, and even up to the size of $G$ it is very long. What does one see if one is lazy, and asks only with simple tests?

Trees were the simplest. We know that they do not tell the ring of six from two triangles. To understand what trees see, here is a quite different way to compare two nets. At first all points have the same colour. In each *round* every point looks at itself and its neighbours. Two points that have had the same colour keep the same colour only if among their neighbours each colour occurs equally often. Otherwise they get different new ones.

:::piece rounds
:::

*Two nets, coloured by the same rules.* Under them stands how often each colour occurs. Press two points of the same net to change a line. Can you build two different nets that the colours never tell apart?

:::try trees
Suppose that after every round the two nets have equally many points of each colour. Show that $[T \to G] = [T \to H]$ for every tree $T$.
+++ A hint
Hang up the tree at one of its points, the root. Count only the maps that send the root to a fixed point $v$. On what does their number depend?
+++ Another hint
Show: if no point of the tree is more than $k$ lines away from the root, this number depends only on the colour of $v$ after $k$ rounds.
+++ Ours
Let the tree $T$ have a root, and let every point be at most $k$ lines away from it. We show that the number $n_T(v)$ of maps that send the root to $v$ depends only on the colour of $v$ after $k$ rounds, also when $v$ is once in $G$ and once in $H$. For $k = 0$ the tree is a point, and the number is $1$.

Let $k \geq 1$. Take away the root. The tree falls into branches $T_1, \dots, T_m$, whose roots were joined to it, and in them no point is more than $k - 1$ lines away from the root. A map that sends the root to $v$ sends the root of each branch to some neighbour of $v$, and the branches are independent. So $n_T(v)$ is the product, over all branches, of the sums of $n_{T_i}(w)$ over the neighbours $w$ of $v$. By what was shown for $k - 1$, each term depends only on the colour of $w$ after $k - 1$ rounds. And how often each of these colours occurs among the neighbours of $v$ is known from the colour of $v$ after $k$ rounds.

Now add up over all $v$. As each colour occurs equally often in $G$ and in $H$, the sums are the same.
:::

So if the colours do not tell two nets apart, no tree does. The other direction is more surprising: whenever the colours find a difference, some tree finds one too. [Zdeněk Dvořák proved this](A:comb.graphs.trees-and-colours) in 2010, and Holger Dell, Martin Grohe and Gaurav Rattan found it again in 2018.

:::law Trees see what the colours see
Two nets receive equally many maps from every tree exactly if after every round they have equally many points of each colour.
:::

The numbers $n_T(v)$ are the material for the proof. Write such a number at every point of both nets. Two trees with roots can be glued together at their roots, and then the numbers are multiplied. Or one can hang a tree on a new root, and then each point gets the sum of the numbers at its neighbours.

:::try back
Let $[T \to G] = [T \to H]$ for every tree $T$. Show that after every round the two nets have equally many points of each colour.
+++ A hint
Allow sums of multiples of such numbers. Suppose that in this way one can write a $1$ at all points of one colour and a $0$ at all others. What do you know if you add up?
+++ Another hint
Go from one round to the next. If a $1$ stands at the points of the colour $c$ and a $0$ elsewhere, the sum over the neighbours says how many neighbours have the colour $c$.
+++ Ours
We write numbers at all points of both nets. Call them *made* if they are a sum of multiples of the numbers $n_T(v)$ of some trees with roots. If one multiplies made numbers point by point, one gets made numbers again, because of the gluing. If one replaces the number at each point by the sum of the numbers at its neighbours, they are again made, because of the new root. And a tree with one point makes a $1$ everywhere.

We show that for each colour after $k$ rounds one can make a $1$ at all points of this colour and a $0$ at all others. For $k = 0$ there is only one colour, and we need a $1$ everywhere. Suppose that it is done for the colours after $k$ rounds. Then one can also make, for each of these colours $c$, the numbers $N_c(v)$ that say how many neighbours of $v$ have the colour $c$. Two points that have different colours after $k + 1$ rounds had different colours before, or they differ in some $N_c$. So for any two of the new colours there are made numbers $f$ that have one value $a$ at all points of the first and another value $b$ at all points of the second. Then $\frac{f - b}{a - b}$ is $1$ on the first colour and $0$ on the second. Keep the first colour, do this for each other colour, and multiply. There is a $1$ at the points of the first colour and a $0$ at all others.

Now add up. The sum of the numbers $n_T(v)$ over all points of $G$ is $[T \to G]$, and it is the same for $H$. So for all made numbers the sum over $G$ is the sum over $H$. For the ones that we have just made, these sums say how many points of the colour there are.
:::


What if one asks with more tests, with all nets that can be drawn in the plane without crossings? There are infinitely many of them, much richer than trees. One might hope that they see everything.

They do not. Laura Mančinska and David Roberson [proved in 2019](https://arxiv.org/abs/1910.06958) that there are different nets which receive equally many maps from every net that can be drawn in the plane without crossings. They showed more. There is *no method at all*, no program, that decides for any two given nets whether they agree on all these tests. The reason comes from physics. Two players who cannot speak to each other want to convince a referee that two nets are the same, and if they share certain quantum states, they sometimes succeed though the nets are different. They succeed exactly if the nets agree on all tests in the plane.

It is a strange picture. With *all* tests the question "do $G$ and $H$ agree?" is easy to decide, at least in principle: try all matchings of the points. With *fewer* tests it becomes impossible.

## Where commuting is seen

Groups teach the same lesson in a small room. An element $x$ of a group with $x^3 = 1$ is the same thing as a homomorphism from the group of the three remainders $0, 1, 2$, which sends $1$ to $x$. So what a cyclic group sees in $G$ is how many elements satisfy $x^m = 1$. Does one know a finite group if one knows this for all $m$?

:::try cubes
Take all triples $(a, b, c)$ of remainders on division by $3$. There are $27$. Add them place by place: this is one group. For the other, use the rule
$$(a, b, c)\,(a', b', c') = (a + a',\; b + b',\; c + c' + ab') .$$
Show that every element satisfies $x^3 = 1$, in both groups. Then find a test that tells the groups apart.
+++ A hint
For the test, take two elements that commute. From which group do pairs of commuting elements with $x^3 = y^3 = 1$ come?
+++ Ours
The second rule does give a group. If one multiplies three triples, one gets $c + c' + c'' + ab' + ab'' + a'b''$ in the last place, whichever two one takes first. The triple $(0,0,0)$ is neutral, and $(-a, -b, -c + ab)$ is the inverse of $(a, b, c)$.

In the first group $3x = 0$. In the second $x^2 = (2a, 2b, 2c + ab)$, and $x^3 = x^2x = (3a, 3b, 3c + ab + 2ab) = (0, 0, 0)$. So all cyclic groups see the same in both: $27$ maps if $3$ divides $m$, and one otherwise.

Now take the group of pairs of remainders on division by $3$. A homomorphism from it is a pair of elements $x, y$ that commute, with $x^3 = y^3 = 1$. In the first group all pairs commute, and there are $27 \cdot 27 = 729$. In the second $(a, b, c)$ and $(a', b', c')$ commute exactly if $ab' = a'b$. Of the $81$ choices of $a, b, a', b'$ this holds for $33$: if $a = b = 0$, all $9$ pairs $(a', b')$ will do, and for each of the other $8$ pairs there are $3$. With the $9$ choices of $c$ and $c'$ there are $297$ maps.
:::

One element at a time, one sees nothing of the multiplication. It takes two elements to disagree about the order.

# Your turn
@ Which test has to be asked?

In each of these problems it helps to ask what is the same for every $T$, or to choose one $T$ well.

## Four problems

:::try tails
**The same neighbour.** Let $G + K$ and $H + K$ be the same, where the sign $+$ puts two finite nets side by side, without lines between them. Show that $G$ and $H$ are the same.
+++ A hint
Take first a test $T$ that hangs together, so that it does not fall into separate pieces. Where can it land in $G + K$?
+++ Ours
A test $T$ that hangs together lands entirely in $G$ or entirely in $K$. So $[T \to G + K] = [T \to G] + [T \to K]$, and the same with $H$. Subtract $[T \to K]$. So $[T \to G] = [T \to H]$ for all tests that hang together.

Any other test consists of pieces that hang together, and the number of its maps is the product of the numbers for the pieces. So $[T \to G] = [T \to H]$ for every $T$, and by Lovász' law $G$ and $H$ are the same. (One can also compare the pieces directly: each kind of piece occurs equally often. Here the counting does it.)
:::

:::try cards
**One point missing.** From a net $G$ with $n$ points somebody makes $n$ cards. For each point there is one, on which the net is drawn without this point and without its lines. The points on the cards have no names. Show that from the cards one can find out, for every net $T$ with fewer than $n$ points, the number of faithful maps from $T$ to $G$. How does one find the number of lines of $G$, if $n \geq 3$?
+++ A hint
Lay $T$ faithfully into $G$. On how many of the cards can this still be seen?
+++ Ours
Let $T$ have $t < n$ points. A faithful map from $T$ to $G$ uses $t$ points of $G$. It is still there on the card without $v$ exactly if $v$ is not among them, and that is so for $n - t$ points $v$. So if one adds up the numbers of faithful maps from $T$ to all the cards, each map is counted $n - t$ times:
$$\sum_v\, [T \hookrightarrow G - v] = (n - t)\,[T \hookrightarrow G] .$$
As $n - t$ is not $0$, one can divide by it. The sum can be taken from the cards, since names do not matter for it.

With the line as the test, $t = 2$, one gets twice the number of lines. So add up the numbers of lines on all the cards and divide by $n - 2$.
:::

:::try clocks
**Clocks.** Three clocks have $4$, $6$ and $10$ hours. A state consists of the position of the three hands, and one adds two states clock by clock. Three other clocks have $2$, $2$ and $60$ hours. Is there a matching between the states of the first three and the states of the second three that respects adding? And when is there one, for any two lists of clocks?
+++ A hint
Use one clock with $m$ hours as a test. A homomorphism from it to a clock with $n$ hours is decided by where the hour $1$ goes. How many places are allowed?
+++ Another hint
There are $\gcd(m, n)$ of them. Compare the numbers for $m = p^k$ and $m = p^{k-1}$, where $p$ is a prime.
+++ Ours
The hour $1$ must go to an $x$ with $mx = 0$ on the clock with $n$ hours, and there are $\gcd(m, n)$ such $x$. For a list of clocks with $n_1, \dots, n_r$ hours one gets the product of the $\gcd(m, n_i)$. Divide the product for $m = p^k$ by the one for $m = p^{k-1}$. The factor for $n_i$ is $p$ if $p^k$ divides $n_i$, and otherwise $1$. So the tests know, for each prime power $p^k$ with $k \geq 1$, *how many of the $n_i$ are divisible by it*.

If there is a matching that respects adding, these numbers must agree. If they agree, there is one. For a clock with $n$ hours can be replaced by one clock for each prime power that divides $n$ exactly: this is the Chinese remainder theorem. And how often each prime power occurs in this way can be calculated from the numbers.

In the example: $2$ divides all three numbers in both lists, $4$ divides one in each, $3$ one and $5$ one in each. No other prime power divides any of them. So there is a matching. For $4, 4$ and $2, 8$ there is none, since $4$ divides two numbers and one.
:::

:::try mirror
**From the other side.** Let $G$ and $H$ be finite nets with $[G \to K] = [H \to K]$ for every finite net $K$. Now the maps go *out* of $G$ and $H$. Show that $G$ and $H$ are the same.
+++ A hint
A map from $G$ to $K$ covers some points of $K$ and some of its lines. Sort the maps by what they cover.
+++ Another hint
Say that a map *covers* $K$ if every point and every line of $K$ is hit. Each map from $G$ to $K$ covers exactly one net that is made of some points and some lines of $K$. Go on by induction.
+++ Ours
Let $c(G, K)$ be the number of maps from $G$ that cover $K$. Each map from $G$ to $K$ covers exactly one net $K'$ that consists of some of the points of $K$ and some of the lines between them. So $[G \to K]$ is the sum of $c(G, K')$ over all these $K'$. One of them is $K$ itself, and the others have fewer points or fewer lines. So by induction on the number of points and lines of $K$ together one gets $c(G, K) = c(H, K)$ for every $K$.

The map that does nothing covers $G$, so $c(H, G) = c(G, G) \geq 1$. In the same way $c(G, H) = c(H, H) \geq 1$. So there is a map from $H$ that covers $G$, and one from $G$ that covers $H$. So neither net has more points than the other, nor more lines. A map from $G$ that covers $H$ then hits every point once and every line once. So it is a matching of the points that respects joining and not joining.
:::

## Still open

**Cards.** We could count every net with fewer than $n$ points in $G$ from the cards. Is $G$ itself determined by them, if $n \geq 3$? Paul Kelly and Stanisław Ulam expected that it is, and this is still called the *reconstruction conjecture*. It has been proved for many families of nets, for trees by Kelly himself in 1957. In general nobody knows. For $n = 2$ it is false: a line and two separate points have the same two cards.

**Is it the same net?** How long does it take to find out whether two nets with $n$ points are the same? The rounds of colours are quick and settle most cases, but not all. In 2015 László Babai found a method that always works and is much quicker than all that were known before. The bound for its time grows only a little faster than fixed powers of $n$ do. Whether there is a method for which some fixed power is enough, is not known.

:::answer 3
**Can a thing be known by the maps into it?** Answer for the last time. Say what one has to know about the maps, from where one has to look, and where it fails.
:::

:::ours
**Our answer.** Yes, if one knows enough of them, and there are two ways.

One can *count*. For finite nets, and for finite groups, the numbers $[T \to G]$ for all $T$ determine $G$. One sorts the maps by what falls together, gets the numbers of faithful maps, and then takes $G$ itself as the test. With the numbers one can calculate: a net is known by its square, finite groups can be cancelled, a net side by side with another can be cancelled too. But a $0$ says nothing. So the line cannot be cancelled in products, and for infinite nets the numbers are worthless.

Or one can keep the maps themselves, *with the way they hang together*. Then nothing needs to be finite. A translation of all maps into $G$ into maps into $H$ that respects parts comes from exactly one map, and one finds it by asking about $1_G$, the map that does nothing. The same thought says that an equation with whole coefficients is, up to its sign, nothing but its solutions, if one looks for them in all worlds, because one of these worlds is made from the equation.

*From where one looks* decides what one sees. If the maps come with the way they hang together, a point and a line are enough for nets. If one has only numbers, trees see as much as the rounds of colours, tests in the plane are not enough either, and one element at a time shows nothing of the order in a group. The test that is always enough is the thing itself. All the others are cheaper ways to come near to it.
:::
