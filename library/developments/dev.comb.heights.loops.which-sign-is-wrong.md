---
id: dev.comb.heights.loops.which-sign-is-wrong
title: When do differences come from heights?
status: draft
commission: the reading "when-differences-come-from-heights" of the inquiry "graph-means" in docs/proposals/levels, asked for in issue 1582
checks: dev.comb.heights.loops.which-sign-is-wrong/checks/
mathematics: dev.comb.heights.loops.which-sign-is-wrong/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Four flights of stairs run around a square tower, from corner to corner. On each flight hangs a sign that says how much higher the next corner is. All four signs say the same: *4 steps up*. So whoever walks around the tower once has climbed $16$ steps, and stands [where the walk began][^tower].

[^tower]: ![tower]
  The tower from above. Each arrow points up the stairs.

At least one sign is wrong. Which one?

Look at a corner, with the two flights that meet there. A mason could build it: three landings at the heights $0$, $4$ and $8$. Look at the next corner. It is just as good. After four corners you have seen the whole tower, and nowhere did you find a mistake.

:::write guess line
Suppose that you may correct only one of the four signs. Which one do you choose, and what do you write on it?
:::

## A mistake without a place

You can choose any of them. Write *12 steps down* on it, and everything fits, since $4 + 4 + 4 - 12 = 0$. Or change all four signs to $0$. Or change two, or three. Only one thing is fixed: your corrections must add up to $-16$. So the mistake is real, and it has a size. But it has no place. It belongs to the whole way around.

Is this always so? Here is a second walk. Four villages lie on a round road, $A$, $B$, $C$ and $D$. In the middle stands a hut $M$, with a path to each village. Again there is [a sign on each way][^villages], but this time we know that exactly one of the signs is wrong.

[^villages]: ![villages]
  Eight signs. Each number says how much one climbs in the direction of the arrow. Against the arrow one climbs the opposite.

:::pause
Find the wrong sign, and correct it. *Hint:* walk around each of the four triangles, always in the same sense, and add up what the signs say.
+++
$$\begin{aligned} ABMA &: \quad 3 + 1 - 4 = 0 \\ BCMB &: \quad 2 - 1 - 1 = 0 \\ CDMC &: \quad {-3} + 7 + 1 = 5 \\ DAMD &: \quad {-2} + 4 - 7 = -5 \end{aligned}$$

If only one sign is wrong, it lies on each of the two bad triangles. They share only the path between $D$ and $M$. Its sign says $7$, which is $5$ too much. It should say $2$.
:::

So this mistake did have a place, because the round trips overlap. One round trip can only say *that* something is wrong. Several can say *where*, if one knows that there is only one mistake.

::drills signs

::live comb-heights/tower

Two questions remain. Do round trips find every contradiction? And how many of them must one test?

## Climb, and note the height

Draw places as the points of a graph, and ways as its edges. The signs may carry numbers, or money, or hours. All that we shall do is add and subtract. So let the values lie in any abelian group $A$. Read "number" if you like.

:::atom comb.heights.differences | Differences and heights
Let $G$ be a graph and $A$ an abelian group. *Differences* on $G$ give each step from a vertex $x$ to a neighbour $y$ a value $d(x, y)$ in $A$, with $d(y, x) = -d(x, y)$. The *sum* along a walk is the sum of the values of its steps.

*Heights* are a function $h$ from the vertices to $A$. The differences $d$ *come from heights* if there is such an $h$ with $d(x, y) = h(y) - h(x)$ for all neighbours $x$, $y$.
:::

Suppose that there are heights. Then the sum along a walk from $x$ to $y$ is $h(y) - h(x)$, since everything between cancels. If the walk is [closed][^words], a *round trip*, the sum is $0$. Whoever comes home has gone down as much as up.

[^words]: A [walk](/read/dev.comb.graphs.connected.every-point) goes from neighbour to neighbour, and it is *closed* if it ends where it began. A *cycle* is a closed walk of at least three steps that meets no vertex twice, except that it returns to its beginning.

Now suppose that every closed walk has the sum $0$. How do we find the heights? We climb. Choose a place $o$ and give it the height $0$. (If the graph has several pieces, do this in each of them.) Walk from there to $x$, add up the signs on the way, and let the sum be the height of $x$.

But somebody else may come to $x$ [on another way][^two-ways]. Would they find another height? Go there on your way, and come back on theirs. This is a closed walk, so your sum minus theirs is $0$. *The height does not depend on the way.* And if $y$ is a neighbour of $x$, one can go to $x$ first and then take one more step. So $h(y) = h(x) + d(x, y)$, as it should be.

[^two-ways]: ![two-ways]
  Two ways from $o$ to $x$. One of them, followed by the other one backwards, is a round trip.

There are infinitely many closed walks as soon as there is one edge. Fortunately most of them are made of shorter ones. If a closed walk visits a place twice, not counting the return at the end, cut it there. One piece is a round trip from this place back to it, and the rest is a round trip too. So if a closed walk has a bad sum, one of the two pieces has a bad sum. Go on cutting, and in the end a cycle remains with a bad sum.

:::pause
Go on cutting until nothing can be cut. Could something remain that is not a cycle?
+++
Yes, a step to a neighbour and straight back. This is a closed walk of two steps that visits no place twice on the way. But its sum is $d(x, y) + d(y, x) = 0$, so it is never the bad piece.
:::

:::atom comb.heights.loops | Only a round trip can object
Let $d$ be differences on a graph $G$ with values in an abelian group. The following statements are equivalent.

**(Heights.)** $d$ comes from heights.

**(Closed walks.)** The sum along every closed walk is $0$.

**(Cycles.)** The sum along every cycle is $0$.

**(Ways.)** Two walks with the same beginning and the same end always have the same sum.

If they hold and $G$ is connected, then one may choose the height of one vertex, and all other heights are determined.
:::

Two steps are still missing. If any two ways have the same sum, compare a closed walk with the walk that does not move at all: its sum is $0$. And if the height of $o$ is known, the height of $x$ is $h(o)$ plus the sum along any walk from $o$ to $x$.

:::note
*Mountain huts.* If you have thought about signs between huts, as in [notes that must fit together](/read/dev.comb.graphs.trees.hold-together), you have met half of this before. New here is that the cycles are enough.
:::

So heights have [no natural zero](/read/dev.grp.actions.torsor.points-without-origin). If all heights are raised by the same amount, no sign changes.

:::recall guess
Which corrections of the tower would you allow now, if you may change as many signs as you like?
:::

:::pause no
Suppose that at *each* place the differences fit: there are heights for this place and its neighbours that agree with all signs between them. Do the differences then come from heights?
+++
No, and the tower shows it. At each corner there are heights that fit, such as $0$, $4$, $8$. But they are fixed only up to a constant. Raise or lower the heights at the second corner until they agree with those at the first on the flight between them. Do the same at the third, and at the fourth. When you come back to the first corner, the heights are $16$ too high. *Each piece is right, and any two neighbours can be made to agree. The way around cannot.*
:::

::drills follows

## How many round trips must one test?

With the four villages, four triangles were enough to find one mistake. Are four sums of $0$ also enough to be sure that all signs fit? And could one do with three?

Begin where nothing can go wrong. A [tree][^tree] has no cycle, so on a tree all differences come from heights. Now take any connected graph, and choose a spanning tree in it. Its signs already determine all heights, once one height is chosen. Every other edge [makes one claim][^spanning] about heights that are known, and the claim is right or wrong. To test it, go along this edge and return through the tree.

[^tree]: A *tree* is a connected graph without cycles. Every connected graph has a [spanning tree](/read/dev.comb.graphs.trees.hold-together), a tree that contains all its vertices. With $n$ vertices it has $n - 1$ edges.

[^spanning]: ![spanning]
  The thick lines are a spanning tree. Each thin edge closes one round trip through the tree.

If the graph has $n$ vertices and $m$ edges, the tree has $n - 1$ of them, and $m - n + 1$ are left. So this is the number of tests. For the villages and the hut it is $8 - 5 + 1 = 4$.

:::atom comb.heights.tree | One test for each edge outside a tree
Let $G$ be a connected graph with $n \ge 1$ vertices and $m$ edges. Choose a spanning tree. For each of the $r = m - n + 1$ other edges take the closed walk along this edge and back through the tree. Let $A$ be an abelian group.

**(Enough.)** Differences with values in $A$ come from heights exactly if their sums along these $r$ closed walks are $0$.

**(Free.)** These $r$ sums can be any elements of $A$. If $d$ and $d'$ have the same $r$ sums, then $d - d'$ comes from heights.

**(No fewer.)** Let $A$ have more than one element. Whichever closed walks one chooses, if they are fewer than $r$, then some differences have the sum $0$ along all of them and still do not come from heights.
:::

The first two parts become clear when one *makes the tree flat*. Take the heights that the tree determines, and subtract their differences from all signs. This changes no sum along a closed walk. Now every sign on the tree says $0$, and each closed walk of our list reads off a single sign, the one on its own edge. These signs can be anything, and they are all that is left.

And why can nobody be more clever, with fewer but longer walks? Look again at signs that are $0$ on the tree and have the values $c_1, \dots, c_r$ on the other edges. Along any closed walk the sum is $N_1c_1 + \cdots + N_rc_r$, where $N_i$ says how often the walk takes the $i$-th edge forwards, minus how often it takes it backwards. So each test is one linear equation for $c_1, \dots, c_r$ in which the right side is $0$. For real numbers one knows what follows: [with fewer equations than unknowns there is a solution that is not zero](/atom/lin.exchange.steinitz.proof-by-equations). The signs that it gives pass all the tests. They do not come from heights, because some $c_i$ is not $0$, and this is the sum of a round trip. For another group $A$ one solves the equations first [with rational numbers, or with remainders modulo a prime number][^other-groups].

[^other-groups]: Choose $a \ne 0$ in $A$. If $za \ne 0$ for every integer $z \ne 0$, solve the equations with integers $z_i$ that are not all $0$, and let $c_i = z_ia$. Otherwise some multiple $b$ of $a$ has a prime number $p$ as its order. Then find integers $z_i$, not all divisible by $p$, that solve the equations modulo $p$, and let $c_i = z_ib$. The [proof](/atom/comb.heights.tree) has the details.

:::note
*The same thing as equations.* To look for heights is to solve one linear equation for each edge. That [only a contradiction](/read/dev.lin.systems.obstruction.no-solution) can prevent a solution holds for all linear equations with real numbers. A contradiction is a combination of the equations that says $0 = 1$. Here one need not look at all combinations. If there is a contradiction, the equations along some cycle already add up to $0 = s$ with $s \ne 0$. Divide by $s$, and this says $0 = 1$.
:::

::drills tests

## A yard with a missing stone

The stairs run around an empty yard. What if the yard were paved, with a sign on every edge? Let a rectangular yard be covered with square stones, and let there be a sign on every edge between two corners of stones. Suppose that the sum around each single stone is $0$.

Then the sum around the whole yard is $0$ as well. For go around all stones, one after another, always counterclockwise. [An edge between two stones][^cancel] is taken twice, once in each direction, and cancels. What remains is the border of the yard.

[^cancel]: ![cancel]
  Six small round trips. Inside, everything cancels.

In fact everything fits then: there are heights for all corners of stones. Give the lower left corner the height $0$, walk along the lowest row, and from there straight up. This gives every corner a height, and all signs in the lowest row and on the vertical edges agree with it. The horizontal edges further up follow stone by stone. If three edges of a stone agree with the heights, so does the fourth, because the sum around the stone is $0$.

Now take one stone away, and leave its edges and their signs. How much can go wrong?

:::atom comb.heights.paving | One stone missing
Let a rectangle be divided into squares by a grid, and let $d$ be differences on the graph of its corners and edges.

**(Paved.)** If the sum around every square is $0$, then $d$ comes from heights.

**(One stone missing.)** Let the sum be $0$ around every square but one, and $s$ around this one, counterclockwise. Then every closed walk has the sum $w \cdot s$ with an integer $w$. So $d$ comes from heights exactly if $s = 0$. Every $s$ can occur.

**(The number $w$.)** Draw a line from the middle of the missing square to the right, out of the yard. Then $w$ says how often the walk crosses this line upwards, minus how often it crosses it downwards.
:::

The second part has one idea. Let everybody who crosses the line upwards climb $s$, and descend $s$ if they cross it downwards. [Nobody climbs anywhere else.][^line] These are differences too. Around the missing square their sum is $s$, because one crosses the line once. Around another square that the line meets, one crosses it once upwards and once downwards, so the sum is $0$. So our differences and these have the same sum around every square. Subtract them, and all sums are $0$. By the first part the rest comes from heights, so it adds nothing along a closed walk. Along such a walk our differences have the same sum as those of the line, and that is $w \cdot s$. *After one has subtracted what comes from heights, all that was wrong stands on this line.*

::live comb-heights/yard

[^line]: ![line]
  The shaded square is missing. An arrow is a step up by $s$, and all other edges are level.

And the line could have been another one, straight or not, from the hole to the border, as long as it passes through no corner of a stone. (Then one counts how often a walk crosses it from its right side to its left, as seen from the hole.) It only has to be somewhere.

:::note
*Where the day begins.* Try to put $24$ clocks that also show the date around the equator, each one hour ahead of its neighbour to the west. After one round eastwards one is a whole day ahead of oneself. The date line is where one puts this day. It could run elsewhere, but it cannot be left out.
:::

Take only the differences whose sum is $0$ around each stone that is there. What are they, if one does not count what comes from heights? With all stones in place, nothing. With one stone missing, one element of $A$. So *this hole can be found by adding along edges*, without ever seeing it. Topology does the same with spaces that nobody can draw. There, too, the sum has to be $0$ around every small piece that is filled in. What is left, when one does not count what comes from heights, is called the *first cohomology*.

::drills yard

## Two camps

The heights need not be numbers that one climbs. Take the group with only two elements, $0$ and $1$, in which $1 + 1 = 0$. Then heights divide the places into two camps. A sign $0$ says "the same camp", and a sign $1$ says "the other camp".

Let every sign be $1$. Then we ask for two camps such that neighbours are always in different ones. This is a colouring with two colours. The sum along a cycle is its length, counted modulo $2$. So our theorem says: *two colours are enough exactly if no cycle has an odd length.* You may know this [from five committees](/read/dev.comb.graphs.colouring.how-few-colours) in a ring, of which each shares a member with the next. They cannot meet in two hours. Along the ring all goes well, and once around it does not close. It is not only like the tower. It is the same theorem, with another group.

::drills camps

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find a function when its differences are given, walk and add. The only thing to fear is that two ways disagree.
- Two ways that disagree make a round trip with a sum that is not zero. So test round trips.
- For each edge outside a spanning tree test one round trip: along this edge, and back through the tree. That is enough, and fewer are not.
- To compare two solutions, or two problems, subtract. Make as much as possible zero, and look at what is left.
- If everything is right near by and wrong as a whole, do not look for the place of the mistake. Look for the hole.
:::

:::write whole-proof proof | Only a round trip can object
Let $d$ be differences on a connected graph, with values in an abelian group. Suppose that the sum along every *cycle* is $0$. Prove, without looking back, that $d$ comes from heights.
+++ hint
First show that every closed walk has the sum $0$. Suppose not, and take a shortest one that is bad.
+++ hint
Which lengths can it have? If it is not a cycle, where can you cut it?
+++ hint
Now choose a vertex $o$, and let $h(x)$ be the sum along a walk from $o$ to $x$.
+++
*Closed walks.* Suppose that some closed walk has a sum that is not $0$, and take a shortest one, $v_0, v_1, \dots, v_k = v_0$. Its length is not $0$, since then the sum would be $0$. It is not $1$, since no vertex is its own neighbour. It is not $2$, since $d(v_0, v_1) + d(v_1, v_0) = 0$. So $k \ge 3$. By assumption the walk is not a cycle. So $v_i = v_j$ for some $1 \le i < j \le k$. Cut out the piece from $v_i$ to $v_j$. This piece is a closed walk, and what remains is one too. Both are shorter than the whole, so both have the sum $0$. But then the whole has the sum $0$, a contradiction.

*Heights.* If the graph has no vertex, there is nothing to show. Otherwise choose a vertex $o$. For each vertex $x$ let $h(x)$ be the sum along a walk from $o$ to $x$. There is such a walk, because the graph is connected. The sum does not depend on the walk: if two walks from $o$ to $x$ have the sums $s$ and $t$, then the first one followed by the second one backwards is a closed walk with the sum $s - t$. So $s = t$.

Let $y$ be a neighbour of $x$. A walk from $o$ to $x$, continued by the step to $y$, leads from $o$ to $y$. So $h(y) = h(x) + d(x, y)$.
:::

## Problems

In the first problem the heights are prices, and one multiplies instead of adding. In the second they are camps. In the third the yard is closed to a box, and something new happens.

::problem x.comb.heights.rates

::problem x.comb.heights.camps

::problem x.comb.heights.cube
