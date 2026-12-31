---
id: dev.top.finite.plane-colouring.seven-points
title: If any finitely many wishes can be granted, can all?
status: draft
commission: the reading "can-all-wishes-be-granted" of the inquiry "compact" in docs/proposals/levels
mathematics: dev.top.finite.plane-colouring.seven-points/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Colour the points of the plane, all of them, so that two points at distance exactly $1$ never have the same colour. How many colours does one need?

Three are not enough, and one can see this on only seven points. In the drawing two points are joined if their distance is $1$. Try to colour them.

::live top-compact/seven-points

Nobody knows how many colours the plane needs. In 2018 [Aubrey de Grey found $1581$ points][^history] that cannot be coloured with four colours. So four are not enough for the plane either.

[^history]: The problem goes back to Edward Nelson in 1950. Seven colours are enough, with a pattern of hexagons. In autumn 2026 a proof was announced that five colours are not enough, so that only six or seven would be left. We report this and use nothing of it.

Was it luck that *finitely many* points did it? Could it have been that every finite set of points can be coloured with four colours, a hundred points, a million points, and only the plane as a whole cannot?

:::write guess line | Luck?
Say what you think, in one line.
:::

## Three colours

Let us first be sure about the seven points. The figure is made of two pairs of triangles with sides of length $1$. In the pair $A, B, C, D$ the points $A, B, C$ have three different colours, and so have $B, C, D$. If there are only three colours, $D$ must have the colour of $A$. The other pair begins with the same point $A$, and in the same way its end $D'$ has the colour of $A$. But the two pairs are turned against each other such that $D$ and $D'$ have the distance $1$.

:::pause
Why can one turn the second pair in this way?
+++
The distance from $A$ to $D$ is $\sqrt3$. If one turns the second pair about $A$, the distance from $D$ to $D'$ grows without a jump from $0$ to $2 \sqrt3$. So at some moment it is $1$.
:::

## One after another

Now suppose that every *finite* set of points can be coloured with $k$ colours. How do we colour infinitely many? One would like to go through the points one after another and give each a colour that is still allowed.

Take a small case, with two colours and [three points in a row][^stuck], each at the distance $1$ from the next. Somebody begins at the two ends and paints one of them green and the other orange. Each step was allowed. Now the middle point cannot be coloured. The three points *can* be coloured with two colours, but not if one begins like this. An early choice may be wrong, and one may notice it only much later. Then one can go back and change it. But with infinitely many points one may have to go back again and again, and nobody promises that the colour of a point ever comes to rest.

[^stuck]: ![stuck]
  Both ends were allowed. The middle has no colour left.

So let us look at all points at once. Is there a space in which one can look for the whole colouring?

## The space of all attempts

Let $V$ be the set of points that we want to colour. Consider *all* maps from $V$ to the set of $k$ colours, right or wrong. Let us call such a map an *attempt*. An attempt gives each point some colour, and nobody asks whether neighbours differ.

The set $X$ of all attempts is a product: for each point $v$ there is one factor, the set of the $k$ colours. It is a finite set, and with all subsets open it is compact. So by [Tychonoff's theorem](/read/dev.top.compact.tychonoff.shoes-and-socks) *the space of all attempts is compact*, however many points there are.

Now the wishes. For each pair of points $v, w$ at distance $1$ we wish that the attempt gives them different colours. This wish [cuts a part out of $X$][^cut], the set of all attempts that grant it. It looks at two places of the attempt only. So near each attempt all attempts are treated alike: those that agree with it at $v$ and $w$. Hence the set is open, and its complement is open too. The wish is a closed set.

[^cut]: ![wishes]
  The box of all attempts. Each wish leaves a closed part of it. Any few of these parts have a common point.

Any finitely many of the wishes speak of finitely many points of the plane. These can be coloured with $k$ colours, by assumption, and all other points may have any colour at all. So any finitely many of the wishes can be granted by one attempt. And now we use this:

:::atom top.tube.fip | If any finitely many wishes can be granted
A space is compact if and only if every nonempty family of closed subsets, any finitely many of which have a common point, has a point that lies in all of them.
:::

So there is an attempt that grants *all* the wishes. It is a colouring of the plane.

The theorem speaks of a nonempty family. If there are no wishes at all, because no two of the points are at distance $1$, every attempt will do, for example the one with a single colour.

Nothing in this proof was special to the plane. The points may be the points of any [graph](/read/dev.comb.graphs.colouring.how-few-colours), and here a graph may have infinitely many points and edges.

:::atom logic.models.colouring | Finite parts decide
Let $G$ be a graph, as large as you like, and let $k \ge 1$ be a whole number. If every finite part of $G$ can be coloured with $k$ colours so that the ends of each edge differ, then all of $G$ can.
:::

:::pause
Where was it used that there are only finitely many colours?
+++
Only for the factors. A set of infinitely many colours with all subsets open is not compact. And the theorem is false then. Take a graph with uncountably many points in which any two are joined. Every finite part can be coloured with the colours $1, 2, 3, \dots$, but the whole needs uncountably many.
:::

Compactness must not be forgotten. Among the numbers $1, 2, 3, \dots$ any finitely many of the wishes "larger than $1$", "larger than $2$", "larger than $3$" and so on can be granted, and all together cannot.

::drills wishes

## Backwards

The theorem is due to Nicolaas de Bruijn and Paul Erdős. Let us read it in the other direction. If a graph *cannot* be coloured with $k$ colours, then some finite part of it cannot.

:::atom top.finite.eg-plane-colouring | It was no luck
If $k$ colours are too few for the plane, then they are too few for some finite set of points. For three colours seven points are such a set. Nine colours are enough for the plane.
:::

So if four colours are too few, there *had* to be a finite set that shows it. The only question was whether one could find it. The theorem gives no hint where to look, and no bound for the number of points. *What is impossible is impossible for finitely many reasons.*

:::pause
For nine colours cut the plane into squares with side $\frac35$. Each square gets its lower and its left edge, without the ends that belong to the next squares. Give nine different colours to the squares of a block of $3 \times 3$ squares, and repeat this block in both directions. Why does this work?
+++
Two points of one square are closer than $\frac35 \sqrt2 = 0.84\dots$ Two different squares of the same colour are separated in one direction by at least two whole squares, so their points have a distance of more than $\frac65$. The distance $1$ lies between.
:::

:::recall guess
It was no luck. If the plane cannot be coloured with $k$ colours, a finite part of it already shows this. But the proof does not name such a part. For four colours it took from 1950 to 2018 to find one.
:::

## Everybody finds a partner

The art is to see *what* the attempts are. Here is a second example. Each person of a possibly infinite company has a finite list of candidates. Everybody wants one from the own list, and no two may get the same. For a finite company one knows exactly when this is possible: [if and only if any $m$ persons together have at least $m$ different candidates on their lists][^hall].

[^hall]: This is Hall's theorem. The condition is clearly necessary. That it is enough is quoted here. [Three proofs](/atom/comb.order.hall)

What are the attempts? An attempt gives every person one candidate *from the own list*, and two persons may get the same. The factors are the lists, and they are finite. The wishes are "these two persons get different candidates", one for each pair. Each wish looks at two places. Finitely many wishes speak of finitely many persons, and these can be satisfied by the theorem for finite companies. Every other person gets any candidate from the own list. (By the condition for $m = 1$ no list is empty. We use the axiom of choice to fix one candidate from each list. It [follows from Tychonoff's theorem](/read/dev.top.compact.tychonoff.shoes-and-socks) in its general form, which we use here.) If there is at most one person, there are no wishes, and any attempt will do.

:::atom comb.order.hall-infinite | Partners for an infinite company
If every person has a finite list, and any $m$ persons together have at least $m$ different candidates, for each $m \ge 1$, then all can get different candidates from their lists.
:::

:::pause
Person $0$ has the candidates $1, 2, 3, \dots$ on the list, all of them. Person $n$ has only the candidate $n$, for $n = 1, 2, 3, \dots$ Any $m$ persons have at least $m$ candidates. Can all be satisfied?
+++
No. Persons $1, 2, 3, \dots$ must get their only candidates, and then nobody is left for person $0$. One list is infinite, so one factor is not compact.
:::

:::note
*A list of steps.* If the places are counted, $1, 2, 3, \dots$, and each has finitely many possibilities, there is a simpler way to see all this: *König's lemma*. Draw a tree whose branches of length $n$ are the good beginnings of length $n$. If there are infinitely many of them, one can always go on into a part of the tree that is infinite. For uncountably many places, as in the plane, this way is closed.
:::

::drills finite-reasons

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If any finitely many closed wishes can be granted in a compact space, all can be granted by one point.
- Look at the space of all attempts, right or wrong. It is compact if at each place there are only finitely many possibilities.
- Let there be finitely many possibilities at each place, and call every set of them open. Then a wish that looks at finitely many places only is a closed set, and an open one too. With other compact factors one has to check whether it is closed.
- Read backwards: if something of this kind is impossible, a finite part is already impossible. The theorem does not say which.
- With infinitely many possibilities at one place all this may be false.
:::

## Problems

:::write tiles proof | From large squares to the whole plane
A *tile* is a square with side $1$ whose four edges have colours. One lays copies of the tiles into the cells of squared paper, without turning them, so that on every common edge the two colours agree.

(a) Let a finite set of tiles be given. Suppose that for each $n \ge 1$ a square of $n \times n$ cells can be tiled. Show that the whole plane can be tiled.

(b) Find infinitely many kinds of tiles for which every square can be tiled and the plane cannot.

(c) In (a), can every tiling of a square be continued to the plane?
+++ hint
What is an attempt? What is a wish?
+++ hint
For (b) let the colours be numbers, and let the number on the right edge be larger by $1$ than the number on the left.
+++
(a) An attempt puts any tile into each cell. The space of attempts is a product of copies of the finite set of tiles, one for each cell, so it is compact. For each edge between two cells the wish is that the colours agree there. It looks at two cells. Finitely many edges lie in some large square. Tile this square, and put any tile into the other cells. So any finitely many wishes can be granted, and hence all.

(b) For $n = 0, 1, 2, \dots$ let the tile $t_n$ have the colour $n$ on the left, $n + 1$ on the right, and one fixed colour above and below. The rows $t_0, t_1, \dots, t_{n-1}$ tile the square. In the plane there would be to the left of $t_n$ the tile $t_{n-1}$, and so on, and to the left of $t_0$ there is none.

(c) No. Take one tile with the colour $1$ on all edges, and one with the colour $2$ on the left and $3$ on the other edges. The first one alone tiles the plane. But a single tile of the second kind is a tiled square, and nothing fits to its left.
:::

:::write padic proof | A zero for every power
Let $f$ be a polynomial with whole coefficients and $p$ a prime number. Suppose that for each $k \ge 1$ there is a whole number $z_k$ such that $f(z_k)$ is divisible by $p^k$. The numbers $z_k$ need have nothing to do with each other. Show that one can choose them such that $z_{k+1}$ and $z_k$ always leave the same remainder after division by $p^k$. Then find such numbers for $f = x^2 + 1$, $p = 5$ and $k = 1, 2, 3, 4$.
+++ hint
Only the remainder of $z_k$ after division by $p^k$ matters. What are the attempts?
+++
An attempt is a list $(x_1, x_2, x_3, \dots)$ in which $x_k$ is one of the $p^k$ remainders after division by $p^k$. The factors are finite, so the space of attempts is compact. There are two kinds of wishes, for each $k$: that $f(x_k)$ is divisible by $p^k$, and that $x_{k+1}$ leaves the remainder $x_k$ after division by $p^k$. Each looks at one or two places.

Finitely many wishes speak of places up to some $K$ only. Take $z_K$, and for $k \le K$ let $x_k$ be its remainder after division by $p^k$. Then $f(x_k)$ and $f(z_K)$ differ by a multiple of $p^k$, so $f(x_k)$ is divisible by $p^k$. The wishes of the second kind hold too. The places after $K$ may be filled in any way. So all wishes can be granted together. Such a list is called a *$p$-adic zero* of $f$.

For $x^2 + 1$ and $p = 5$ the list $2, 7, 57, 182$ will do: $2^2 + 1 = 5$, $7^2 + 1 = 2 \cdot 25$, $57^2 + 1 = 26 \cdot 125$ and $182^2 + 1 = 53 \cdot 625$. Each number leaves the one before as remainder: $182 = 125 + 57$, $57 = 2 \cdot 25 + 7$, $7 = 5 + 2$.

This list can be continued without end. Let $x^2 + 1 = q \cdot 5^k$, where $x$ leaves the remainder $2$ after division by $5$. Then $(x + t \cdot 5^k)^2 + 1$ differs from $(q + 2xt) \cdot 5^k$ by a multiple of $5^{k+1}$. Since $2x$ is not divisible by $5$, one of the numbers $t = 0, 1, 2, 3, 4$ makes $q + 2xt$ divisible by $5$.
:::

:::write order proof | Everything in one line
On a set $S$ some pairs are compared, $a < b$, in such a way that $a < b$ and $b < c$ give $a < c$, and never $a < a$. (If $S$ has at most one element, there is nothing to do.) Show that one can put all elements of $S$ into one line, that is, find a total order on $S$ in which all the old comparisons remain true. The set $S$ may be infinite.
+++ hint
First let $S$ be finite. Which element can stand at the left end?
+++ hint
In general an attempt answers for each ordered pair $(a, b)$ of different elements the question whether $a$ comes before $b$. What are the wishes?
+++
Let $S$ be finite and not empty. There is an element with nothing below it: start anywhere and go down as long as possible. One never comes back, since $a < a$ does not occur. Put this element at the left end, and do the same with the rest.

In general an attempt gives to each ordered pair $(a, b)$ with $a \ne b$ the answer yes or no. The space of attempts is a product of sets with two elements, so it is compact. The wishes are: if $a < b$, the answer for $(a, b)$ is yes. For $a \ne b$ exactly one of the answers for $(a, b)$ and $(b, a)$ is yes. If the answers for $(a, b)$ and $(b, c)$ are yes and $a \ne c$, the answer for $(a, c)$ is yes. Each wish looks at no more than three places, so it is closed. (If $a = c$, the second wish forbids that both answers are yes.) Finitely many wishes speak of finitely many elements, and these can be put into one line by the first part. For the other pairs any answers will do. So all wishes can be granted, and this gives a total order.
:::
