title: Still on the curve
question: Which lists must come to an end?
design: noetherian
needs: polynomials in several unknowns, and that one in a single unknown, with coefficients in a field, has at most as many zeros as its degree if it is not $0$; proof by induction; vector spaces in two places
colour: #8a3b12
form: chapters

# How often must one look?
@ When does staying mean staying for ever?

A point jumps about the plane. A rule tells it where to go next, for instance from $(x, y)$ to $(x + 1, y)$. A curve is drawn as well. The point starts on the curve. After each jump you look: is it still on the curve?

:::piece orbit
:::

*Choose a rule and let the point jump.* Look for as long as you like. When would you say: this one stays for ever?

Two of the four are easy to understand. The rule $(x, y) \mapsto (x + 1, y + 2x + 1)$ keeps the point on $y = x^2$, for if $y = x^2$, then $y + 2x + 1 = (x + 1)^2$. One line of algebra, and all jumps are settled at once.

But the rule $(x, y) \mapsto (x + 1, y)$ is a warning. Take the plane with real coordinates. On the curve

$$y = x(x-1)(x-2)(x-3)(x-4)$$

the point $(0, 0)$ is seen five times, at $x = 0, 1, 2, 3, 4$. At the sixth look it is gone. With more factors it would stay for a hundred looks, or for a million, and then leave.

:::try sixlooks
Show that with this rule and this curve, in the real plane, six looks always suffice, wherever the point starts: if it is on the curve at the first six looks, it stays for ever. (In fact no point passes all six.) How many looks suffice if there are a hundred factors?
+++ A hint
Let the point start at $(a, b)$, and write $h(x)$ for the right side. What do the first six looks say about $h(x) - b$?
+++ Ours
If the point is on the curve at the first six looks, then $h(a + k) = b$ for $k = 0, \dots, 5$. So the polynomial $h(x) - b$, which is not $0$, has six different zeros $a, a + 1, \dots, a + 5$. But its degree is $5$, so it has at most five. So no point at all passes six looks, and nothing is left to show.

With a hundred factors $101$ looks suffice, by the same reason. And $100$ are not enough, as the start $(0, 0)$ shows.
:::

So here the number of looks depends on the curve, but not on the start. Is it always so? Take *any* rule of the form

$$(x, y) \mapsto (f(x, y), g(x, y))$$

with two polynomials, and any curve $p(x, y) = 0$ with a polynomial $p$. Is there a number $N$, for this rule and this curve, such that $N$ looks tell everything? Whoever is on the curve at the first $N$ looks would then be on it for ever.

:::try line
Begin with a case that can be done by hand. Let the rule be $(x, y) \mapsto (ax + by, cx + dy)$ with fixed numbers $a, b, c, d$, and let the curve be a straight line through $(0,0)$. Show that two looks suffice.
+++ A hint
The line is the set where some $p = ux + vy$ is $0$, with $u$ and $v$ not both $0$. What is the condition for the second look?
+++ Another hint
Either the second condition is a multiple of the first, or both together leave only one point.
+++ Ours
Let $q(x, y) = p(ax + by, cx + dy)$. That is again of the form $u'x + v'y$. The second look asks for $q = 0$.

If $q = tp$ with a number $t$, then $q$ is $0$ wherever $p$ is. So the rule sends each point of the line to a point of the line, and one look was enough. If not, the two equations $p = 0$ and $q = 0$ are independent, and only $(0, 0)$ satisfies both. This point stays where it is, and it is on the line.
:::

Each look asks for one more equation. If there is no $N$, then again and again a look says something that the earlier ones did not say. So the question becomes one about lists: *can a list go on for ever if each entry has to say something new?*

:::answer 0
**Which lists must come to an end?** Think of lists in which each entry has to be new in some sense. When could such a list go on for ever, and when not? A guess is enough.
:::

# What a look adds
@ When does a condition say something new?

Write $p_0 = p$ for the first condition. At the second look the point is at $(f, g)$, so the second condition is $p_1 = p(f, g) = 0$. For the third one puts $f$ and $g$ into $p_1$, and so on. The point has to satisfy

$$p_0 = 0, \quad p_1 = 0, \quad p_2 = 0, \quad \dots$$

What do two conditions say together? If $p_0$ and $p_1$ are $0$ at a point, then $a p_0 + b p_1$ is $0$ there too, whatever the polynomials $a$ and $b$ are. So a condition of this form says nothing new.

:::law What some conditions contain
Let $S$ be a set of polynomials. The *ideal* of $S$ consists of all sums $a_1 s_1 + \dots + a_r s_r$ with $s_i$ from $S$ and any polynomials $a_i$. Where all of $S$ are $0$, all of the ideal are $0$. We call a polynomial *new* for $S$ if it is not in the ideal of $S$.
:::

For the first rule and the parabola let $p = y - x^2$. Then $p_1 = (y + 2x + 1) - (x + 1)^2 = y - x^2$. It is $p$ again. The second look says nothing new. And the third? It does not either: one puts the same thing into the same thing.

:::piece looks
:::

*Take a rule and a condition, and say each time whether the next look asks for something new.*

That is a general fact, and it helps a great deal.

:::law Standstill
If one look says nothing new, no later look does.
:::

:::try standstill
Prove it: if $p_{k+1}$ is in the ideal of $p_0, \dots, p_k$, then so is $p_{k+2}$.
+++ A hint
Write $p_{k+1} = a_0 p_0 + \dots + a_k p_k$, and put $f$ and $g$ in for $x$ and $y$ on both sides.
+++ Ours
If one puts $f$ and $g$ into $p_i$, one gets $p_{i+1}$. So from $p_{k+1} = a_0 p_0 + \dots + a_k p_k$ one gets

$$p_{k+2} = a_0' p_1 + a_1' p_2 + \dots + a_k' p_{k+1} ,$$

where $a_i'$ is the polynomial $a_i$ with $f$ and $g$ put in. So $p_{k+2}$ is in the ideal of $p_1, \dots, p_{k+1}$. And $p_{k+1}$ itself is in the ideal of $p_0, \dots, p_k$. So $p_{k+2}$ is there too.
:::

So as soon as one condition is not new, one may stop, and need not look at an infinite list. That this always happens has still to be shown. One forms $p_0, p_1, p_2, \dots$ If $p_N$ is the first that is not new, then $N$ looks suffice. (If $p_0$ is $0$, it says nothing, and $N = 0$.) The point need not even be there. (Perhaps fewer would do. That a condition is new only means that it is not a sum of multiples of the earlier ones.)

:::try both
Two rules from the beginning are still waiting. Settle them by one look each: $(x, y) \mapsto (y, x + y)$ with the curve $(y^2 - xy - x^2)^2 = 1$, and $(x, y) \mapsto \bigl(\tfrac{3x - 4y}5, \tfrac{4x + 3y}5\bigr)$ with the circle $x^2 + y^2 = 1$.
+++ A hint
Begin with $q = y^2 - xy - x^2$ alone. What becomes of it?
+++ Ours
Put $y$ and $x + y$ into $q$:

$$(x + y)^2 - y(x + y) - y^2 = x^2 + xy - y^2 = -q .$$

So $q$ changes its sign with each jump, and $q^2 - 1$ remains as it is. The second look says nothing new. The points are $(0, 1), (1, 1), (1, 2), (2, 3), (3, 5), \dots$ So if $u$ is a Fibonacci number and $v$ is the next one in the sequence $0, 1, 1, 2, 3, 5, \dots$, then $v^2 - uv - u^2$ is $1$ or $-1$, by turns.

For the circle we have $(3x - 4y)^2 + (4x + 3y)^2 = 25x^2 + 25y^2$. Again $p_1 = p_0$. The rule is a turn about $(0, 0)$.
:::

:::try squares
A machine begins with $x = 0$ and $y = 0$. Again and again it does the following: it adds $(x + 1)^2$ to $y$, and then $1$ to $x$. Show by a single look that $6y = x(x + 1)(2x + 1)$ holds at the beginning and after each complete round. What has been proved?
+++ A hint
Here $f = x + 1$ and $g = y + (x + 1)^2$. Calculate $p_1 - p$ for $p = 6y - x(x+1)(2x+1)$.
+++ Ours
We have

$$p_1 - p = 6(x+1)^2 - (x+1)(x+2)(2x+3) + x(x+1)(2x+1) .$$

Take out the factor $x + 1$. What remains is $6x + 6 - (2x^2 + 7x + 6) + (2x^2 + x) = 0$.

So $p_1 = p$, and the second look says nothing new. The machine starts on the curve, for $p(0, 0) = 0$. So it is there after each complete round. (In the middle of a round, when only $y$ has been changed, it need not be there.)

After $n$ rounds $x$ is $n$, and $y$ is $1^2 + 2^2 + \dots + n^2$. So $1^2 + \dots + n^2 = \frac{n(n+1)(2n+1)}6$. This is a proof by induction: that $p_1$ is not new is its second step.
:::

:::try twolooks
Let the rule be $(x, y) \mapsto (x + y^2, y)$, and let the curve be the line $x = 0$. How many looks are needed? Which points stay on the line for ever?
+++ A hint
$p_0 = x$ and $p_1 = x + y^2$. Is $p_2$ new?
+++ Ours
$p_1 = x + y^2$ is new, because no multiple of $x$ contains the term $y^2$. But $p_2 = x + 2y^2 = 2p_1 - p_0$ is not. So two looks suffice. The points that stay satisfy $x = 0$ and $y^2 = 0$. That is only $(0, 0)$.

One look is not enough, for $(0, 1)$ is on the line and jumps to $(1, 1)$.
:::

It remains to ask whether each such list must come to a standstill. For rules like $(x, y) \mapsto (ax + by, cx + dy)$ and lines through $(0, 0)$ there is a simple reason. The conditions are then all of the form $ux + vy$, and among such expressions there is no room for more than two that are independent. But with polynomials the degree may grow with each jump, and there is room without end.

:::try room
If one allowed in place of the polynomials $a_i$ only *numbers*, then $x, xy, xy^2, xy^3, \dots$ would be a list in which each entry is new. Why is that no such list for our meaning of new? Try to find one that is.
+++ A hint
What is in the ideal of $x$?
+++ Ours
$xy^k$ is a multiple of $x$, with the polynomial $y^k$. So after $x$ all others are not new. Each one of them is $0$ where $x$ is.

An infinite list will not be found, but each finite length is possible. For instance $x^5, x^4y, x^3y^2, x^2y^3, xy^4, y^5$ are six entries, each of them new. And after them one can take $x^4$.
:::

# A game that ends
@ Must one run out of moves?

Let us begin with the simplest polynomials: a single product of powers, $x^a y^b$. When is it new after others of the same kind? In a sum $a_1 s_1 + \dots + a_r s_r$ each term is a multiple of one of the $s_i$. So $x^a y^b$ is new exactly if it is no multiple of an earlier one. And $x^a y^b$ is a multiple of $x^c y^d$ exactly if $a \ge c$ and $b \ge d$.

So a product of powers is a crossing on a board, and there is a game. Name a crossing. With it, everything to the right of it and above it is gone. Then name another one that is still there. How long can you go on?

:::piece board
:::

*Press crossings.* The board has no border on the right and at the top; you see only a part of it. The two buttons name two crossings that are far away.

Your first move may be as far out as you like. If you begin with $(1, 1)$, only the two edges are left. But each of them is infinite. Then you may name $(1000, 0)$, and after it $(999, 0)$, $(998, 0)$ and so on down to $(0, 0)$. These are a thousand moves more. And you may as well begin at $(M, 0)$ with any $M$. As a rule nobody can tell after the first move how long the game will last. And yet it always ends.

:::law No infinite game
(Leonard Dickson) Let $n \ge 1$. In every infinite list of points with $n$ coordinates, all of them whole numbers from $0$ on, some point has all its coordinates at least as large as an earlier one.
:::

:::try dickson
Prove it. Show even more: from every infinite list one can choose an infinite part in which no coordinate ever falls from one point to the next.
+++ A hint
Begin with one coordinate. In an infinite list of whole numbers from $0$ on, look for one that is not larger than any later one.
+++ Another hint
Choose first an infinite part in which the first coordinate never falls. From this part choose again.
+++ Ours
Let $a_1, a_2, \dots$ be whole numbers from $0$ on. There is a smallest one among them; take the place of one that is smallest. Among those that come after it there is again a smallest one. Take it, and so on. This gives an infinite part that never falls, because each number was a smallest one among all that came after the previous choice.

With $n$ coordinates choose first an infinite part in which the first coordinate never falls. In this part choose an infinite one in which the second coordinate never falls. The first coordinate still does not. After $n$ steps no coordinate falls. Now take the first two points of what is left.
:::

:::law Finitely many corners
In every set of such points there are finitely many, the *corners*, such that each point of the set has all coordinates at least as large as one of them.
:::

For take the points of the set that are above no other point of the set. Below each point of the set there is one of these: go down as long as one can, and since the sum of the coordinates falls, this ends. No corner is above another. So if there were infinitely many, they would make an infinite game.

:::try when
At which moment can one give a bound for the rest of the game? In the plane say exactly when only finitely many moves are left. Can this moment be put off for ever?
+++ A hint
Which crossings are still there if nobody has named one on the lower edge?
+++ Ours
As long as no crossing on the lower edge has been named, all $(a, 0)$ are still there. Then for each $M$ one can still make more than $M$ moves, $(M, 0), (M - 1, 0), \dots, (0, 0)$, and there is no bound. The same holds for the left edge. If $(a, 0)$ and $(0, b)$ have been named, only crossings with a first coordinate less than $a$ and a second one less than $b$ are left, at most $ab$. So the moment is the one when both edges have been hit.

It cannot be put off for ever, because the game ends, and at the end nothing is left. But it can be put off as long as one likes: $(n, 1), (n-1, 1), \dots, (1, 1)$, and still both edges are free.
:::

:::try bag
In a bag there are red, blue and green balls. In each round you either take out one red ball and put in as many blue and green ones as you like. Or you take out one blue ball and put in as many green ones as you like. Or you take out one green ball. Must this come to an end?
+++ A hint
Write down after each round the numbers $(r, b, g)$. Can a later one be at least as large as an earlier one in all three places?
+++ Ours
Suppose $(r', b', g')$ comes later than $(r, b, g)$, and all three numbers are at least as large. The number of red balls never rises. So it was the same all the time, and no red ball was taken out in between. Then the number of blue balls did not rise either, so it also stayed the same, and no blue one was taken out. So only green ones were taken out, at least one, and $g' < g$. This cannot be.

So the list of the bags is a game with three coordinates, and it ends. As long as there is a red or a blue ball, nobody can say how long it will take. You may put in a million at any time.
:::

:::answer 1
A game that always ends, and nobody can say when. **Which lists must come to an end?** What was needed for it here?
:::

# The largest term
@ How does one get from powers to polynomials?

A general polynomial has many terms. But one of them can speak for all. Order the products of powers $x^a y^b$ in one row: first by the degree $a + b$, and if two have the same degree, the one with the larger $a$ is the larger. In more than two unknowns one goes on in the same way with the second exponent, and so on.

$$1 < y < x < y^2 < xy < x^2 < y^3 < \cdots$$

Two things matter here. Below each entry there are only finitely many others. And if one multiplies two of them by the same product of powers, their order stays. So for $h \ne 0$ the largest term of $h \cdot x^c y^d$ is the largest term of $h$ times $x^c y^d$.

Now take any ideal $I$, given by however many polynomials. Mark on the board the largest terms of *all* polynomials in $I$ other than $0$. With a crossing everything to the right and above is marked as well, since one may multiply. So what is marked has finitely many corners. For each corner choose a polynomial from $I$ that has its largest term there: $g_1, \dots, g_s$.

Why must one take *all* polynomials in $I$, and not only the given ones? Take $xy - 1$ and $y^2 - x$. Their largest terms are $xy$ and $y^2$. But the ideal also contains

$$y(xy - 1) - x(y^2 - x) = x^2 - y ,$$

for the two largest terms cancel. So $x^2$ is marked too, and it is no multiple of $xy$ or of $y^2$. Now only the crossings of $1$, $y$ and $x$ are still free, and they stay free. (The polynomials $xy - 1$ and $y^2 - x$ are both $0$ at three points of complex numbers. You will see below what that has to do with it.)

:::try divide
Show that each polynomial $h$ in $I$ is in the ideal of $g_1, \dots, g_s$. The numbers in front of the terms are taken from the fractions, or from any other field.
+++ A hint
If $h \ne 0$, the largest term of $h$ is a multiple of the largest term of some $g_i$. Take away a multiple of $g_i$.
+++ Ours
If $h = 0$, there is nothing to show. If not, the largest term of $h$ lies to the right of and above some corner. So it is a number times a product of powers times the largest term of some $g_i$. Take away from $h$ the same multiple of $g_i$. The largest terms cancel. What remains lies in $I$ again, and it is $0$ or its largest term is smaller.

Go on like this. Below each product of powers there are only finitely many others, so after finitely many steps $0$ remains. Together, $h$ is a sum of multiples of the $g_i$.
:::

How does one find such $g_i$, and how does one decide whether a given polynomial is new? The example shows the way. Bruno Buchberger made a method of it in 1965. Begin with a finite list of polynomials other than $0$. Take two of them. Multiply each by a number and a product of powers, so that both largest terms become the *least* common multiple of the two products of powers, with the number $1$ in front. In the difference they cancel. Now take away multiples of the polynomials in the list, until no term is a multiple of one of their largest terms. If something other than $0$ remains, add it to the list. Do this for every pair, the new ones included. [This ends, and then the largest terms of the list show all corners](A:ring.groebner.algorithm). We do not prove that here. Such a list is called a *Gröbner basis*. After that a polynomial lies in the ideal exactly if nothing remains of it. So the test for new is a calculation, if one can calculate exactly with the coefficients and see whether one of them is $0$.

:::law Hilbert's theorem
(David Hilbert, 1890) Let $S$ be any set of polynomials in $n$ unknowns with coefficients in a field. One can choose finitely many polynomials in the ideal of $S$ such that all of $S$ lies in their ideal. And a list of polynomials in which each entry is new for the ones before it always ends.
:::

The first part we have just seen, for two unknowns, and with more it is the same. The second follows. Suppose the list $q_1, q_2, \dots$ did not end. Let $I$ be the ideal of all of them, and $g_1, \dots, g_s$ as before. Each $g_i$ is a sum of multiples of finitely many $q_j$. So there is a $k$ such that all $g_i$ lie in the ideal of $q_1, \dots, q_k$. Then this ideal is all of $I$, and $q_{k+1}$ was not new.

:::piece dice
:::

*Throw the dice.* Each throw makes an equation of degree at most $4$, with coefficients on the clock $101$: numbers from $0$ to $100$, and $101$ is $0$ again. All equations hold at a few hidden points. The marked crossings are the largest terms of the ideal of all equations thrown so far.

:::try hidden
Play until several throws in a row change nothing. (The throws are random, so here a pause proves nothing. It only makes one suspect that it is over.) How many crossings are left free? Try it with other numbers of hidden points. What do you expect in general? Can you say why at least this many must be left?
+++ A hint
Let there be $r$ hidden points. A sum of free products of powers, with numbers in front, is it ever in the ideal?
+++ Another hint
A polynomial with $r$ coefficients at your disposal can be made to have prescribed values at $r$ points, if things go well. How many independent lists of values at $r$ points are there?
+++ Ours
After a few throws one finds as a rule that exactly as many crossings are free as there are hidden points.

Send each polynomial to the list of its values at the $r$ points. Every list of $r$ values occurs: for each of the points there is a polynomial that is $1$ there and $0$ at the others, a product of suitable straight lines. A polynomial in the ideal has the values $0, \dots, 0$. Now take any polynomial. If its largest term lies above a corner, take away a multiple of some $g_i$ as before. If it is free, put it aside and go on with the rest. At the end only terms on free crossings remain, and the values at the points have not changed. So the sums of free products of powers already give all lists of $r$ values. The lists have $r$ places, so there must be at least $r$ free crossings.

That there are no more once enough throws have been made is another matter. It holds if the ideal contains *all* polynomials that are $0$ at the hidden points. For suppose there were $r + 1$ free products of powers. Their lists of values have $r$ places, so some sum of them, with numbers in front that are not all $0$, has the values $0, \dots, 0$. Then it lies in the ideal, and its largest term is not free. This cannot be.

The throws need not reach this ideal. If five hidden points lie on the line $y = 0$, each equation of degree at most $4$ has five zeros on this line, so it is a multiple of $y$. Then all $x^k$ stay free for ever.
:::

And now the question from the beginning is answered. Recall that $p_k = 0$ is the condition for the look after $k$ jumps, and that one look that says nothing new ends the matter.

:::law Finitely many looks
Let a rule in $n$ coordinates be given by polynomials, and let $p$ be a polynomial, all with coefficients in a field. There is a number $N$ such that every point at which $p$ is $0$ at the first $N$ looks has $p = 0$ at all looks.
:::

For the list $p_0, p_1, p_2, \dots$ cannot go on being new. Take for $N$ the number of entries before the first one that is not new. If these are $0$ at a point, so is that one, and by the law of standstill all later ones are.

Hilbert's theorem, which we have just used, is usually called his *basis theorem*. Its beginning is famous. Take polynomials in which all terms have the same fixed degree, with coefficients in a field that contains the fractions. An invariant is a polynomial in their coefficients that stays the same under every linear change of the unknowns with determinant $1$, as $b^2 - 4ac$ does for $ax^2 + bxy + cy^2$. If one is lucky, there is a finite list of invariants from which all others arise by adding and multiplying, where numbers of the field may be used too. Paul Gordan had calculated such lists for polynomials in two unknowns. Hilbert used his theorem to show that they exist for more unknowns too, without giving one. "That is not mathematics, that is theology", Gordan is said to have cried. It is doubtful whether he did: the oldest report that has been found was written $25$ years later, when he was dead. Emmy Noether saw in 1921 how much follows from the ending of lists alone, whatever the elements are. Rings in which no list of elements can go on being new for ever are therefore called **Noetherian**.

:::read R:dev.ring.noether.hilbert.the-lowest-first | Can infinitely many equations say more than finitely many?
The same theorem with whole numbers as coefficients, or with elements of any Noetherian ring. There one always takes a new polynomial of the lowest degree.
:::

:::read R:dev.ring.noether.words.two-codes | Are finitely many words enough to test whether two codes agree?
Something that does not look like polynomials at all, and yet it ends for the same reason.
:::

# Without a bound
@ How long can it take?

The proof says that $N$ exists. It does not say how large $N$ is. If the rule and the condition are given, and if one can calculate exactly with the coefficients and see whether one of them is $0$, one finds such an $N$ by going on until a condition is not new. But before that? The curve with a hundred factors needed $101$ looks. So the number of unknowns alone gives no bound.

What if one knows how fast things grow? Let us put a limit on the game with crossings. Let $m$ be one of the numbers $0, 1, 2, \dots$ The first point may have a sum of coordinates of at most $m$, the second of at most $m + 1$, the third of at most $m + 2$, and so on.

:::piece slow
:::

*Play for $m = 1$ and $m = 2$, and try to make the game as long as possible.*

:::law With a limit there is a longest game
Let $n \ge 1$ be given, and for each $i \ge 1$ a number $l_i \ge 0$. Among all games with $n$ coordinates in which the $i$-th point has a sum of at most $l_i$ there is a longest one.
:::

:::try longest
Prove it. Where does the proof break if there is no limit?
+++ A hint
Suppose there are games of every length. Which first move occurs in infinitely many of them?
+++ Ours
Suppose there are games of every length. For the first move there are only finitely many possibilities. So there is a first move with which games of every length begin; otherwise each first move would have its own bound, and the largest of finitely many bounds would be a bound for all. After this first move there are again only finitely many second moves. So there is one with which one can go on for any length. In this way one gets move after move, and never comes to an end. But an infinite game does not exist.

Without a limit there are infinitely many first moves, and infinitely many bounds need not have a largest one. On one line one sees it at once. After the first move $a$ one can make at most $a$ further moves, $a - 1, \dots, 0$. Each first move has its bound, but there is no bound for all. In the plane some first moves, such as $(1, 1)$, do not even have one.
:::

For the limits $m, m + 1, m + 2, \dots$ with a whole number $m \ge 0$ let $L_n(m)$ be the length of the longest game. On one line one can do no better than $m, m - 1, \dots, 0$, so $L_1(m) = m + 1$. In the plane it pays, for $m \ge 1$, to begin high up on the left edge and then to clear row after row, each from right to left. For $m = 1$ that is $(0, 1), (2, 0), (1, 0), (0, 0)$.

:::try plane
Show that $L_2(m) \ge 2^{m+2} - m - 3$. Begin with $(0, m)$. If $m \ge 1$, then play in the row $y = m - 1$, as long as possible, and go on downwards.
+++ A hint
How far to the right may you go in the row $y = m - 1$ at the second move? How many moves does this row give?
+++ Another hint
Suppose $k$ moves have been made, and you enter the row $y = j$. Then the sum may be $m + k$, so $x = m + k - j$ is allowed.
+++ Ours
After $(0, m)$ one move has been made. For $m = 0$ the game is over, and $2^2 - 0 - 3 = 1$. Now let $m \ge 1$. The next sum may be $m + 1$. In the row $y = m - 1$ that allows $x = 2$, and then come $x = 1$ and $x = 0$. These are $3$ moves.

In general let $i < m$, and let the rows down to $y = m - i$ have given $1, 3, \dots, 2^{i+1} - 1$ moves. Together that is $k = 2^{i+2} - i - 3$. In the row $y = m - i - 1$ the first move may have $x = m + k - (m - i - 1) = k + i + 1 = 2^{i+2} - 2$. Then one goes down to $x = 0$, and that gives $2^{i+2} - 1$ moves. So the rule goes on.

The rows $y = m, m - 1, \dots, 0$ give together $\sum_{i=0}^m (2^{i+1} - 1) = 2^{m+2} - 2 - (m + 1)$ moves.
:::

For $m = 1, 2, 3, 4$ that is $4$, $11$, $26$ and $57$, and nothing longer is possible there: a computer has searched all cases that matter. That may still seem harmless. But add one more coordinate.

Let $m \ge 1$ and begin with $(0, 0, m)$. Then play the whole plane at height $m - 1$, and after that, if $m \ge 2$, the plane at height $m - 2$, where a much larger sum is allowed now, and so on down to height $0$. For $m = 1$ one gets $12$ moves. For $m = 2$ one gets $65\,531$. And for $m = 3$ the last plane alone gives more than

$$2^{65\,000}$$

moves, a number with more than $19\,000$ digits. For $m = 4$ the last plane begins with a sum of $2^{65\,536} - 2$, and that gives about $2^{2^{65\,536}}$ moves. Nobody will ever write down the digits of this number.

:::try three
Check the number for $m = 2$. For $m = 3$ find how large a sum is allowed when the last plane, at height $0$, begins.
+++ A hint
In the plane at height $j$, after $k$ moves, the sum of the other two may be at most $m + k - j$. So this plane gives at least $L_2(m + k - j)$ moves.
+++ Ours
For $m = 2$: the first move is $(0, 0, 2)$. At height $1$, after one move, the sum of the first two may be $2 + 1 - 1 = 2$. That gives $11$ moves. After $12$ moves one gets to height $0$, and there a sum of $14$ is allowed. That gives $2^{16} - 14 - 3 = 65\,519$ moves. Together $1 + 11 + 65\,519 = 65\,531$.

For $m = 3$: at height $2$ after one move the sum may be $3 + 1 - 2 = 2$, and there are again $11$ moves. At height $1$ after $12$ moves it may be $14$, and there are $65\,519$ moves. So $65\,531$ moves have been made when one gets to height $0$. There a sum of $65\,534$ is allowed, and that gives at least $2^{65\,536} - 65\,537$ moves. Together with the earlier ones these are $2^{65\,536} - 6$.
:::

With each coordinate a new way of growing comes in. In the plane it is a power of $2$. In space it is a tower of powers, with one more storey for each step of $m$. In four dimensions such towers are piled up in their turn. As a function of $n$ and $m$ together $L_n(m)$ [grows about as fast](https://arxiv.org/abs/1007.2989) as [the function of Wilhelm Ackermann](A:logic.diagonal.ackermann), and no function that is built with loops of a length known beforehand keeps up with it.

## Back to the looks

What has that to do with the point and the curve? More than it seems. A list of new polynomials *is* such a game.

:::try game
Let $q_1, \dots, q_L$ be a list of polynomials in which each one is new for the ones before it. Find a game with crossings that has as many moves, and in which the sum of the $i$-th point is at most the degree of $q_i$.
+++ A hint
Take away from $q_i$ multiples of the earlier ones, as long as one can. What do you know of the largest term of what remains?
+++ Another hint
Work with the remainders $r_1, \dots, r_{i-1}$ in place of $q_1, \dots, q_{i-1}$. Why do they have the same ideal?
+++ Ours
Let $r_1 = q_1$. If $r_1, \dots, r_{i-1}$ have been found, take multiples of them away from $q_i$ until no term is a multiple of one of their largest terms. Call what remains $r_i$.

Each $r_j$ is $q_j$ without some multiples of earlier ones. So $r_1, \dots, r_{i-1}$ and $q_1, \dots, q_{i-1}$ have the same ideal. As $q_i$ is new, $r_i$ is not $0$. Its largest term lies above none of the earlier ones. So the largest terms of $r_1, \dots, r_L$ are the moves of a game.

And the degree has not grown: only terms that were there were removed, and what came in for them was smaller in our order, which looks at the degree first.
:::

The game is made move by move, so an endless list would give an endless game. That is a second proof that lists of new polynomials end. And it gives a bound for the looks. Let $p$ have degree $e$, and let the polynomials of the rule have degree at most $d$, with $d \ge 1$. Then $p_k$ has degree at most $e d^k$. As long as $p_0, p_1, \dots$ are new, they give a game with the limits $e, ed, ed^2, \dots$ By the law there is a longest one. If it has $N$ moves, then one of $p_0, \dots, p_N$ is not new, and $N$ looks suffice.

:::law A bound for the looks
There is a number that depends only on the number $n$ of the unknowns, the degree $e$ of the condition and the degree $d$ of the rule, and with so many looks one always knows whether a point stays for ever.
:::

So here is an answer to the question how long it can take: the number of unknowns alone is not enough, but with the two degrees it is. In general this bound is far too large to be used. But notice what one has besides. One need not know beforehand how long it takes. One calculates $p_1, p_2, \dots$ until one of them is not new. If one can add, multiply and divide the coefficients exactly and see whether a number is $0$, as with fractions or on a clock with a prime number of hours, Buchberger's method decides this. Then one *knows* that it is over.

:::read R:dev.ring.noether.finish.what-is-missing | Can one go on for ever naming elements that are missing?
The same game in the whole numbers and with polynomials over them. Why each climb stops, and why there need not be a longest.
:::

:::answer 2
**Which lists must come to an end?** What would you say now? And if a list must end, what do you know, and what do you not know?
:::

# The smallest culprit
@ What follows from the ending alone?

Turn the picture round. Each new equation cuts something away from the set of solutions, or it leaves it as it is. Here we calculate with real numbers. Call a set *closed* if it is the set of all solutions of some polynomial equations, finitely or infinitely many. A single point is closed, a curve, the whole plane, and the empty set as well.

:::law Closed sets cannot go down for ever
There is no infinite list $C_1 \supset C_2 \supset C_3 \supset \cdots$ of closed sets in which each is smaller than the one before.
:::

For choose for each $k$ a polynomial $q_k$ that is $0$ on $C_{k+1}$ but not at every point of $C_k$. There is one, or $C_{k+1}$ would contain $C_k$. The polynomials $q_1, \dots, q_{k-1}$ are all $0$ on $C_k$. So $q_k$ is not in their ideal. Each $q_k$ would be new, for ever.

With this one can prove something about rules that nobody would have thought to be connected with it.

:::try stays
A rule is *reversible* if there is a polynomial rule that undoes it, in both directions. An example is $(x, y) \mapsto (y, x + y^2)$. Let $C$ be a closed set, and let a reversible rule send each point of $C$ to a point of $C$. Show that then *every* point of $C$ is reached from a point of $C$.
+++ A hint
Let $f$ be the rule. Look at $C$, $f(C)$, $f(f(C))$ and so on. Why are these closed?
+++ Ours
A point $v$ lies in $f(C)$ exactly if the inverse rule sends it to $C$. So if $C$ is given by equations $q = 0$, then $f(C)$ is given by the equations in which the inverse rule is put into $q$. So $f(C)$ is closed, and so are $f^2(C) = f(f(C))$ and all the others.

As $f(C) \subseteq C$, we have $f^2(C) \subseteq f(C)$ and so on. The sets go down, so somewhere $f^{k+1}(C) = f^k(C)$. Undo the rule $k$ times: $f(C) = C$.
:::

So a reversible rule cannot push a curve into a part of itself. For other sets it can. The rule $(x, y) \mapsto (x + 1, y)$ sends the half line $y = 0$, $x \ge 0$ into a part of itself, and what lies before $x = 1$ is missing. So the half line is not closed: *no* system of polynomial equations has exactly the half line as its solutions.

## Into pieces

The equation $xy = 0$ has two axes as solutions. Each is closed, and together they are the whole set. An axis cannot be cut any further in this way: a closed set that does not contain the whole axis has only finitely many points on it, since one of its polynomials does not become $0$ if one puts $0$ for the other coordinate. Two such sets do not cover the axis. With two equations there is more to see.

:::piece cut
:::

*A product is $0$ if one of its factors is.* Choose a factor from each equation. Which choices give something that the others do not contain?

:::law Finitely many pieces
Call a closed set that is not empty a *piece* if it is not the union of two smaller closed sets. Every closed set is the union of finitely many pieces.
:::

:::try culprit
Prove it. Suppose some closed set is no such union, and look for a smallest one among these.
+++ A hint
Why is there a smallest one, that is, a culprit that contains no smaller culprit?
+++ Another hint
The smallest culprit is not a piece itself.
+++ Ours
Suppose there is a culprit. If it contains a smaller one, go to that, and so on. Closed sets cannot go down for ever, so we come to a culprit $C$ that contains no smaller culprit.

$C$ is not empty, for the empty set is the union of no pieces at all. And $C$ is not a piece. So $C = A \cup B$ with closed sets $A$ and $B$ that are smaller than $C$. They are no culprits. So each of them is a union of finitely many pieces, and then so is $C$. This cannot be.
:::

This way to prove something is worth keeping. To show something for *all* closed sets, or for all ideals, one looks at a smallest or a largest one for which it fails. It is induction, but without numbers. It works wherever lists must end.

:::try permute
Let $C$ be a closed set and $f$ a reversible rule with $f(C) = C$. Show that there is a number $m \ge 1$ such that $f$, done $m$ times, sends each piece of $C$ to itself. By a piece *of* $C$ we mean one that lies in $C$ and in no larger piece inside $C$.
+++ A hint
Show first that each piece inside $C$ lies in one of the finitely many pieces that make up $C$.
+++ Ours
Let $C = P_1 \cup \dots \cup P_r$ with pieces $P_i$. Take away each one that is contained in another. Let $Q$ be a piece inside $C$. Then $Q$ is the union of the sets $Q \cap P_i$. These are closed: take all equations of both sets together. The union of two closed sets is closed too: if $s = 0$ are the equations of the one and $t = 0$ those of the other, take all equations $st = 0$. At a point outside both sets some $s$ and some $t$ are not $0$, and neither is $st$. If all of these were smaller than $Q$, one could put them together one after the other, and at some step a union of two smaller closed sets would give $Q$. That cannot be. So $Q \subseteq P_i$ for some $i$. So the pieces of $C$ in the sense of the task are exactly $P_1, \dots, P_r$.

As $f$ and its inverse send closed sets to closed sets, $f$ sends pieces to pieces, and keeps the relation "is contained in". So it moves $P_1, \dots, P_r$ among themselves, each to a different one. After $m = r!$ rounds each is back at its place.
:::

:::read R:dev.ring.noether.pieces.plane-and-line | Into how many pieces can the solutions of equations fall?
The same for ideals, where a prime ideal stands for each piece, and a ring in which it goes wrong.
:::

:::read R:dev.ring.noether.down.five-steps | What if ideals cannot descend for ever either?
Here closed sets go down and ideals go up. What happens in a ring in which ideals cannot go down?
:::

# Back from the accident
@ From which beginnings can it go wrong?

A vessel holds two kinds of particles, $A$ and $B$. Two particles $A$ can join to one $B$. And one $B$ can fall into three particles $A$. We write

$$2A \to B, \qquad B \to 3A .$$

With five particles $A$ at once the vessel bursts. Which mixtures are dangerous, so that this *can* happen after some time?

There are infinitely many beginnings, and from some of them one can go on for ever. Begin with one $B$. Let a $B$ fall apart, then join the $A$ in pairs until at most one is left, and begin again. There is always a $B$ for the next round, there are never more than four $A$, and the number of $B$ grows without end. If one follows all ways forwards, one does not come to an end. So let us go backwards.

A mixture is a pair $(a, b)$, a crossing on our board. If a mixture is dangerous, then so is each one with more in it: the additional particles may simply lie there, and they prevent nothing. So the set of the dangerous mixtures has finitely many corners.

:::piece back
:::

*Go back step by step.* The first picture shows the mixtures that are bad at once. Each step adds those from which one reaction leads into the set.

:::try before
In the picture the corner is $(5, 0)$ at first. Find the smallest mixture from which one reaction $B \to 3A$ leads to $(5, 0)$ or above it. Give a rule for any reaction and any corner.
+++ A hint
One $B$ is needed in any case. After the reaction there are three $A$ more.
+++ Ours
One needs one $B$, and at least two $A$, for they become five: $(2, 1)$.

In general let the reaction take away $u$ and give $v$, both of them pairs, and let $t$ be the corner. The mixture $s$ must contain $u$, and $s - u + v$ must be at least $t$ in both places. So in each place $s$ is at least $u$, and at least $t - v + u$. The smallest one has in each place the larger of these two numbers.
:::

So each step can be calculated, although the sets are infinite: one only has to deal with the corners. Let $D_k$ be the set of the mixtures from which one gets to a bad one in at most $k$ steps. Then $D_0 \subseteq D_1 \subseteq D_2 \subseteq \cdots$.

:::law Backwards it ends
Let there be finitely many kinds of particles and finitely many reactions. With each bad mixture let every larger one be bad too, and let additional particles never prevent a reaction. Then $D_{k+1} = D_k$ for some $k$, and from there on nothing is added any more. So $D_k$ is the set of all dangerous mixtures.
:::

:::try backends
Prove it. You need the game with crossings and the idea of the standstill.
+++ A hint
If each step added something, choose from each step one mixture that is new.
+++ Another hint
Can a later one of these lie above an earlier one?
+++ Ours
If $D_{k+1} = D_k$, then $D_{k+2} = D_{k+1}$, because $D_{k+2}$ is calculated from $D_{k+1}$ in the same way as $D_{k+1}$ from $D_k$. So nothing is added later either.

Suppose now that each step adds something, and choose $s_k$ in $D_{k+1}$ but not in $D_k$. If $j < k$, then $s_j$ lies in $D_{j+1}$, and so in $D_k$. With $s_j$ everything above it lies in $D_k$. So $s_k$ is not above $s_j$. The list $s_0, s_1, \dots$ would be an infinite game, and there is none.
:::

In our vessel the corners at the end are $(2, 0)$ and $(0, 1)$. Only two mixtures are safe: the empty one and a single $A$.

:::try infection
Take another reaction: $A + B \to 2B$. A healthy person $A$ meets a sick one $B$ and becomes sick. Four sick people at the same time are too many. Which beginnings are dangerous? Calculate it by hand and compare.
+++ A hint
Begin with the corner $(0, 4)$. Here $u = (1, 1)$ and $v = (0, 2)$.
+++ Ours
From $(0, 4)$ one gets $(1, 3)$, from this $(2, 2)$, and from this $(3, 1)$. From $(3, 1)$ the rule gives in the first place the larger of $1$ and $3 - 0 + 1 = 4$, and in the second the larger of $1$ and $1 - 2 + 1 = 0$. That is $(4, 1)$, and it lies above $(3, 1)$. So it is over.

Dangerous are all $(a, b)$ with $b \ge 1$ and $a + b \ge 4$, and those with $b \ge 4$, which are among them. Without a sick person nothing happens, however many people there are. All $(a, 0)$ are safe.
:::

Programs in which many equal parts work at the same time are tested in this way: one asks whether two of them can ever be in the same critical place, *for any number* of parts. The answer comes from finitely many corners.

It matters that the bad mixtures were all those *above* some corner. If one asks whether a mixture can be reached *exactly*, with not one particle too many, the method breaks down, because more is no longer as good. There is a method for this question too. Ernst Mayr found one in 1981. But in 2021 [it was shown](https://arxiv.org/abs/2104.12695) that every method for it needs a time that grows as fast as Ackermann's function.

# Where it goes on for ever
@ What was really needed?

Besides a field to calculate in, three things went into the theorem: finitely many unknowns, polynomials, and that one may multiply in any order. Take away one of them.

**Infinitely many unknowns.** Let the points have infinitely many coordinates $(x_1, x_2, x_3, \dots)$, and let the rule forget the first one: $(x_1, x_2, \dots) \mapsto (x_2, x_3, \dots)$. The condition is $x_1 = 0$. Then the looks ask one after the other for $x_1 = 0$, $x_2 = 0$, $x_3 = 0$. Each says something new. The point $(0, \dots, 0, 1, 0, \dots)$ with a thousand zeros in front passes a thousand looks and then falls.

**Curves without polynomials.** Now a curve that one can draw, but that need not be given by a polynomial.

:::try draw
Let the rule be $(x, y) \mapsto (x + 1, y)$ again. Describe a curve $y = g(x)$, with a continuous $g$, for which no number of looks suffices. That is: for each $N$ some point is on it at the first $N$ looks and leaves it later.
+++ A hint
The points $(a, 0)$ start on the axis. Let the curve touch the axis for one look, then for two in a row, then for three.
+++ Ours
To the left of $0$ let $g$ be $0$. To the right let it be $0$ at the whole numbers of the list $0;\ 2, 3;\ 5, 6, 7;\ 9, 10, 11, 12;$ and so on, and $1$ at the whole numbers in between, $1, 4, 8, 13, \dots$ Join neighbours by straight lines. Then $g$ is continuous. For each $N$ there are $N$ zeros in a row, with a $1$ after them. The point that starts at the first of them is on the curve at $N$ looks and then leaves it.
:::

A short formula does not help either. Take the rule $(x, y) \mapsto (\frac x2, y)$ and the curve $y = \sin x$, and begin at $x = 2^{N-1}\pi$, $y = 0$. After each jump $x$ is again a multiple of $\pi$, until $\pi$ itself is reached, and that is look number $N$. At the next one $x = \frac\pi2$, and the point has left the curve.

**Order matters.** Let $x$ and $y$ be letters for which $xy$ and $yx$ are different, as with matrices. Then the products are words, and a word is a multiple of another if it contains it as a connected part.

:::try words
Find an infinite list of words in $x$ and $y$ in which none contains an earlier one as a connected part.
+++ A hint
Give each word a mark at the beginning and at the end.
+++ Ours
$xx$, $xyx$, $xyyx$, $xyyyx$ and so on. Each contains exactly two letters $x$, at its two ends. If one of them contained another one, then both letters $x$ of the smaller word would have to be the two ends of the larger one, and the words would be equally long.
:::

So for polynomials in letters that may not be exchanged Hilbert's theorem is false, already with two of them. But if a word may also have gaps, so that $xyx$ contains $xx$, then the ending is back: [in every infinite list some word is contained in a later one with gaps](A:logic.termination.higman). That is a theorem of Graham Higman, 1952.

## Coming back

We asked whether a point *stays* on a curve. To come there often is not enough: the rule $(x, y) \mapsto (y, x)$ brings $(0, 1)$ to the line $x = 0$ at every second look, for ever, and in between it is somewhere else. So let us ask a different question: does a point ever *come* to the curve? It is much harder.

"Always" asks for $p_0 = 0$ and $p_1 = 0$ and so on. "At some time" asks for one *or* the other, and an endless "or" does not become shorter by our laws. With the vessel we could go backwards, because there more was always as good. For points on a curve nothing like that is true. Look at the times at which the point is on the curve. Do they follow a simple pattern at least?

:::try clocktimes
Calculate on a clock $\ell$, where $\ell$ is a prime, with polynomials in one letter $t$. The rule is $(x, y, z) \mapsto ((1 + t)x,\ ty,\ z)$, the start is $(1, 1, 1)$, and the condition is $x - y - z = 0$. At which times $n$ is it satisfied? Begin with $\ell = 2$.
+++ A hint
After $n$ jumps the condition is $(1 + t)^n = t^n + 1$.
+++ Another hint
If $n = \ell^e m$ and $\ell$ does not divide $m$, then $(1 + t)^n = (1 + t^{q})^m$ with $q = \ell^e$.
+++ Ours
The condition is $(1 + t)^n = t^n + 1$. At time $0$ it says $1 = 2$ and is false. Let $n = qm$ with $q = \ell^e$ and $\ell$ no divisor of $m$. On the clock $\ell$ we have $(1 + t)^\ell = 1 + t^\ell$. For the number in front of $t^j$ with $0 < j < \ell$ is $\frac{\ell!}{j!\,(\ell - j)!}$. The prime $\ell$ divides the numerator and not the denominator, so the number is $0$ on the clock. Hence $(1 + t)^q = 1 + t^q$ and $(1 + t)^n = (1 + t^q)^m$.

If $m = 1$, the condition holds. If $m > 1$, the term $m t^q$ occurs in $(1 + t^q)^m$. It is not $0$ on the clock, and it is neither $1$ nor $t^n$. So the condition fails.

The times are $1, \ell, \ell^2, \ell^3, \dots$ For $\ell = 2$ the point is on the plane at the times $1, 2, 4, 8, 16, \dots$, each time after a pause twice as long.
:::

:::piece times
:::

*Choose the clock and let time run.* Each lamp is one moment. It lights up if the condition holds then.

With rational numbers and a rule of the form $ax + by + \cdots$ in each coordinate this cannot happen, whatever the condition $p$ is. For then the degrees of $p_0, p_1, p_2, \dots$ do not grow, so there is a relation $c_0 p_0 + \dots + c_r p_r = 0$ with rational numbers that are not all $0$. Putting in the rule again and again, one gets the same relation for $p_i, \dots, p_{i+r}$. So from some time on each value at the moving point is calculated from a fixed number of earlier ones, always in the same way, and also backwards. For such lists [the times are](A:nt.padic-analysis.skolem) finitely many, together with finitely many rows such as "every third time from the seventh on". That was found by Thoralf Skolem, Kurt Mahler and Christer Lech. But the finitely many exceptions are hard to catch.

# Your turn
@ Where is the list that must end?

:::try powersums
**Sums of powers.** Let $u_1, \dots, u_n$ be real or complex numbers with $u_1^k + \dots + u_n^k = 0$ for $k = 1, 2, \dots, n$. Show that then all sums with larger $k$ are $0$ too, and even that all $u_i$ are $0$.
+++ A hint
Find a rule with $u_1, \dots, u_n$ that multiplies. Which conditions follow from the earlier ones?
+++ Another hint
All $u_i$ are zeros of $(t - u_1) \cdots (t - u_n) = t^n + c_1 t^{n-1} + \dots + c_n$.
+++ Ours
Write $s_k$ for the sum of the $k$-th powers. Each $u_i$ satisfies $u_i^n = -c_1 u_i^{n-1} - \dots - c_n$. Multiply by $u_i^{k-n}$ and add over all $i$. For $k > n$ that gives

$$s_k = -c_1 s_{k-1} - \dots - c_n s_{k-n} .$$

On the right stand $n$ sums with exponents from $1$ on. So if $n$ in a row are $0$, the next one is, and so on for ever. That is a standstill.

For the second part let $w_1, \dots, w_r$ be the *different* values other than $0$ among the $u_i$, and let $w_j$ occur $m_j$ times. Suppose $r \ge 1$. Then $\sum_j m_j w_j\, h(w_j) = 0$ for every polynomial $h$, since it holds for each power $h = t^{k-1}$. Take $h = (t - w_2) \cdots (t - w_r)$. Only $m_1 w_1 h(w_1) = 0$ remains, and none of the three factors is $0$. This cannot be. So $r = 0$.
:::

:::try past
**The past.** Let the rule be reversible, and let a point be on a curve now and at all later looks. Show that it has always been on the curve: also at all earlier times, if one follows the rule backwards. What becomes of this if the rule is not reversible?
+++ A hint
Let $W$ be the set of all points that are on the curve now and at all later looks. Is it closed? Where does the rule send it?
+++ Another hint
You know what a reversible rule does with a closed set that it sends into itself.
+++ Ours
Let $f$ be the rule and $W$ the set of all points with $p_0 = 0$, $p_1 = 0$, $p_2 = 0$ and so on. It is closed. If a point is on the curve now and later, then so is its successor. So $f(W) \subseteq W$, and as $f$ is reversible, $f(W) = W$.

So each point of $W$ comes from a point of $W$, that is, its predecessor lies in $W$ and thus on the curve. The predecessor of this one lies there too, and so on. By our law $N$ looks in a row are enough: if the point is on the curve at all of them, it is there at all times.

Without a way back a point can have no past, or several. The rule $(x, y) \mapsto (0, y)$ sends $(1, 0)$ to $(0, 0)$. From then on the point is on the line $x = 0$ for ever, but it was not there before.
:::

:::try injective
**A substitution that hits everything.** In the polynomials in $x$ and $y$ over a field replace $x$ by a polynomial $f$ and $y$ by a polynomial $g$. Suppose every polynomial can be obtained in this way. Show that then two different polynomials never become the same. In a ring of polynomials in infinitely many unknowns this is false: give an example.
+++ A hint
Look at the polynomials that become $0$ after one substitution, after two, after three.
+++ Another hint
If the ones that become $0$ after $k + 1$ substitutions already do so after $k$, take a polynomial $h$ that becomes $0$ after one, and write it as the result of $k$ substitutions.
+++ Ours
Let $\varphi$ be the substitution, and $K_k$ the set of the polynomials with $\varphi^k(h) = 0$. This is an ideal, and $K_1 \subseteq K_2 \subseteq \cdots$. If each were larger than the one before, one could choose a new polynomial from each, and the list would not end. So $K_{k+1} = K_k$ for some $k$.

Let $\varphi(h) = 0$. Every polynomial can be obtained by one substitution, so also by $k$ of them, one after the other. So $h = \varphi^k(e)$. Then $\varphi^{k+1}(e) = 0$, so $e$ is in $K_{k+1} = K_k$, and $h = \varphi^k(e) = 0$. So only $0$ becomes $0$. If two polynomials become the same, their difference becomes $0$, so they were the same.

With infinitely many unknowns replace $x_1$ by $0$ and $x_{i+1}$ by $x_i$. Every polynomial is obtained, and $x_1$ and $0$ become the same.
:::

:::try chain
**Every length occurs.** Let a number $r \ge 1$ be given. Find a rule and a curve in the plane for which exactly $r$ looks are needed. Then do it with a rule and a condition of degree one in $r$ unknowns.
+++ A hint
For the first part the curve with several factors helps. For the second let the rule push the coordinates on.
+++ Ours
In the real plane take $(x, y) \mapsto (x + 1, y)$ and $y = x(x-1) \cdots (x - r + 2)$, with $r - 1$ factors. For $r = 1$ the product is empty, and the curve is $y = 1$: it is never left, and one look suffices. For $r \ge 2$ the start $(0, 0)$ passes $r - 1$ looks and then leaves. And $r$ looks suffice, for a polynomial of degree $r - 1$ that is not constant does not take the same value at $r$ different places.

With $r$ unknowns take $(x_1, \dots, x_r) \mapsto (x_2, \dots, x_r, x_1)$ and the condition $x_1 = 0$. The looks ask for $x_1 = 0$, then $x_2 = 0$, up to $x_r = 0$, and after that they repeat. The point $(0, \dots, 0, 1)$ passes $r - 1$ looks and fails at the last one.
:::

## Still open

**How many equations?** Finitely many equations are always enough. But how many? Calculate with complex numbers in projective space of dimension three, with four coordinates, where all terms of an equation have the same degree. Are two equations enough for each curve there that is a single piece? Take the curve of the points $(s^4 : s^3t : st^3 : t^4)$. If one calculates in a field that contains a clock $\ell$, with a prime $\ell$, two are enough for it, as Robin Hartshorne showed in 1979. With complex numbers nobody knows.

**Does it ever come there?** Let a starting point with whole coordinates be given, a rule that consists of sums $ax + by + \cdots$ with whole numbers, and a plane $ax + by + \cdots = 0$ of the same kind. All these numbers may be negative. Is there a method that decides in each such case whether the point ever gets to the plane? Until 2026 this was known only up to four coordinates. In December 2026 [proofs for any number of them](https://mathworld.wolfram.com/SkolemProblem.html) were announced. For one of them a second person is reported to have checked a proof written for a computer. Others still wait. So perhaps this question is no longer open.

:::answer 3
**Which lists must come to an end?** Answer for the last time. Say what "new" has to mean, what one learns without knowing when it ends, and where it fails.
:::

:::ours
**Our answer.** Lists of polynomials in finitely many unknowns, with coefficients in a field, in which each entry must be new. Here "new" means: not a sum of earlier entries, each multiplied by any polynomial. Behind it stands something simpler. Whole numbers from $0$ on cannot fall for ever. So in an endless list of points with finitely many such coordinates some point lies above an earlier one. The largest terms carry this over from numbers to polynomials.

From the ending alone a great deal follows. Infinitely many conditions say no more than finitely many. For each rule and each curve there is a number $N$ such that a point that is on the curve at the first $N$ looks stays there for ever. A set of solutions falls into finitely many pieces. And what holds for all sets of solutions can be proved by looking at a smallest one for which it fails.

What one does not get is a useful number. The number of unknowns alone gives no bound. With the degrees there is one, but such numbers can have more digits than anybody could write down. But one can notice when it is over: a look that says nothing new ends the matter for ever.

It can fail if there are infinitely many unknowns, if curves need not come from polynomials, and if the order of the factors matters. And it says something only about "always". Whether something happens at some time is another kind of question.
:::

:::found
- Why finitely many looks in a row tell whether a point stays on a curve for ever
- A test for relations that hold in each round of a program, and with it the sum of the first squares
- Dickson's lemma: the game with crossings always ends
- Hilbert's theorem for polynomials over a field, from the largest terms
- Games with a limit that last longer than anybody could write down in digits
- How one finds all dangerous mixtures, though there are infinitely many
- Closed sets cannot go down for ever, and each consists of finitely many pieces
- A reversible rule never pushes a curve into a part of itself
- A point that is on a plane exactly at the times $1, 2, 4, 8, \dots$
:::
