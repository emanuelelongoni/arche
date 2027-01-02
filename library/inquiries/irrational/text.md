title: Nothing between 0 and 1
question: How does one prove that a number is not a fraction?
design: irrational
needs: whole numbers and powers; the sine and cosine; from the third chapter on a sum with infinitely many terms, the derivative, the integral and the number e
colour: #0b6b3a
form: chapters

# Two rulers
@ How close can two marks come without meeting?

Lay two rulers side by side with their zeros together. One is marked in centimetres, the other in inches. An inch is exactly $2.54$ centimetres. The first inch mark falls between $2$ and $3$, the second just beyond $5$. Go along the rulers and look for places where two marks nearly meet.

:::piece rulers
:::

*Try all four rulers.* The third has the diagonal of a square with side $1$ cm as its unit, and the fourth the circumference of a circle with diameter $1$ cm.

:::try observe
With inches, how near do two marks come before they meet? And with the diagonal? Go as far as you like, and say what is different.
+++ Ours
At $13$ inches the marks are only $0.02$ cm apart, and that is the nearest miss. It never gets better until, at $50$ inches, two marks meet exactly, at $127$ cm. From there everything repeats.

With the diagonal the marks come within $0.17$ at the second mark, $0.071$ at the fifth, $0.029$ at the twelfth, $0.012$ at the twenty-ninth, and $0.005$ at the seventieth. Each time one goes on far enough, a nearer miss turns up, and no two marks have met.
:::

:::answer 0
Is the diagonal, measured in centimetres, a fraction? A first answer, however rough. **How does one prove that a number is not a fraction?**
:::

## What a display cannot say

The diagonal of the square is $\sqrt2$, because its square is $1 + 1$. A calculator shows
$$1.4142135623 .$$
This is a fraction, with the denominator $10^{10}$, and it is not $\sqrt2$. Every display shows a fraction, however many digits it has. So no calculation of digits will ever tell whether the number behind it is one.

Nor does it help that fractions come as near to $\sqrt2$ as one likes. They come as near as one likes to $\frac13$ too: $\frac3{10}, \frac{33}{100}, \frac{333}{1000}$ and so on. The rulers ask something finer. Mark number $q$ of a ruler with the unit $\alpha$ stands at $q\alpha$. If the mark $p$ of the centimetre ruler is next to it, the gap is $|q\alpha - p|$. For $\alpha = \frac13$ the three fractions above belong to the gaps $\left|10 \cdot \frac13 - 3\right|$, $\left|100 \cdot \frac13 - 33\right|$ and $\left|1000 \cdot \frac13 - 333\right|$, and each of them is $\frac13$. Nothing has been gained by the long denominators.

:::try gaps
Let the unit of the second ruler be a fraction, $\alpha = \frac ab$ with whole numbers $a$ and $b \ge 1$. How small can a gap be, if it is not $0$?
+++ A hint
Write $q \cdot \frac ab - p$ as one fraction.
+++ Ours
$q\alpha - p = \frac{qa - pb}b$. The number above is whole. If it is not $0$, its size is at least $1$, because *there is no whole number strictly between $0$ and $1$*. So a gap is $0$ or at least $\frac1b$.

An inch is $\frac{254}{100} = \frac{127}{50}$ cm. So the gaps are multiples of $\frac1{50} = 0.02$, as we saw.
:::

:::law The test of the rulers
Let $\alpha$ be a real number. Suppose that among the numbers $q\alpha - p$ with whole $p$ and $q$ there are some as near to $0$ as one likes, but not $0$. Then $\alpha$ is not a fraction.
:::

It is only the last task, read backwards. But now we know what to look for, and it is not digits. We need whole numbers $p$ and $q$ for which $q\alpha - p$ is very small and *not* $0$. A number that is not a fraction is called *irrational*.

## The first small numbers

For the diagonal the rulers give $\sqrt2 - 1 = 0.414\dots$, then $3 - 2\sqrt2 = 0.171\dots$, then $5\sqrt2 - 7 = 0.071\dots$ Will it go on for ever? One cannot see that by looking.

:::try powers
Multiply $\sqrt2 - 1$ by itself. Do it again. Now prove that $\sqrt2$ is irrational.
+++ A hint
If you multiply two numbers of the form $u + v\sqrt2$, with whole $u$ and $v$, what form has the product?
+++ Another hint
$\sqrt2 - 1$ is less than $\frac12$. So how large is its $k$-th power at most?
+++ Ours
$(\sqrt2 - 1)^2 = 3 - 2\sqrt2$ and $(\sqrt2 - 1)^3 = 5\sqrt2 - 7$. These are the misses that the rulers showed.

In general $(u + v\sqrt2)(s + t\sqrt2) = (us + 2vt) + (ut + vs)\sqrt2$, again with whole numbers. So every power $(\sqrt2 - 1)^k$ has the form $q\sqrt2 - p$ with whole $p$ and $q$. It is positive, and it is less than $\left(\frac12\right)^k$, so it is as small as one likes. By the test, $\sqrt2$ is irrational.
:::

So no mark of the third ruler, except the first, at $0$, will ever meet a centimetre mark. We know it for all marks, and we have looked at a few.

There is a much older proof, which counts how often $2$ divides the two sides of $a^2 = 2b^2$. It is short, and it is about dividing. Ours is about size, and it uses nothing about $2$ except that $\sqrt2 \cdot \sqrt2$ is whole. That will carry it much further.

## Does the test miss anybody?

Perhaps there are irrational numbers that hide from the test, with gaps that never get small.

:::try boxes
Show that there are none. Let $\alpha$ be irrational and $N$ a whole number. Look at the $N + 1$ marks $0, \alpha, 2\alpha, \dots, N\alpha$, and at how far each of them lies beyond the last centimetre mark. Find two marks from which you can make a gap smaller than $\frac1N$.
+++ A hint
Cut the space between $0$ and $1$ into $N$ equal boxes.
+++ Ours
The distances beyond the last centimetre mark are $N + 1$ numbers from $0$ up to, but not including, $1$. In $N$ boxes of the width $\frac1N$ two of them lie in the same box. Let them belong to $i\alpha$ and $j\alpha$ with $i < j$. Then $(j - i)\alpha$ differs from a whole number by less than $\frac1N$. The difference is not $0$, because $\alpha$ is irrational.
:::

This is a theorem of Dirichlet. *Every irrational number gives itself away by small gaps, and no fraction does.* So the test is not one method among many. If a number is irrational, the small numbers $q\alpha - p$ exist, and everything depends on finding enough of them to be sure.

:::read R:dev.nt.approx.convergents.name-for-every-number | How can every number be given a name in whole numbers?
Where do the marks $1, 2, 5, 12, 29, 70$ come from? There you find the best misses for every number, one after the other.
:::

# A pentagon that must not shrink
@ Which other things can be made smaller without end?

The small powers of $\sqrt2 - 1$ came from one trick: a step that makes something smaller and never leaves the numbers $u + v\sqrt2$. Such a step can also be drawn.

Take squared paper, and try to draw a regular pentagon with all five corners on crossings of the lines. It looks as if it should be possible, if only one draws it large enough.

:::piece shrink
:::

*Choose a figure and complete the parallelograms.* Three corners that follow each other, $A$, $B$, $C$, are joined by a fourth point $D = A - B + C$, so that $ABCD$ is a parallelogram.

:::try parallelogram
On squared paper, why is $D$ a crossing if $A$, $B$ and $C$ are? Do this at each corner of a regular pentagon. What figure do the five new points form? Why does it follow that no regular pentagon has its corners on the crossings?
+++ A hint
Do not calculate the new size yet. Only look whether it is smaller. Then do it again.
+++ Ours
Crossings have whole coordinates, and $A - B + C$ is calculated from them by adding and subtracting. So $D$ has whole coordinates too.

If one turns the picture by a fifth of a turn, it looks the same. So the five new points form a regular pentagon again, with the same centre. It is smaller, as the picture shows, and always by the same factor. All its corners are crossings. So one can do the same with it, again and again. After enough steps the pentagon is as small as one likes. But two different crossings are at least $1$ apart. So there was no such pentagon in the beginning.
:::

*This is the proof for $\sqrt2$ once more.* There was a step that shrinks and does not leave a certain stock of things, and in this stock nothing can be arbitrarily small without being nothing.

## Not only on squared paper

What did we use of the paper? Two things.

1. If $A$, $B$, $C$ are points of the paper, then $A - B + C$ is one.
2. There is a distance $d > 0$ such that two different points are never nearer to each other than $d$.

Let us call any set of points with these two properties a *lattice*. It may lie in the plane or in space. The corners of a honeycomb do not form one, but the corners of a pattern of equal triangles do. And the atoms of a crystal repeat themselves along a lattice in space.

:::try factor
Let $P_1, \dots, P_n$ be the corners of a regular $n$-gon, written as arrows from its centre, and let $\varphi$ be the $n$-th part of a full turn. Show that $P_{i-1} + P_{i+1} = 2\cos\varphi \cdot P_i$. By which factor does the figure shrink? For which $n$ does the proof work?
+++ A hint
The arrows $P_{i-1}$ and $P_{i+1}$ lie on both sides of $P_i$ at the same angle $\varphi$. Which part of each of them points in the direction of $P_i$?
+++ Ours
The two arrows are mirror images of each other in the line through $P_i$. The parts across this line cancel. The parts along it are both $\cos\varphi \cdot P_i$. So the new corner is $P_{i-1} - P_i + P_{i+1} = c\,P_i$ with
$$c = 2\cos\varphi - 1 .$$
- For $n = 5$ it is $-0.38\dots$ The pentagon shrinks, and it stands on its head.
- For $n = 7, 8, 9, 12$ it is $0.24\dots$, $0.41\dots$, $0.53\dots$, $0.73\dots$ For all $n \ge 7$ it lies between $0$ and $1$, because $\cos\varphi$ lies between $\frac12$ and $1$.
- For $n = 6$ it is $0$. All new points fall on the centre. That is not a hexagon, and there is no contradiction.
- For $n = 4$ it is $-1$ and for $n = 3$ it is $-2$. Nothing shrinks.

The proof needs a factor whose size is less than $1$ and *not $0$*.
:::

:::law Which polygons fit into a lattice
If the corners of a regular $n$-gon belong to a lattice, in the plane or in space, then $n$ is $3$, $4$ or $6$.
:::

All three occur, in squares and in patterns of triangles. For a crystal this means: if a crystal looks the same after an $n$-th part of a full turn, and not after less, then $n$ is $1$, $2$, $3$, $4$ or $6$. For the turn carries an arrow of the lattice round to the corners of a regular $n$-gon.

On 8 April 1982 Dan Shechtman studied an alloy of aluminium and manganese in an electron microscope, and the pattern that he got had a symmetry of the forbidden kind. It took years until he was believed. The proof is right, and so was he. In such a solid the atoms are well ordered, but they do not repeat themselves along a lattice. The crystallographers then changed their definition of a crystal.

## The number in the pentagon

The factor of the pentagon contains the number $g = 2\cos 72° = 0.618\dots$ Its equation is $g^2 = 1 - g$. (It will follow in a moment.) With that one can multiply as with $\sqrt2$: every power of $g$ is a whole number plus a whole multiple of $g$,
$$g^2 = 1 - g, \quad g^3 = 2g - 1, \quad g^4 = 2 - 3g, \quad g^5 = 5g - 3, \ \dots$$
and the powers tend to $0$. So $g$ is irrational. What does an equation need for this to work?

:::try monic
Let $\alpha$ be a solution of
$$x^d = c_{d-1}x^{d-1} + \dots + c_1x + c_0$$
with whole numbers $c_0, \dots, c_{d-1}$. For example $x^3 = x + 1$. Show that $\alpha$ is a whole number or irrational.
+++ A hint
$\alpha$ itself need not be small. Take a whole number away from it, so that the rest lies between $0$ and $1$. Then take powers of the rest.
+++ Another hint
Every power of $\alpha$ can be written with $1, \alpha, \dots, \alpha^{d-1}$ and whole numbers. If $\alpha = \frac ab$, what is a common denominator of these $d$ numbers?
+++ Ours
Suppose that $\alpha = \frac ab$ is a fraction, with $b \ge 1$, and not whole. Let $m$ be the last whole number below $\alpha$. Then $\beta = \alpha - m$ lies strictly between $0$ and $1$, and its powers tend to $0$.

Multiply out $\beta^k = (\alpha - m)^k$, and replace $\alpha^d$ by the right side of the equation as often as it occurs, beginning with the highest power. Only whole numbers are multiplied and added. So $\beta^k$ is a sum of whole multiples of $1, \alpha, \dots, \alpha^{d-1}$. Each of these is a whole multiple of $\frac1{b^{d-1}}$, and so is $\beta^k$. As it is positive, $\beta^k \ge \frac1{b^{d-1}}$ for every $k$. But the powers tend to $0$. This is a contradiction.
:::

:::law Roots of an equation that begins with 1
If a fraction solves an equation $x^d = c_{d-1}x^{d-1} + \dots + c_0$ with whole coefficients, then it is a whole number.
:::

So $\sqrt n$, $\sqrt[3]n$ and all other roots of whole numbers are whole or irrational, without a word about primes. The equation $x^3 = x + 1$ has a solution $1.3247\dots$ between $1$ and $2$, so it is irrational.

:::try half
The number $\frac12$ solves $2x = 1$. Go through the proof with it. Which step breaks?
+++ Ours
One cannot write $x$ as a whole number, only as $\frac12$. The powers $\frac12, \frac14, \frac18, \dots$ do tend to $0$, but each needs a new denominator. In the proof one common denominator served *all* powers. That was the use of the $1$ in front of $x^d$: one replaces a high power without dividing.
:::

:::read R:dev.nt.whole.powers.which-numbers-are-whole | Which numbers deserve to be called whole?
The solutions of such equations behave in many ways like whole numbers. One can even add and multiply them without leaving their kind.
:::

## Which angles have simple cosines?

The cosine of a sixth of a turn is $\frac12$, of a quarter turn $0$, of a third $-\frac12$. These are the ones that everybody learns. Are there other fractions of a full turn whose cosine is a fraction?

:::try cosines
Let $z_n = 2\cos n\varphi$. Show that $z_{n+1} = z_1z_n - z_{n-1}$. Now let $n\varphi$ be a number of full turns. What equation does $z_1$ satisfy, and what follows?
+++ A hint
For the first part look at the arrows $P_{i-1} + P_{i+1} = 2\cos\varphi \cdot P_i$ again, and at their first coordinates.
+++ Another hint
$z_0 = 2$, $z_2 = z_1^2 - 2$, $z_3 = z_1^3 - 3z_1$. What stands in front of the highest power?
+++ Ours
The rule holds because $\cos(n+1)\varphi + \cos(n-1)\varphi = 2\cos\varphi\cos n\varphi$. That is the sum of the two arrows, seen in the first coordinate.

By the rule, $z_n$ is calculated from $z = z_1$ by a polynomial with whole coefficients that begins with $z^n$. If $n\varphi$ is a number of full turns, then $z_n = 2$. So $z$ solves an equation $z^n + \dots = 2$ of the kind in the last theorem. If $\cos\varphi$ is a fraction, then so is $z$, and it is a whole number. As $z$ lies between $-2$ and $2$, only $-2, -1, 0, 1, 2$ remain.
:::

:::law Simple angles with simple cosines
If $\varphi$ is a fraction of a full turn and $\cos\varphi$ is a fraction, then $\cos\varphi$ is one of $0, \pm\frac12, \pm1$.
:::

For a fifth of a turn, $z_5 = 2$ and also $z_3 = z_2$, because $3\varphi$ and $2\varphi$ add up to a full turn. This is $z^3 - 3z = z^2 - 2$, or $(z - 2)(z^2 + z - 1) = 0$. There is the equation $g^2 = 1 - g$.

Here is a use of it. Five equal regular tetrahedra, placed face against face around a common edge, nearly close. The angle at an edge is about $70.53°$, and five of them leave a gap of $7.36°$. Now let them overlap and go on, around the edge again and again. Will one of them ever stand exactly where the first one stands?

:::try tetra
Decide it. You need the cosine of the angle between two faces.
+++ A hint
Let the tetrahedron stand on one face. The top is above the centre of this face, and the centre divides each height of the triangle in the ratio $1 : 2$.
+++ Ours
Let $h$ be the height of one of the triangles. Cut through the top and through the middle of an edge of the lower face. In the cut one sees the sloping height $h$ and below it the distance $\frac h3$ from the edge to the centre. So the angle has the cosine $\frac13$.

$\frac13$ is not one of the five numbers. So the angle is not a fraction of a full turn, and however often one goes round, no tetrahedron stands exactly where the first one stands.
:::

:::read R:dev.lin.tensors.rings.cube-and-tetrahedron | What changes over a ring?
Can one cut a regular tetrahedron into finitely many pieces with flat faces and build a cube from them? The answer is no, and what decides it is that this angle is not a fraction of a turn.
:::

# What is still missing
@ What if there is no equation?

For the number $e = 2.71828\dots$ we have no equation of the kind that we used. It is given as a sum,
$$e = 1 + \frac1{1!} + \frac1{2!} + \frac1{3!} + \frac1{4!} + \cdots$$
Where shall one find small numbers now? Before we look at $e$, here is a riddle about sums.

$$A = \frac12 + \frac14 + \frac1{16} + \frac1{256} + \frac1{65536} + \cdots$$
$$B = \frac12 + \frac13 + \frac17 + \frac1{43} + \frac1{1807} + \cdots$$

In the first sum each denominator is the square of the one before. In the second each denominator $a$ is followed by $a^2 - a + 1$, which is nearly the square. Both sums race to their values. After six terms less than $10^{-12}$ is missing. *One of the two numbers is a fraction. Which one?*

:::try riddle
Calculate the first partial sums of $B$ as fractions, and look at what is missing to a simple number.
+++ Ours
$\frac12 + \frac13 = \frac56$, then $\frac56 + \frac17 = \frac{41}{42}$, then $\frac{41}{42} + \frac1{43} = \frac{1805}{1806}$. Each time one unit of the last denominator is missing to $1$. The next term is $\frac1{D+1}$ when the denominator is $D$, and
$$1 - \frac1D + \frac1{D+1} = 1 - \frac1{D(D+1)} .$$
So it goes on in the same way, and $B = 1$.
:::

So speed proves nothing. $B$ is as fast as one could wish, and it is $1$. What about $A$?

A partial sum is a fraction $\frac pq$, and a rest is missing. The test does not ask how small the rest is. It asks about $q\alpha - p$, which is $q$ *times the rest*. For $B$ this product is $1$, at every step. It never becomes smaller.

:::piece tails
:::

*Go forward in each of the sums.* Each point shows a rest, multiplied by the denominator.

:::try suma
Show that $A$ is irrational.
+++ A hint
Let $\frac1Q$ be the last term that you have added. What is a common denominator of the partial sum? How large is the rest, compared with $\frac1{Q^2}$?
+++ Ours
All earlier denominators divide $Q$, so $Q$ is a common denominator. The rest is $\frac1{Q^2} + \frac1{Q^4} + \frac1{Q^8} + \cdots$, less than $\frac2{Q^2}$. So $Q$ times the rest is positive and less than $\frac2Q$, and $Q$ grows beyond all bounds. By the test, $A$ is irrational.
:::

## The rest of e

:::try rest
Now take $e$ and stop after the term $\frac1{n!}$. What is a common denominator? How large is the rest, multiplied by it? Conclude.
+++ A hint
$n!\left(\frac1{(n+1)!} + \frac1{(n+2)!} + \cdots\right) = \frac1{n+1} + \frac1{(n+1)(n+2)} + \cdots$. Compare it with a sum of powers of $\frac1{n+1}$.
+++ Ours
All of $1!, 2!, \dots, n!$ divide $n!$. The rest, multiplied by $n!$, is
$$t_n = \frac1{n+1} + \frac1{(n+1)(n+2)} + \cdots < \frac1{n+1} + \frac1{(n+1)^2} + \cdots = \frac1n .$$
It is positive, and it tends to $0$. It has the form $n!\,e - p$ with a whole number $p$. So $e$ is irrational.
:::

This is much slower than $A$ and $B$. After six terms of the sum for $e$ more than a thousandth is missing. But its denominators grow more slowly too, and only the race between the two counts.

## The square of e

Is $e^2$ irrational? It could be that the square of an irrational number is a fraction. $\sqrt2$ is one of those. So $e^2$ needs its own proof.

$$e^2 = 1 + \frac2{1!} + \frac4{2!} + \frac8{3!} + \cdots$$

One stops after $\frac{2^n}{n!}$ and multiplies the rest by $n!$. For $n = 1, 2, 3, 4, 5, 6$ this gives
$$4.4,\quad 4.8,\quad 6.3,\quad 9.3,\quad 14.7,\quad 24.1 .$$
It grows. The powers of $2$ in the numerators spoil everything. Joseph Liouville proved in 1840 that $e^2$ is irrational all the same. Here is a way to do it. Do not ask about $e^2$, but about $e$ and $\frac1e$ together. The sum for $\frac1e$ has the same denominators,
$$\frac1e = 1 - \frac1{1!} + \frac1{2!} - \frac1{3!} + \cdots$$

:::try quadratic
Let $a$, $b$, $c$ be whole numbers with $a\,e^2 + b\,e + c = 0$. Show that all three are $0$. Why does it follow that $e^2$ is irrational?
+++ A hint
Divide by $e$. Multiply $a\,e + b + \frac ce = 0$ by $n!$, and throw away everything that is whole.
+++ Another hint
What remains is $a$ times the rest of $e$ and $c$ times the rest of $\frac1e$. The second changes its sign from one $n$ to the next. You can choose $n$. A small whole number is $0$. What do you gain from that?
+++ Ours
As above, $n!\,e$ is a whole number plus $t_n$ with $0 < t_n < \frac1n$. In the same way $\frac{n!}e$ is a whole number plus $\pm s_n$ with
$$s_n = \frac1{n+1} - \frac1{(n+1)(n+2)} + \cdots, \qquad 0 < s_n < \frac1{n+1} .$$
The sign is $+$ when $n$ is odd and $-$ when $n$ is even.

So $a\,t_n \pm c\,s_n$ is a whole number. Its size is at most $\frac{|a| + |c|}n$, which is less than $1$ for large $n$. So it is $0$ for all large $n$. Now choose $n$ odd if $a$ and $c$ have the same sign, and even if they have different signs. Then the two parts do not work against each other, and their sum can be $0$ only if both are. So $a = 0$ and $c = 0$, and then $b = 0$.

If $e^2 = \frac uv$, then $v\,e^2 + 0 \cdot e - u = 0$, which we have just excluded.
:::

Look at what happened there. The number was whole and small, and that was not yet a contradiction, for *$0$ is a small whole number too*. We needed a second thought in order to know that it was not $0$. Here a change of sign did it. It will not always be so cheap.

:::try cube
Try $e^3$ in the same way. How large is the rest, multiplied by $n!$?
+++ Ours
The first term of the rest is already $\frac{3^{n+1}}{(n+1)!}$, and $n!$ times this is $\frac{3^{n+1}}{n+1}$. For $n = 1, 2, 3, 4, 5, 6$ the whole rest gives
$$16.1,\quad 23.2,\quad 42.5,\quad 89.1,\quad 202,\quad 485 .$$
The trick with $\frac1e$ does not help, because the powers of $3$ stay. The sum for $e^3$ is a good way to calculate it, and it says nothing about whether $e^3$ is a fraction. One must find other fractions.
:::

:::answer 1
You have three ways to small numbers now: powers, shrinking figures and the rests of sums. **How does one prove that a number is not a fraction?** What do they have in common, and what can go wrong?
:::

# An area that should be whole
@ Where does one find better fractions?

Here is a small area:
$$\int_0^1 x(1-x)\,e^x\,dx = 3 - e = 0.28\dots$$
And here are three others, with the hump $x(1-x)$ made flatter and flatter:
$$\int_0^1 \frac{x^2(1-x)^2}{2!}\,e^x\,dx = 7e - 19 = 0.028\dots$$
$$\int_0^1 \frac{x^3(1-x)^3}{3!}\,e^x\,dx = 193 - 71e = 0.0020\dots$$
$$\int_0^1 \frac{x^4(1-x)^4}{4!}\,e^x\,dx = 1001e - 2721 = 0.00011\dots$$
These are gaps between our rulers, if $e$ is the unit of the second one, and very small ones. With the sum for $e$ one would have to go beyond the term $\frac1{9000!}$ to get a gap as small as the last one. Here the mark is number $1001$.

Nobody would have guessed that such areas are made of whole numbers and $e$. If we understand why, we can perhaps make others.

## The hump

For $n \ge 1$ let
$$h(x) = \frac{x^n(1-x)^n}{n!} .$$

:::try ends
$h$ has the large denominator $n!$. And yet all its derivatives, of every order, are *whole numbers* at $x = 0$ and at $x = 1$. Prove it.
+++ A hint
Multiply out: $n!\,h(x)$ is a sum of whole multiples of $x^n, x^{n+1}, \dots, x^{2n}$. What is the $j$-th derivative of $x^m$ at $0$?
+++ Ours
The $j$-th derivative of $x^m$ at $0$ is $m!$ if $j = m$, and otherwise $0$. So the $j$-th derivative of $h$ at $0$ is $0$ for $j < n$ and for $j > 2n$. For $n \le j \le 2n$ it is a whole multiple of $\frac{j!}{n!}$, and that is whole because $j \ge n$.

At $1$ it is the same, because $h(1 - x) = h(x)$. The derivatives there are those at $0$, up to the sign.
:::

The hump is flat at both ends: $h$ and its first $n - 1$ derivatives are $0$ there. When something is left after that, differentiating has already produced enough factors to pay for the $n!$ below.

:::try primitive
Let $s \geq 1$ be a whole number. Find a polynomial $G$ with $\left(G(x)\,e^{sx}\right)' = s^{2n+1}\,h(x)\,e^{sx}$. Conclude that $s^{2n+1}\int_0^1 h(x)\,e^{sx}\,dx$ has the form $u\,e^s - v$ with whole numbers $u$ and $v$.
+++ A hint
One needs $G' + s\,G = s^{2n+1}h$. Begin with $G = s^{2n}h$. What is wrong with it, and what repairs it?
+++ Ours
With $s^{2n}h$ there is an $s^{2n}h'$ too much. Take away $s^{2n-1}h'$. Then there is an $s^{2n-1}h''$ too much, on the other side, and so on. As $h$ has the degree $2n$, it ends:
$$G = s^{2n}h - s^{2n-1}h' + s^{2n-2}h'' - \dots + h^{(2n)} .$$
So the integral is $G(1)\,e^s - G(0)$. By the last task $G(0)$ and $G(1)$ are whole.
:::

Now everything is ready. One only has to ask how large the area is.

:::try small
Show that $e^s$ is irrational for every whole $s \ge 1$. Then show it for $e^r$, for every fraction $r \neq 0$.
+++ A hint
Between $0$ and $1$ the hump is positive and at most $\frac1{n!}$. What is the size of $\frac{c^n}{n!}$, for a fixed $c$ and a large $n$?
+++ Ours
The number $s^{2n+1}\int_0^1 h(x)\,e^{sx}\,dx$ is positive, because $h$ is positive between $0$ and $1$. It is at most $s^{2n+1}\frac{e^s}{n!} = s\,e^s \cdot \frac{(s^2)^n}{n!}$. For a fixed $c$ the numbers $\frac{c^n}{n!}$ tend to $0$, because from $n \ge 2c$ on, each is at most half of the one before. So there are numbers $u\,e^s - v$ as near to $0$ as one likes, and not $0$. By the test, $e^s$ is irrational.

Let $r = \frac st$ with whole $s \ne 0$ and $t \geq 1$. If $e^r$ were a fraction, then so would be its $t$-th power $e^s$, and also $e^{-s}$. One of the two we have excluded.
:::

:::law Powers of e
If $r$ is a fraction and not $0$, then $e^r$ is irrational. If $r > 0$ is a fraction and not $1$, then $\ln r$ is irrational.
:::

The second part is the first one, read backwards: if $\ln r$ were a fraction, and it is not $0$, then $r = e^{\ln r}$ would be irrational. So $\ln 2$ and $\ln 10$ are done as well.

For $e^3$ the numbers are in no hurry. For $n = 1$ to $10$ they are $25$, $21$, $13$, $6.5$, $2.6$, $0.89$, $0.26$, $0.070$, $0.016$ and $0.0035$. At the beginning the powers $3^{2n+1}$ are stronger. In the end the factorial wins, and this time it is on our side.

## The circle

In the whole argument, what did we use of $e^x$? That it comes back when one differentiates. There is another function that comes back, after two steps: $(\sin \pi x)'' = -\pi^2\sin\pi x$. And it is $0$ at both ends of our interval.

:::try pisquared
Suppose that $\pi^2 = \frac ab$ with whole numbers $a, b \ge 1$. Look at the area
$$I_n = \pi\,a^n \int_0^1 h(x)\sin \pi x\,dx .$$
Show that it is a whole number for every $n \ge 1$. What is wrong with that?
+++ A hint
As before, look for a polynomial $G$, but let it lose *two* derivatives at each step. Try $\left(G'\sin\pi x - \pi G\cos\pi x\right)'$.
+++ Another hint
$\left(G'\sin\pi x - \pi G\cos\pi x\right)' = (G'' + \pi^2G)\sin\pi x$. Choose $G$ so that $G'' + \pi^2G$ is a multiple of $h$. Then multiply by a power of $b$ to make the powers of $\pi^2$ whole.
+++ Ours
Let
$$G = b^n\bigl(\pi^{2n}h - \pi^{2n-2}h'' + \dots \pm h^{(2n)}\bigr) .$$
In $G'' + \pi^2G$ everything cancels except $b^n\pi^{2n+2}h = \pi^2a^n\,h$. So
$$\pi^2a^n\int_0^1 h(x)\sin\pi x\,dx = \Bigl[G'\sin\pi x - \pi G\cos\pi x\Bigr]_0^1 = \pi\,\bigl(G(0) + G(1)\bigr),$$
and $I_n = G(0) + G(1)$. The numbers $b^n\pi^{2k} = a^kb^{n-k}$ are whole for $k \le n$, and the derivatives of $h$ at the ends are whole. So $I_n$ is whole.

But $0 < I_n \le \pi\,\frac{a^n}{n!}$, and this is less than $1$ when $n$ is large. There is no such whole number. So $\pi^2$ is not a fraction.
:::

:::law The circle
$\pi^2$ is irrational, and so is $\pi$.
:::

If $\pi$ were a fraction, its square would be one too. Notice how the proof is built. The false claim, $\pi^2 = \frac ab$, supplies the numbers $a$ and $b$ from which its own refutation is made. You can watch it.

:::piece refute
:::

*Choose a claim, and raise $n$.* At first the area and the whole number that it ought to be agree quite well, because the claim is nearly true. Then they part.

:::try claim
How large must $n$ be to refute $\pi^2 = 10$? And $\pi = \frac{22}7$, that is, $\pi^2 = \frac{484}{49}$? Which false claims live longest?
+++ Ours
For $10$ one needs $n = 5$. The area is $0.86$, and it would have to be a whole number. For $\frac{484}{49}$ one needs $n = 324$. Until then the area is at least $1$, though it need not be near a whole number.

What counts is the size of $a$, because $\frac{(a/4)^n}{n!}$ has to become small. (The hump is at most $\frac1{4^n\,n!}$ high.) So a claim with large numbers takes longer to refute, whether it is good or bad. But every claim has its $n$.
:::

Johann Heinrich Lambert was the first to prove that $\pi$ is irrational, in the 1760s, with a fraction that contains infinitely many fractions. The way through a hump goes back to Charles Hermite, and in 1947 Ivan Niven brought the proof for $\pi$ into one page.

:::read R:dev.ana.integral.fundamental-one.broken-milometer | Why are area and slope inverse to each other?
All these areas were found by guessing a function and differentiating it. Open this if you want to see why that is allowed.
:::

# Too close
@ Is there a number that solves no equation at all?

We know now that $e$, $e^2$, $e^3$ are irrational, one by one. But perhaps a mixture of them is not. A small search finds
$$8e^2 - 28e + 17 = 0.00056\dots$$
That is not $0$. Could some other mixture be exactly $0$? Then $e$ would be a root, as $\sqrt2$ is, only a more complicated one.

A number is called *algebraic* if it solves an equation
$$a_dx^d + \dots + a_1x + a_0 = 0$$
with whole coefficients that are not all $0$. All fractions are algebraic, and so are $\sqrt2$ and the solution of $x^3 = x + 1$. The others are called *transcendental*. Is there any such number? One would have to show that it fails infinitely many equations at once.

Joseph Liouville found some in 1844. His idea was to turn our test round.

## Keep your distance

So far, small numbers $q\alpha - p$ have proved something about $\alpha$. Now let $\alpha$ be known, and ask what it forbids to the fractions. Take $\sqrt2$.

:::try distance
Let $\frac pq$ be any fraction, with $q \ge 1$. Show that $|p^2 - 2q^2| \ge 1$. Conclude that
$$\left|\sqrt2 - \frac pq\right| \ge \frac1{4q^2} .$$
+++ A hint
$p^2 - 2q^2$ is a whole number. Why is it not $0$? Then use $p^2 - 2q^2 = (p - \sqrt2\,q)(p + \sqrt2\,q)$.
+++ Ours
If $p^2 = 2q^2$, then $\sqrt2$ would be a fraction. So the whole number $p^2 - 2q^2$ is not $0$, and its size is at least $1$.

If $\frac pq$ is negative, $0$, or larger than $2$, it is more than $\frac12$ away from $\sqrt2$, and there is nothing to show. Otherwise divide $1 \le |p - \sqrt2\,q|\,(p + \sqrt2\,q)$ by $q^2$:
$$\frac1{q^2} \le \left|\frac pq - \sqrt2\right|\left(\frac pq + \sqrt2\right) \le 4\left|\frac pq - \sqrt2\right| .$$
:::

So $\sqrt2$ keeps its distance from all fractions. The fractions come near, but each has to pay with its denominator. In place of $p^2 - 2q^2$ one can use any equation.

:::law Liouville's theorem
Let $\alpha$ be irrational and a solution of $f(x) = a_dx^d + \dots + a_0 = 0$ with whole coefficients, not all $0$, and $d \ge 1$. Then there is a number $c > 0$ such that for all fractions $\frac pq$ with $q \geq 1$
$$\left|\alpha - \frac pq\right| \ge \frac c{q^d} .$$
:::

:::try liouville
Prove it. What takes the place of the whole number $p^2 - 2q^2$?
+++ A hint
Multiply $f\left(\frac pq\right)$ by $q^d$.
+++ Another hint
$f(\alpha) = 0$. So $f\left(\frac pq\right)$ is the difference of two values of $f$, and the mean value theorem compares it with the distance of the two places. And if $f\left(\frac pq\right)$ is $0$? How many zeros has $f$?
+++ Ours
$f$ has finitely many zeros. None that is a fraction is equal to $\alpha$. So there is an $r$ with $0 < r \le 1$ such that no fraction nearer to $\alpha$ than $r$ is a zero of $f$. Let $M > 0$ be a number with $|f'(x)| \le M$ for all $x$ at a distance of at most $1$ from $\alpha$.

Let $\frac pq$ be nearer to $\alpha$ than $r$. The number $q^df\left(\frac pq\right) = a_dp^d + a_{d-1}p^{d-1}q + \dots + a_0q^d$ is whole and not $0$. So $\left|f\left(\frac pq\right)\right| \ge \frac1{q^d}$. By the mean value theorem
$$\frac1{q^d} \le \left|f\left(\tfrac pq\right) - f(\alpha)\right| \le M\left|\tfrac pq - \alpha\right| .$$
If $\frac pq$ is not nearer than $r$, the distance is at least $r \ge \frac r{q^d}$. So $c$ can be the smaller one of $r$ and $\frac1M$.
:::

:::read R:dev.ana.deriv.mean-value.two-cameras | The mean value theorem
It turns a bound for the slope into a bound for the difference of two values.
:::

## A number that breaks the rule

Now one can *build* a transcendental number. One only has to make a number that fractions approach too well.

:::try build
Let
$$L = \frac1{10^{1!}} + \frac1{10^{2!}} + \frac1{10^{3!}} + \cdots = 0.110001000000000000000001000\dots$$
There is a $1$ at the places $1, 2, 6, 24, 120, \dots$, and $0$ everywhere else. Show that $L$ is transcendental.
+++ A hint
Cut the sum after $\frac1{10^{n!}}$. What is the denominator? How large is the error?
+++ Another hint
Liouville's theorem speaks of irrational numbers. So show first that $L$ is one.
+++ Ours
The partial sum is $\frac pq$ with $q = 10^{n!}$. The rest is positive and less than $\frac2{10^{(n+1)!}} = \frac2{q^{n+1}}$.

$L$ is irrational, because $q$ times the rest is less than $\frac2{q^n}$, and this tends to $0$. If $L$ solved an equation of degree $d$, there would be a $c > 0$ with $\frac c{q^d} < \frac2{q^{n+1}}$ for all these $q$. So $c < 2q^{d - n - 1}$ for every $n$. But the right side tends to $0$ as $n$ grows. So $L$ solves no such equation.
:::

One can do more. The digits of $\sqrt2$ look quite disorderly. Deal them out to two players in blocks. The first gets the place $1$, the second the places $2$ to $5$, the first the places $6$ to $23$, the second the places $24$ to $119$, and so on. Each block begins at a factorial. Where a player gets no digit, they write $0$.

:::piece combs
:::

:::try sum
Let $u$ and $v$ be the numbers of the two players, so that $u + v = \sqrt2$. (The $1$ before the point goes to $u$.) Show that both are transcendental.
+++ A hint
Cut a player's number at the end of one of their blocks, and look at the zeros that follow.
+++ Another hint
Show first: each of the two numbers is a fraction *or* transcendental. Then ask what happens if one of them is a fraction.
+++ Ours
Let a block of $u$ end at the place $m = (k+1)! - 1$. Then zeros follow up to the place $(k+2)! - 1$, and this is at least $(k+2)\,m$. So $u$ cut after the place $m$ is a fraction with the denominator $q = 10^m$ and an error of at most $\frac1{q^{k+2}}$. This happens for arbitrarily large $k$. If $u$ is irrational, then by Liouville's theorem it solves no equation, for an equation of degree $d$ would demand errors of at least $\frac c{q^d}$. The same holds for $v$.

Suppose now that $u$ is a fraction. Then $v = \sqrt2 - u$ is irrational, and it is algebraic, because $(v + u)^2 = 2$. This we have just excluded. In the same way $v$ is not a fraction. So both are transcendental.
:::

*Two numbers that solve no equation have a sum that solves $x^2 = 2$.* In 1962 Paul Erdős proved that *every* real number is a sum of two numbers of this kind, which fractions approach faster than any power of the denominator allows.

And $e$? One could hope that it is caught in the same way. It is not. [No fraction $\frac pq$ comes as near to $e$](A:nt.continued-fractions.e-distance) as $\frac1{4q^3}$.

For a fraction that misses an irrational number by less than $\frac1{2q^2}$ is [one of its best fractions](A:nt.units.half-square). Their denominators are $q_0 = 1$, $q_1 = a_1$ and $q_{k+1} = a_{k+1}q_k + q_{k-1}$, with whole numbers $a_k \ge 1$ that depend on the number, and [the best fraction with the denominator $q_k$ misses](A:nt.approx.convergents) by more than $\frac1{q_k(q_{k+1} + q_k)}$, so by more than $\frac1{(a_{k+1} + 2)\,q_k^2}$. For $e$ [these numbers are known](A:nt.continued-fractions.e): $a_1, a_2, \dots$ are $1, 2, 1, 1, 4, 1, 1, 6, 1, 1, 8, \dots$ So $a_k \le k$, while $q_k \ge k$. Hence $a_{k+1} + 2 \le k + 3 \le 4q_k$, also for $k = 0$, and the best fractions miss by more than $\frac1{4q_k^3}$. All others miss by at least $\frac1{2q^2}$, which is more than $\frac1{4q^3}$.

A number that comes too close is transcendental, but a transcendental number need not come close. For $e$ one needs something else.

# One denominator for all
@ Can the powers of e cancel each other?

We want to show that no equation
$$a_0 + a_1e + a_2e^2 + \dots + a_me^m = 0$$
with whole coefficients is true, unless they are all $0$. We have excellent fractions for each single power. Let us try with them:
$$1001\,e - 2721 = 0.00011\dots, \qquad 576\,e^2 - 4256 = 0.096\dots$$

:::try common
Use these two in order to refute $8e^2 - 28e + 17 = 0$. What goes wrong?
+++ Ours
One has to multiply the equation by one whole number that serves both powers. With $576 \cdot 1001$ the errors are multiplied too. For $e$ one gets $576 \cdot 0.00011 = 0.064$, but for $e^2$ it is $1001 \cdot 0.096 = 96$. That is not small. The two fractions are good, each for itself. Together they are useless.
:::

So we need *one* denominator for all powers. Here is one for $e$ and $e^2$:
$$\frac{17049}{6272} = 2.71827\dots, \qquad \frac{46344}{6272} = 7.38903\dots$$
Put the three numbers $6272$, $17049$, $46344$ in the place of $1$, $e$, $e^2$:
$$17 \cdot 6272 - 28 \cdot 17049 + 8 \cdot 46344 = 4 .$$

:::try four
Suppose that $8e^2 - 28e + 17$ were $0$. How large could this whole number be at most? You may use $|6272\,e - 17049| < 0.064$ and $|6272\,e^2 - 46344| < 0.16$.
+++ A hint
Multiply the equation by $6272$ and subtract.
+++ Ours
We would have $17 \cdot 6272 - 28 \cdot 6272\,e + 8 \cdot 6272\,e^2 = 0$. Subtract this from the line above. What is left is
$$28\,(6272\,e - 17049) - 8\,(6272\,e^2 - 46344),$$
and its size is less than $28 \cdot 0.064 + 8 \cdot 0.16 = 3.08$. But it is $4$. So the equation is false. We have refuted it with whole numbers and two estimates, and without calculating how large $8e^2 - 28e + 17$ is.
:::

For the general proof we need such numbers for every equation, and a reason why the whole number that comes out is never $0$.

## Where the three numbers come from

:::try identity
Let $f$ be a polynomial, and $F = f + f' + f'' + \cdots$, the sum of all its derivatives. Show that
$$e^kF(0) - F(k) = e^k\int_0^k f(x)\,e^{-x}\,dx .$$
+++ A hint
Differentiate $F(x)\,e^{-x}$.
+++ Ours
$F' = F - f$. So $\left(F(x)\,e^{-x}\right)' = (F' - F)\,e^{-x} = -f(x)\,e^{-x}$. Integrate from $0$ to $k$: $F(0) - F(k)\,e^{-k} = \int_0^kf(x)\,e^{-x}\,dx$. Now multiply by $e^k$.
:::

It is the same calculation as with the hump. What is new is that the end $k$ is free, and $F(0)$ does not depend on it. *So $F(0)$ is the one denominator, and $F(1), F(2), \dots, F(m)$ are the numerators for $e, e^2, \dots, e^m$.* Now suppose that $a_0 + a_1e + \dots + a_me^m = 0$, and let
$$S = a_0F(0) + a_1F(1) + \dots + a_mF(m) .$$
If one puts $F(k) = e^kF(0) - (\text{the integral})$ into $S$, the parts with $F(0)$ add up to $0$, by the equation. Only the integrals are left:
$$S = -\sum_{k=1}^m a_k\,e^k\int_0^k f(x)\,e^{-x}\,dx .$$

We have to choose $f$ so that three things hold. $S$ is whole. $S$ is small. And $S$ is not $0$.

## Not zero

The first two we know how to do. The third is the hard one. With a single power the area was positive, and so it was not $0$. Here the $a_k$ have different signs, and the parts could cancel. Being small does not help either. We need a property that $0$ does not have, and that one can see without knowing the size. *$0$ is divisible by every prime.*

:::try prime
Let $p$ be a prime. Find a polynomial $f$ such that $F(1), \dots, F(m)$ are whole and divisible by $p$, and $F(0)$ is whole and *not* divisible by $p$, when $p$ is large enough. Think of the hump, and of what its derivatives were at the ends.
+++ A hint
If $f$ contains the factor $(x - k)^p$ and is divided by $(p-1)!$, what can you say about the derivatives at $k$?
+++ Another hint
At $0$ take the factor $x^{p-1}$ in place of $x^p$. Which single derivative is then different from all others?
+++ Ours
Let
$$f(x) = \frac{x^{p-1}(x-1)^p(x-2)^p\cdots(x-m)^p}{(p-1)!} .$$
Take $k$ from $1$ to $m$. Written in powers of $x - k$, the polynomial $(p-1)!\,f$ has whole coefficients and begins with $(x-k)^p$ or later. So the $j$-th derivative of $f$ at $k$ is $0$ for $j < p$, and for $j \ge p$ it is a whole multiple of $\frac{j!}{(p-1)!}$, which is divisible by $p$. So $p$ divides $F(k)$.

At $0$ the powers begin with $x^{p-1}$. The derivatives of the order $p$ and higher are divisible by $p$, as before. But the derivative of the order $p - 1$ is the coefficient of $x^{p-1}$ in $(p-1)!\,f$, and that is $\bigl((-1)(-2)\cdots(-m)\bigr)^p = \pm(m!)^p$. If $p > m$, it is not divisible by $p$. So $F(0)$ is not divisible by $p$.
:::

For $m = 2$ and $p = 3$ this gives the three numbers from above, $6272$, $17049$, $46344$. The last two are divisible by $3$, and the first is not. So one could have known without calculating that $17 \cdot 6272 - 28 \cdot 17049 + 8 \cdot 46344$ is not $0$.

:::law Hermite's theorem
The number $e$ is transcendental.
:::

*Proof.* Suppose that $a_0 + a_1e + \dots + a_me^m = 0$ with whole numbers that are not all $0$. Divide by a power of $e$, so that $a_0 \neq 0$. Then $m \ge 1$, since for $m = 0$ the equation would say $a_0 = 0$. Take a prime $p$ that is larger than $m$ and larger than $|a_0|$, and the polynomial $f$ from the last task. All terms of $S$ are whole. All except $a_0F(0)$ are divisible by $p$, and that one is not. So $S$ is not divisible by $p$. In particular it is not $0$, and $|S| \ge 1$.

On the other hand, for $0 \le x \le m$ none of the factors $x, x - 1, \dots, x - m$ is larger than $m$ in size. So $|f(x)| \le \frac{m^{(m+1)p}}{(p-1)!}$, and
$$|S| \le \bigl(|a_1|\,e + 2\,|a_2|\,e^2 + \dots + m\,|a_m|\,e^m\bigr)\,\frac{m^{(m+1)p}}{(p-1)!} .$$
The bracket does not depend on $p$. The fraction is a constant times $\frac{C^{p-1}}{(p-1)!}$ with $C = m^{m+1}$, and it tends to $0$. There are primes as large as one likes. So for some of them $|S| < 1$. That is a contradiction. $\square$

:::piece equation
:::

*Write down an equation for $e$, as good as you can find one, and choose a prime.*

:::try refuteyours
Try $x^2 - 3x + 1 = 0$, then $8x^2 - 28x + 17 = 0$, then an equation of your own. Why does the prime $2$ fail to refute $8x^2 - 28x + 17 = 0$? What would one need for an equation that is nearly true?
+++ Ours
With $p = 2$ the numbers are $34$, $92$, $250$, and $17 \cdot 34 - 28 \cdot 92 + 8 \cdot 250 = 2$. If the equation were true, the size could be up to $28 \cdot 0.43 + 8 \cdot 1.23$, about $22$. So $2$ is no contradiction. The errors are still too large. With $p = 3$ they are small enough.

If an equation is nearly true, then $S$ is small compared with $F(0)$, and one needs a larger prime. But every equation has its prime.
:::

## The circle cannot be squared

Charles Hermite published his proof in 1873. In 1882 Ferdinand von Lindemann showed with similar methods that $\pi$ is transcendental too. This settled a very old question. Can one draw, with straightedge and compass alone, a square as large as a given circle? For the radius $1$ its side would be $\sqrt\pi$. Each new point of such a drawing is found by an equation of degree one or two over those before, and so every length that one can draw is algebraic. If $\sqrt\pi$ were algebraic, $\pi$ would be too. So the drawing does not exist.

What was still missing in 1873? The bridge from $e$ to $\pi$ is the equation $e^{i\pi} + 1 = 0$. So one needs Hermite's proof for exponents that are not whole numbers, but algebraic. Take the exponent $\sqrt2$, and give $f$ the factor $(x^2 - 2)^p$. Then $F(\sqrt2)$ has the form $u + v\sqrt2$ with whole $u$ and $v$, and we have seen at the very beginning that such numbers can be as small as one likes without being $0$. The floor under the proof is gone. The cure is to take $\sqrt2$ and $-\sqrt2$ together, for
$$F(\sqrt2) + F(-\sqrt2) = 2u$$
is whole again. With this idea, applied to all solutions of an equation at once, [Lindemann's theorem can be proved](A:nt.transc.lindemann-weierstrass).

:::read R:dev.fld.extensions.algebraic-elements.sum-of-two-roots | Why does the sum of two roots satisfy an equation too?
We used that sums, products and square roots of algebraic numbers are algebraic. There you find the reason.
:::

:::answer 2
Once a number was whole, small and not $0$ because an area was positive, and once because a prime did not divide it. **How does one prove that a number is not a fraction?** Which of the parts is the hard one, and what can one do about it?
:::

# What denominators cost
@ Where does the method stop?

It looks as if one could now prove anything of this kind. Take the area under some function, make the function flat with a hump, and wait until the area is small. Let us try it on a number that we know to be irrational, in order to see how the method behaves:
$$\ln 2 = \int_0^1 \frac{dx}{1+x} = 1 - \frac12 + \frac13 - \frac14 + \cdots$$
There is one difference. When one integrates $x^k$ from $0$ to $1$, one gets $\frac1{k+1}$. So there will be fractions, with many different denominators, and one has to clear them. The number that clears $1, \frac12, \dots, \frac1n$ is the least common multiple
$$d_n = \operatorname{lcm}(1, 2, \dots, n) .$$
For $n = 1$ to $10$ it is $1, 2, 6, 12, 60, 60, 420, 840, 2520, 2520$. *The area must be so small that it stays small after it has been multiplied by such a number.* So the question is how large $d_n$ is.

## The price

There is a surprising way to find out. Use the method itself.

:::try nair
Look at the area under the hump alone,
$$\int_0^1 x^n(1-x)^n\,dx .$$
Show that it becomes a whole number when one multiplies it by $d_{2n+1}$. What does this say about $d_{2n+1}$?
+++ A hint
Multiply out $(1-x)^n$. Which denominators appear?
+++ Another hint
The product is whole and positive, so it is at least $1$. And how large can $x(1-x)$ be?
+++ Ours
$x^n(1-x)^n$ is a sum of whole multiples of $x^n, \dots, x^{2n}$. So the area is a sum of whole multiples of $\frac1{n+1}, \dots, \frac1{2n+1}$, and $d_{2n+1}$ clears them all. The product is whole. It is positive, because the function is positive inside. So it is at least $1$.

But $x(1-x)$ is at most $\frac14$, so the area is at most $\frac1{4^n}$. So $1 \le d_{2n+1} \cdot \frac1{4^n}$.
:::

:::law The least common multiple is large
For every $n \ge 1$ the least common multiple of $1, 2, \dots, 2n+1$ is at least $4^n$.
:::

This time nothing was assumed in order to be refuted. The same gap between $0$ and $1$ that showed that $\pi$ is not a fraction now shows that a number is *large*. And it is a number that is made of primes.

:::try many
Let there be exactly $r$ primes up to $N$. Show that $d_N \le N^r$. What do you learn about the number of primes up to $1\,000\,000$?
+++ A hint
How often can the prime $p$ divide $d_N$? The power of $p$ that divides $d_N$ divides one of the numbers $1, \dots, N$.
+++ Ours
The highest power of $p$ in $d_N$ is the highest one that divides some number up to $N$. So it is itself at most $N$. There are $r$ primes, and $d_N$ is the product of these powers, so $d_N \le N^r$.

With $N = 2n + 1$ we get $4^n \le N^r$, and
$$r \ge \frac{n \ln 4}{\ln(2n+1)} .$$
For $n = 499\,999$ this gives at least $50\,172$ primes up to $999\,999$. (There are $78\,498$.) In particular there are infinitely many. An area was too small for them to be few.
:::

## Two attempts on ln 2

Now back to $\ln 2$. First the old hump:
$$A_n = \int_0^1 \frac{x^n(1-x)^n}{1+x}\,dx .$$

:::try naive
Divide $x^n(1-x)^n$ by $1 + x$, and show that $d_{2n}A_n$ has the form $q\ln 2 - p$ with whole $p$ and $q$. For $n = 1$ to $7$ the numbers $d_{2n}A_n$ are
$$0.23,\ \ 0.27,\ \ 0.29,\ \ 0.90,\ \ 0.61,\ \ 1.6,\ \ 4.7 .$$
Why can one not hope that they fall quickly?
+++ A hint
For the last question, compare $A_n$ with the area under the hump alone. You know something about that one.
+++ Ours
Division by $1 + x$ gives $x^n(1-x)^n = (1+x)\,Q(x) + R$, where $Q$ has whole coefficients and degree $2n - 1$, and $R$ is the value at $x = -1$, that is, $(-1)^n2^n$. So $A_n = (-1)^n2^n\ln 2 + \int_0^1Q$, and $d_{2n}$ clears the second part.

Between $0$ and $1$ we have $\frac1{1+x} \ge \frac12$. So $A_n$ is at least half the area under the hump, and $d_{2n+1}$ times that area is at least $1$. So
$$d_{2n+1}A_n \ge \tfrac12 .$$
And $d_{2n+1}$ is at most $(2n+1)\,d_{2n}$. So the numbers $d_{2n}A_n$ are at least $\frac1{2(2n+1)}$. They cannot fall as fast as we were used to. Whether they might creep towards $0$ is not decided by this. The numbers above do not look like it.
:::

*The same fact that gives us many primes ruins this proof.* The hump is too expensive. Its degree is $2n$, so one has to pay with $d_{2n}$, and that is more than one gains.

One can halve the degree without losing the smallness. Take the $n$-th derivative of the hump,
$$P_n(x) = \frac1{n!}\left(x^n(1-x)^n\right)^{(n)}, \qquad P_1 = 1 - 2x, \quad P_2 = 1 - 6x + 6x^2 .$$
The degree is only $n$. The coefficients are whole, because the $n$-th derivative of $x^m$ is $n!\binom mn x^{m-n}$. Moved to the interval from $-1$ to $1$, these are the polynomials of Adrien-Marie Legendre.

:::try legendre
Let $B_n = \int_0^1\frac{P_n(x)}{1+x}\,dx$. Now $d_nB_n$ has the form $q\ln 2 - p$. Integrate by parts $n$ times to show that
$$B_n = \int_0^1\left(\frac{x(1-x)}{1+x}\right)^{\!n}\frac{dx}{1+x} .$$
What is the largest value of $\frac{x(1-x)}{1+x}$ between $0$ and $1$?
+++ A hint
All derivatives of the hump up to the order $n - 1$ are $0$ at both ends. The $n$-th derivative of $\frac1{1+x}$ is $\frac{(-1)^nn!}{(1+x)^{n+1}}$.
+++ Ours
In each integration by parts the boundary values are $0$, the sign changes, and one derivative goes over from the hump to $\frac1{1+x}$. After $n$ steps the signs $(-1)^n$ cancel, and so does $n!$. This gives the formula.

The largest value is at $x = \sqrt2 - 1$, and it is $(\sqrt2 - 1)^2 = 3 - 2\sqrt2$. For
$$(3 - 2\sqrt2)(1 + x) - x(1 - x) = \bigl(x - (\sqrt2 - 1)\bigr)^2 \ge 0 .$$
So $0 < B_n \le (3 - 2\sqrt2)^n = (0.1715\dots)^n$.
:::

There it is again, the first small number that the rulers gave us. So the area falls by a factor of nearly $6$ each time. For $n = 1$ and $n = 2$ one gets $B_1 = 3\ln2 - 2 = 0.079\dots$ and $B_2 = 13\ln 2 - 9 = 0.011\dots$ And the price is now only $d_n$. Is it small enough? This time we need a bound from *above*.

:::piece race
:::

:::try price
Show that the product of all primes up to $n$ is at most $4^n$. Conclude that $d_n \le 4^n \cdot n^{\sqrt n}$. Who wins the race?
+++ A hint
For $n = 2m + 1$ look at the binomial number $\binom{2m+1}m$. It occurs twice in the sum $2^{2m+1}$ of its row. Which primes divide it?
+++ Another hint
For $d_n$: a prime larger than $\sqrt n$ divides $d_n$ only once. How many smaller ones are there at most, and what does each contribute?
+++ Ours
*The primes.* For $n = 1$ and $n = 2$ it is true. For an even $n > 2$ there is no new prime, and the bound for $n - 1$ is enough. Let $n = 2m + 1$ with $m \ge 1$. All primes from $m + 2$ to $2m + 1$ divide $\binom{2m+1}m = \frac{(2m+1)!}{m!\,(m+1)!}$, because they divide the numerator and not the denominator. As this number and its equal neighbour $\binom{2m+1}{m+1}$ together are at most $2^{2m+1}$, it is at most $4^m$. The product of the primes up to $m + 1$ is at most $4^{m+1}$, by what we know for smaller numbers. Together this is $4^{2m+1}$.

*The multiple.* A prime $p$ contributes to $d_n$ its highest power that is at most $n$. If $p > \sqrt n$, that is $p$ itself. There are at most $\sqrt n$ smaller primes, and each contributes at most $n$. So $d_n \le 4^n \cdot n^{\sqrt n}$.

*The race.* $0 < d_nB_n \le \left(4 \cdot 0.1716\right)^n n^{\sqrt n} < 0.69^n \cdot n^{\sqrt n}$. The logarithm of the right side is $\sqrt n\ln n - 0.37\,n$, and this falls below every bound, because $\sqrt n$ outgrows $\ln n$. So $d_nB_n$ tends to $0$, and $\ln2$ is irrational.
:::

We knew that already. But the method can now do something that $e^x$ and a hump cannot.

## The cubes

The sum $1 + \frac14 + \frac19 + \frac1{16} + \cdots$ is $\frac{\pi^2}6$, as Euler found, and so it is irrational. For the sum of the cubes,
$$\zeta(3) = 1 + \frac18 + \frac1{27} + \frac1{64} + \cdots = 1.2020569\dots,$$
nobody has such a formula. In June 1978 Roger Apéry announced a proof that it is irrational, and many of his listeners did not believe him. A little later Frits Beukers found a proof with areas, or rather with a volume over the cube. It uses the polynomials $P_n$. Here is [its balance](A:nt.approx.zeta-three-integrals).

- There are volumes that have the form $q\,\zeta(3) - p$ after multiplication by $d_n^3$, with whole $p$ and $q$.
- They are positive, and at most $\frac{2\zeta(3)}{27^n}$.
- By the [prime number theorem](A:nt.analytic.prime-number-theorem), in [another form](A:nt.elementary-primes.equivalents), $d_n$ grows like $e^n$ in the long run, up to a factor that is smaller than every power $(1 + \varepsilon)^n$. So $d_n^3$ grows by a factor of about $e^3 = 20.08\dots$ each time.

As $20.08 < 27$, the denominators lose. *It is a narrow thing.* With our simple bound for $d_n$ one would have $4^3 = 64$, and no proof.

For the fifth powers the same plan fails, because the denominators win. A proof for them by another way was posted only in September 2026.

## What can go wrong

So the method has three parts, and each can break.

**One finds no whole numbers.** For Euler's constant $\gamma = 0.5772\dots$, the limit of $1 + \frac12 + \dots + \frac1n - \ln n$, one knows sums and areas in abundance. In none that has been found do the denominators stay small enough. Nobody knows whether $\gamma$ is a fraction.

**They are not small.** Then the fractions may be excellent, and prove nothing. So it was with the sum for $e^3$ and with the hump for $\ln2$.

**One cannot exclude 0.** Then one has a small whole number and may not say that this is absurd.

And often one does not even know where to begin. Here is an example in which something can be saved.

:::try eplus
Consider $e + \pi$ and $e\pi$. Show that at least one of the two is irrational.
+++ A hint
Which equation has the solutions $e$ and $\pi$?
+++ Ours
$(x - e)(x - \pi) = x^2 - (e + \pi)\,x + e\pi$. If both $e + \pi$ and $e\pi$ were fractions, one could multiply by a common denominator, and $e$ would solve an equation of degree two with whole coefficients. We have excluded that by the trick with $e$ and $\frac1e$.

So one of the two is irrational, and the proof does not say which. (With Hermite's theorem in place of the trick one gets more: at least one of the two is transcendental.)
:::

# Your turn
@ What do whole numbers forbid here?

In each of these problems whole numbers forbid something. Not all of them need a small number. Open the hints late.

## Four problems

:::try music
**Fifths and octaves.** On a string, a fifth multiplies the frequency by $\frac32$, and an octave by $2$. Whoever tunes a piano by pure fifths, twelve one after the other, comes very near to seven octaves, but a little beyond them: $\left(\frac32\right)^{12} = 129.7\dots$ and $2^7 = 128$. Can a number of fifths ever make a number of octaves exactly? Which irrational number is behind it?
+++ A hint
Suppose $\left(\frac32\right)^a = 2^b$ with whole $a, b \geq 1$. Get rid of the fraction.
+++ Ours
It would follow that $3^a = 2^{a+b}$. The left side is odd and the right side is even. So it never happens, and the piano has to cheat a little.

If $\log_2 3 = \frac uv$ with whole $u, v \ge 1$, then $3^v = 2^u$, which is impossible in the same way. So $\log_23$ is irrational. Nothing small was needed here. Two whole numbers were compared, and a property told them apart, as with the prime in Hermite's proof.
:::

:::try euler
**Primes from the circle.** Use $1 + \frac1{2^2} + \frac1{3^2} + \cdots = \frac{\pi^2}6$ and the irrationality of $\pi^2$ in order to show that there are infinitely many primes.
+++ A hint
For a prime $p$ let $E_p = 1 + \frac1{p^2} + \frac1{p^4} + \cdots$. What do you get if you multiply out $E_2 \cdot E_3$? And $E_2 \cdot E_3 \cdot E_5$?
+++ Another hint
$E_p$ is a fraction. Which one?
+++ Ours
$E_2 \cdot E_3$ is the sum of all $\frac1{n^2}$ for which $n$ has no other prime divisors than $2$ and $3$, and each such $n$ occurs once. Suppose that there are only finitely many primes, and multiply $E_p$ for all of them. Every whole number $n \ge 1$ is in exactly one way a product of powers of primes. So the result is the sum of all $\frac1{n^2}$, that is, $\frac{\pi^2}6$. (All terms are positive, so one may multiply out and arrange them as one likes.)

But $E_p = \frac1{1 - p^{-2}} = \frac{p^2}{p^2 - 1}$ is a fraction, and so is a product of finitely many of them. Then $\pi^2$ would be a fraction. So there are infinitely many primes.
:::

:::try falling
**The only fast fraction.** Let $a_1 < a_2 < \dots$ be whole numbers, $a_1 \ge 2$, with $a_{k+1} \ge a_k^2 - a_k + 1$ for all $k$. Suppose that $\frac1{a_1} + \frac1{a_2} + \cdots$ is a fraction. Show that from some place on $a_{k+1} = a_k^2 - a_k + 1$. (So among sums as fast as this, the riddle with the value $1$ is not one example of many. All others end like it.)
+++ A hint
Let $R_k = \frac1{a_k} + \frac1{a_{k+1}} + \cdots$. Show that $R_k \le \frac1{a_k - 1}$. Compare $\frac1{a_k}$ with $\frac1{a_k - 1} - \frac1{a_{k+1} - 1}$.
+++ Another hint
If the sum is $\frac uv$, then $N_k = v\,a_1a_2\cdots a_{k-1}R_k$ is a positive whole number. What does it do as $k$ grows?
+++ Ours
From $a_{k+1} - 1 \ge a_k(a_k - 1)$ one gets
$$\frac1{a_k} = \frac1{a_k - 1} - \frac1{a_k(a_k-1)} \le \frac1{a_k - 1} - \frac1{a_{k+1} - 1} .$$
Add this up from $k$ on: $R_k \le \frac1{a_k - 1}$.

Let the sum be $\frac uv$. Then $R_k$ is $\frac uv$ minus the first $k - 1$ terms, so $N_k$ is whole, and it is positive. As $R_{k+1} = R_k - \frac1{a_k}$,
$$N_{k+1} - N_k = v\,a_1\cdots a_{k-1}\,\bigl((a_k - 1)R_k - 1\bigr) \le 0 .$$
*Positive whole numbers cannot fall for ever.* So from some place on, $N_{k+1} = N_k$, that is, $R_k = \frac1{a_k - 1}$. Then $\frac1{a_k} = R_k - R_{k+1} = \frac1{a_k - 1} - \frac1{a_{k+1} - 1}$, and this says $a_{k+1} - 1 = a_k(a_k - 1)$.
:::

:::try matrix
**A table that dies out.** Let $M$ be a square table of $n$ times $n$ whole numbers, a matrix, and suppose that all entries of the powers $M, M^2, M^3, \dots$ tend to $0$. Show that some power is $0$. Then show this: if a polynomial $x^d + c_{d-1}x^{d-1} + \dots + c_0$ with whole coefficients has only zeros of size less than $1$, real or complex, then it is $x^d$.
+++ A hint
The first part takes one line. The entries of $M^k$ are whole.
+++ Another hint
For the second part, let $\alpha_1, \dots, \alpha_d$ be the zeros. What are $c_0$ and the other coefficients in terms of them? Try to find a polynomial with whole coefficients whose zeros are $\alpha_1^k, \dots, \alpha_d^k$. You may use that a matrix with whole entries has a characteristic polynomial with whole coefficients.
+++ Ours
The entries of $M^k$ are whole numbers, and for some $k$ all of them are smaller than $1$ in size. Then they are all $0$.

For the second part take the matrix $C$ with $1$ just below the diagonal, with $-c_0, \dots, -c_{d-1}$ in the last column, and $0$ elsewhere. Its characteristic polynomial is the given one. The characteristic polynomial of $C^k$ is $(x - \alpha_1^k)\cdots(x - \alpha_d^k)$, and it has whole coefficients, because $C^k$ has whole entries. Apart from the first, its coefficients are sums of products of the $\alpha_i^k$, and they tend to $0$ as $k$ grows. So for some $k$ they are all $0$, and the polynomial is $x^d$. Then all $\alpha_i^k$ are $0$, and so are all $\alpha_i$.

So a number like $\sqrt2 - 1$, which is small and not $0$, cannot be alone. Its equation $x^2 + 2x - 1 = 0$ has another zero, $-\sqrt2 - 1$, and that one has to be large.
:::

## Still open

**Euler's constant.** Is $\gamma$ a fraction? Everybody expects that it is not. If it were one, its denominator would have to be enormous.

**e and the circle together.** For a very long time nobody could exclude that $e + \pi$ is a fraction. In December 2026 a proof of a much more general statement, Schanuel's conjecture, was announced. It was found by a computer system, and it would show that $e + \pi$ and $e\pi$ are both transcendental. Its formal version has been checked by computer, by others too. As far as we know, no expert has yet published a review of the written proof.

**The other odd powers.** Is $1 + \frac1{2^7} + \frac1{3^7} + \cdots$ irrational? What had been proved for some time is that infinitely many of the sums with odd powers are irrational. The work that announced Schanuel's conjecture says that all of them are, and that no equation with whole coefficients joins any of them with $\pi$. It awaits the same review.

:::answer 3
**How does one prove that a number is not a fraction?** Answer for the last time. Say what one builds, what has to be shown about it, and where the difficulty lies.
:::

:::ours
**Our answer.** One builds a whole number that would lie strictly between $0$ and $1$ if the number were a fraction. As there is none, it is not a fraction.

If $\alpha = \frac ab$, then every number $q\alpha - p$ with whole $p$ and $q$ is $0$ or at least $\frac1b$ in size. So one looks for such numbers that are not $0$ and as small as one likes. They exist for every irrational number. For the solution of an equation that begins with $x^d$ they are powers. For $e$ they are the rests of its sum, multiplied by the denominator. For $e^r$ and $\pi^2$ they are areas under a hump.

Three things have to be true, and any of them can be the hard one. The numbers must be whole, and so the denominators have to be paid. They must be small after that. And they must not be $0$. If everything is positive, this is clear. If not, one needs a property that $0$ does not have, and in Hermite's proof it is a prime that does not divide.

The same gap says more. It keeps the fractions away from the solutions of equations, so that a number which they approach too well solves none. It keeps a pentagon out of every lattice. And it shows that there must be many primes, because a small area has to be paid for by a large multiple.
:::

:::found
- A test for irrational numbers that misses none of them
- Why no lattice contains a regular pentagon
- Roots of an equation that begins with $x^d$ are whole or irrational
- The only simple angles with simple cosines
- That speed proves nothing, and what does
- The powers of $e$ and the square of $\pi$, by one hump
- Numbers that solve no equation, built from digits
- Hermite's proof that $e$ is transcendental
- Why there are many primes, from the area under a hump
- What each part of such a proof costs, and where it fails
:::
