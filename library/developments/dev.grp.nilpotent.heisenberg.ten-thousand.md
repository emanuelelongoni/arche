---
id: dev.grp.nilpotent.heisenberg.ten-thousand
title: How many steps does it take to reach a power of a commutator?
status: draft
commission: the reading "what-can-computed-by-hand" of the inquiry "nilpotent" in docs/proposals/levels/designs/nilpotent.yaml
mathematics: dev.grp.nilpotent.heisenberg.ten-thousand/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take these two matrices.

$$x = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix} \qquad y = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}$$

You may multiply by $x$, by $y$ and by their inverses, as often as you like. You want to get the matrix that has a $10\,000$ in the upper right corner and otherwise looks like the identity matrix. The product $xyx^{-1}y^{-1}$ gives a $1$ in the corner.

:::write guess line
How many factors do you need for $10\,000$? Write down a number, and in a few words how you would do it.
:::

## Better than repeating

Let $z = xyx^{-1}y^{-1}$. It is the matrix with a single $1$ in the corner, and $z^m$ has an $m$ there. The first idea is to repeat the four factors. This costs $40\,000$ factors.

Write $(a, b, c)$ for the matrix with $a$ and $b$ next to the diagonal and $c$ in the corner. One multiplies like this:

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + ab') .$$

So $x = (1, 0, 0)$, $y = (0, 1, 0)$ and $z = (0, 0, 1)$. All these triples of integers, negative ones included, form a group, the *Heisenberg group* over the integers. The inverse of $(a, b, c)$ is $(-a, -b, ab - c)$. The element $z$ commutes with everything, and [all commutators are powers of $z$][^central]. So the group is nilpotent of class $2$.

[^central]: The first two entries are simply added. So in a commutator they are $0$. And $(0, 0, c)(a, b, d) = (a, b, c + d) = (a, b, d)(0, 0, c)$.

:::pause
Calculate $x^m y^n x^{-m} y^{-n}$. What is the best way to use this for $10\,000$?
+++
$x^m = (m, 0, 0)$ and $y^n = (0, n, 0)$. So $x^my^n = (m, n, mn)$. Multiplying by $x^{-m}$ gives $(0, n, mn)$, and then $y^{-n}$ gives $(0, 0, mn)$. So $[x^m, y^n] = z^{mn}$ for all integers $m$ and $n$, with $2|m| + 2|n|$ factors. For $10\,000 = 100 \cdot 100$ this costs $400$ factors.
:::

So one can move exponents into the corner. This works in every group in which all commutators commute with everything.

:::atom grp.nilpotent.class-two-identities | Calculating in class two
Let $G$ be a group in which all commutators commute with every element. Then $[xy, g] = [x, g][y, g]$ and $[g, xy] = [g, x][g, y]$. In particular $[x^m, y^n] = [x, y]^{mn}$. And $(xy)^n = x^ny^n[y, x]^{n(n-1)/2}$. Here $m$ and $n$ are any integers.
:::

:::pause
Where does the exponent $\frac{n(n-1)}2$ come from? Write $(xy)^3 = xyxyxy$ and bring all $x$ to the front. What does one exchange cost?
+++
$yx = [y, x]xy$, so each time a $y$ passes an $x$ on its right, one factor $[y, x]$ appears. It commutes with everything and can be put aside. The first $y$ has to pass two $x$, the second one, the third none. For $n \ge 1$ pairs $xy$ these are $(n - 1) + (n - 2) + \cdots + 0 = \frac{n(n-1)}2$ exchanges.

For $n = 0$ there is nothing to do. For $n = -k < 0$ one sorts $(y^{-1}x^{-1})^k$. Now each $y^{-1}$ has to pass all $x^{-1}$ on its right. These are $k + (k - 1) + \cdots + 1 = \frac{k(k+1)}2 = \frac{n(n-1)}2$ exchanges. Each one gives $[y^{-1}, x^{-1}]$, and in class two this is $[y, x]$.
:::

:::atom grp.nilpotent.false-power-of-product-in-class-two | Nearly commutative
If all commutators commute with everything, then $(xy)^n = x^ny^n$ for all $x, y$ and all integers $n$.
:::

This is false. In the group above $(xy)^2 = (2, 2, 3)$ and $x^2y^2 = (2, 2, 4)$. The commutators do not disturb each other, but they do not disappear.

::drills rules

## A walk

$400$ instead of $40\,000$. Can one do it with fewer? For this we must know what *all* products give. So look at a product factor by factor, from left to right. Multiplying $(a, b, c)$ by $x^{\pm 1}$ changes $a$ by $\pm 1$ and nothing else. Multiplying by $y^{\pm 1}$ changes $b$ by $\pm 1$, and $c$ by $\pm a$.

So $(a, b)$ walks on a grid, with $x^{\pm 1}$ to the right or left and $y^{\pm 1}$ up or down. *And what does $c$ do?*

::live grp-nilpotent/walk

At a step up, $a$ is added to $c$. On the right of the vertical axis this is the area of the strip between the step and the axis. On the left of the axis $a$ is negative, and the area of the strip is subtracted. At a step down it is the other way round. In the end [each square counts as often as the walk goes round it][^round]. So if the walk is closed, $c$ is [the area inside it][^area], counted positive where one goes round against the clock, and negative the other way. If it goes round something twice, this counts twice.

[^round]: On the right of the axis a square counts $+1$ for each step up in its row that passes on its right, and $-1$ for each step down there. On the left of the axis it counts $-1$ for each step up in its row that passes on its left, and $+1$ for each step down there. But a closed walk goes up in each row as often as down. So for these squares, too, the number is the steps up minus the steps down on their right. If one looks from the square to the right, this number says how often the walk goes round the square against the clock.

[^area]: ![strips]
  A step up on the right of the axis adds the strip between it and the axis. On the way down the strip outside the figure is taken away again.

*To reach $z^m$ one has to walk round the area $m$ and come back.* The number of factors is the length of the walk. So the question has become an old one: which closed walk on the grid has a given area and is as short as possible?

## Nobody does it better

A walk that goes round twice encloses the area twice. Could this help? One can exclude it without any drawing.

Let a product of our factors give $z^m$ with $m \ge 1$. At the end $a = b = 0$. So it has as many factors $x$ as $x^{-1}$, say $p$ of each kind, and as many $y$ as $y^{-1}$, say $q$ of each.

:::pause
Let $a_0$ be the smallest and $a_1$ the largest value of $a$ on the way. Compare $a_1 - a_0$ with $p$. How much can the $q$ factors $y$ and the $q$ factors $y^{-1}$ add to $c$ at most?
+++
To get from $a_0$ to $a_1$, or back, one needs at least $a_1 - a_0$ steps in one direction. So $a_1 - a_0 \le p$. A factor $y$ adds $a \le a_1$, and a factor $y^{-1}$ adds $-a \le -a_0$. So
$$m \le qa_1 - qa_0 = q(a_1 - a_0) \le pq .$$
:::

Now $pq \le \left(\frac{p + q}2\right)^2$, since $(p + q)^2 - 4pq = (p - q)^2 \ge 0$. So $p + q \ge 2\sqrt m$, and the number of factors is $2p + 2q \ge 4\sqrt m$. For $m = 10\,000$ this is $400$.

:::recall guess
This was your guess:
:::

*So $400$ is the smallest number.* The square of side $100$ is the best walk.

## If no rectangle fits

For $m = 7$ the inequality gives $p + q \ge 2\sqrt 7 = 5.29\dots$ So $p + q \ge 6$, because it is a whole number.

:::pause
Find a walk with $12$ steps round the area $7$.
+++
Take a square of side $3$ and cut off two unit squares at a corner, so that [its border has a step][^stairs]. The length of the way round does not change. For example $x \cdot y \cdot x \cdot x \cdot y \cdot y$ goes up with $a = 1, 3, 3$, and then $x^{-3}y^{-3}$ leads back along the outside.
:::

[^stairs]: ![stairs]
  A walk with $12$ steps round the area $7$. Cutting a step out of a corner does not make the way shorter or longer.

This always works. Choose $p$ and $q$ as equal as possible with $p + q = \lceil 2\sqrt m\, \rceil$. Then [$pq \ge m$][^enough]. Walk $p$ steps to the right and in between $q$ steps up, at distances $a$ that you may choose from $0$ to $p$. [Their sum can be $m$.][^fit] Then go back to the left and down along the axis.

[^fit]: Divide $m = kp + r$ with $0 \le r < p$. Take first the steps up at the distance $0$, then one at the distance $r$ if $r > 0$, and at the end $k$ steps at the distance $p$. As $m \le pq$, there are at most $q$ steps in the last two groups. The rest is taken at $0$.

[^enough]: Let $s = p + q$. Then $pq = \frac{s^2}4$ if $s$ is even, and $\frac{s^2 - 1}4$ if $s$ is odd. We know $s^2 \ge 4m$. If $s$ is odd, $s^2 \ge 4m + 1$, since $s^2$ is odd. So $pq \ge m$ in both cases.

:::atom grp.quiet.area | The shortest way
For $m \ge 1$ the smallest number of factors $x^{\pm 1}, y^{\pm 1}$ with the product $z^m$ is $2\lceil 2\sqrt m\, \rceil$.
:::

::drills walks

## Near from outside

The powers of $z$ form a subgroup that is just a copy of the integers. Someone who can only use $z$ and $z^{-1}$ needs $m$ steps to $z^m$, for $m \ge 0$. In the whole group about $4\sqrt m$ steps are enough. For small $m$ this is no advantage. *The points of the subgroup lie on a line, but between points that are far enough apart there are shorter ways from outside, and the number of steps that one saves has no bound.*

:::atom grp.geometric.false-subgroup | Distances in a subgroup
If a subgroup and the group are both generated by finitely many elements, then the number of steps inside the subgroup is at most a fixed multiple of the number of steps in the group.
:::

This is false, and we have a counterexample: $m$ is not at most a fixed multiple of $2\lceil 2\sqrt m\, \rceil$ for all $m$.

In the plane, if one may walk in every direction, [the circle is the shortest curve around a given area](/read/dev.ana.fourier.isoperimetric.always-improve). With length $L$ one can go round the area $\frac{L^2}{4\pi}$. On the grid a closed walk has an even length $L$, and the largest area is $\frac{L^2}{16}$, rounded down to an integer. The two theorems are alike. But for walks on the grid the circle gives only [the weaker bound $\frac{L^2}{4\pi}$][^corners], and the theorem about the grid speaks only about walks on the grid.

[^corners]: The theorem about the circle is for smooth curves, and a walk has corners. But in the same reading the problem "The best polygon" shows that a closed polygon with $L \ge 3$ sides of length $1$ has an area $A$ with $4\tan\frac\pi L \cdot A \le L$. As $\tan\frac\pi L \ge \frac\pi L$, this gives $A \le \frac{L^2}{4\pi}$. The area there is $\frac12\sum(a\,\Delta b - b\,\Delta a)$ over the steps, where $\Delta$ stands for the change. In each step only one of $a$ and $b$ changes, so $\Delta(ab) = a\,\Delta b + b\,\Delta a$. These changes add up to $0$ on a closed walk, so the area is $\sum a\,\Delta b = c$. For $L = 0$ and $L = 2$ the area is $0$.

## Commutators as a form

Two walks to $(a, b)$ and to $(a', b')$ have a commutator, too. From the rule for products one finds

$$[(a, b, c), (a', b', c')] = z^{ab' - a'b} .$$

The exponent is the area of the parallelogram with the sides $(a, b)$ and $(a', b')$, with a sign. The entries $c$ and $c'$ do not matter at all. This is so in every group of class $2$. Let $Z$ be its centre.

:::atom grp.nilpotent.class-two-commutator-pairing | Commutators on the quotient by the centre
Let all commutators of $G$ commute with everything. Then $[x, y]$ depends only on the cosets $xZ$ and $yZ$. It is multiplicative in each of the two entries, and $[x, x] = e$. If $[x, y] = e$ for all $y$, then $xZ = Z$.
:::

:::pause
Prove the first and the last sentence with the rules for class two.
+++
For $u, v \in Z$ one has $[xu, yv] = [x, y][x, v][u, y][u, v]$, and the last three are $e$. If $[x, y] = e$ for all $y$, then $x$ commutes with everything, so $x \in Z$.
:::

So a group of class $2$ carries something like a determinant on its commutative quotient $G/Z$. *Questions about commuting become questions about this form.*

::drills form

:::write whole-proof proof | Put together, with nothing in front of you
Let $z = xyx^{-1}y^{-1}$ in the group of the triples. Show that $z^{10\,000}$ is a product of $400$ factors $x^{\pm1}, y^{\pm1}$, and not of fewer.
+++ hint
What does each factor do to $a$, $b$ and $c$? How far apart are the smallest and the largest $a$?
+++
$x^{100}y^{100}x^{-100}y^{-100} = (100, 100, 10\,000)(-100, 0, 0)(0, -100, 0) = (0, 0, 10\,000) = z^{10\,000}$, with $400$ factors.

Let any product of the factors give $(0, 0, 10\,000)$. A factor $x^{\pm1}$ changes $a$ by $\pm1$ and leaves $b$ and $c$. A factor $y^{\pm1}$ changes $b$ by $\pm1$ and $c$ by $\pm a$. As $a$ and $b$ end at $0$, there are equally many factors $x$ and $x^{-1}$, say $p$, and equally many $y$ and $y^{-1}$, say $q$. Let $a_0$ and $a_1$ be the smallest and the largest $a$ on the way. Between them one needs $a_1 - a_0$ steps in the same direction, so $a_1 - a_0 \le p$. The factors $y$ add at most $qa_1$ to $c$, and the factors $y^{-1}$ at most $-qa_0$. So $10\,000 \le q(a_1 - a_0) \le pq \le \frac{(p+q)^2}4$. So $p + q \ge 200$, and there are $2(p + q) \ge 400$ factors.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If commutators commute with everything, then $[x^m, y^n] = [x, y]^{mn}$ and $(xy)^n = x^ny^n[y, x]^{n(n-1)/2}$.
- In the group of the triples a product of factors $x^{\pm1}, y^{\pm1}$ is a walk on a grid. If the walk is closed, the corner entry is the area that it goes round, with a sign.
- So for $m \ge 1$ the element $z^m$ costs $2\lceil 2\sqrt m\, \rceil$ factors, and this grows much more slowly than $m$. A way can be long inside a subgroup and short from outside.
- For the lower bound: compare the smallest and the largest place on the way.
- In class two the commutator is a form on $G/Z$, like a determinant.
:::

*What comes next?* The form says for which pairs $x, y$ one has $xy = yx$. [How many pairs can that be, if not all of them](/read/dev.grp.nilpotent.commuting.more-than-half)?

## Problems

:::write exponent-three proof | Every cube is trivial
Take the triples $(a, b, c)$ with entries modulo $3$ and the same product. Show that $g^3 = e$ for each of the $27$ elements, although the group is not commutative. What happens modulo $2$?
+++ hint
Find a formula for $(a, b, c)^n$.
+++
By induction $(a, b, c)^n = \left(na,\ nb,\ nc + \frac{n(n-1)}2ab\right)$. For adding one factor adds $c$ and $(na)b$ to the last entry, and $\frac{n(n-1)}2 + n = \frac{(n+1)n}2$. For $n = 3$ this is $(3a, 3b, 3c + 3ab)$, and modulo $3$ it is $(0, 0, 0)$. The group is not commutative, since $[x, y] = z \ne e$.

Modulo $2$ one gets $(a, b, c)^2 = (0, 0, ab)$. For $xy = (1, 1, 1)$ this is $(xy)^2 = z \ne e$, and $z^2 = e$. So $xy$ has the order $4$. In a group that is not commutative some square must be different from $e$. For if $g^2 = e$ for all $g$, then each element is its own inverse, and $gh = (gh)^{-1} = h^{-1}g^{-1} = hg$.
:::

:::write roots proof | How far is a general element?
Show that $(a, b, c)$ is a product of at most $|a| + |b| + 2\lceil 2\sqrt{|c'|}\, \rceil$ factors for a suitable integer $c'$, and find $c'$.
+++ hint
First reach $a$ and $b$. Then repair the corner.
+++
$x^ay^b = (a, b, ab)$ has $|a| + |b|$ factors. As $z$ commutes with everything, $(a, b, c) = x^ay^bz^{c'}$ with $c' = c - ab$. If $c' > 0$, then $z^{c'}$ costs $2\lceil 2\sqrt{c'}\, \rceil$ factors. If $c' < 0$, take the inverse of a product for $z^{-c'}$. It has the same number of factors. If $c' = 0$, nothing is needed.
:::

::problem x.grp.quiet.dearer
