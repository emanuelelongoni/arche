title: Seven pennies
question: What follows when one lets something be zero?
design: kill
needs: calculating with polynomials, remainders on division, complex numbers
colour: #9b1c2e
form: chapters

# From one place to seven
@ What can a rule do, and what can it never do?

There is a strip of places with the numbers $0, 1, 2, 3, \dots$ On each place there may be pennies. There is only one rule, and it can be used in both directions:

*A penny on a place may be split into two, one on the place before and one on the place after it. And two such pennies, with one place between them, may be merged into one on the place between.*

A penny on place $0$ cannot be split, because there is no place before it. At the beginning there is one penny, on place $1$. Bring it to place $7$, so that nothing else is left on the strip.

:::piece pennies
:::

*Press a penny to split it. Press a place between two pennies to merge them.* The game is solved when the only penny stands on place $7$.

It can be done, and one should have tried for a while before one reads on. At first one gets a crowd of pennies that spreads over the strip, and one cannot see why this crowd should ever become one penny again.

:::try reach
Which places can the penny reach from place $1$, if it ends there alone? Collect what you find. Which places could you never reach?
+++ A hint
If you can go from $1$ to $7$, you can go further in the same way.
+++ Another hint
You need a quantity that no move changes. Give each place a number so that the number of a place is the sum of the numbers of its two neighbours.
+++ Ours
From $7$ the same moves, six places further on, lead to $13$, and so on. So one reaches $1, 7, 13, 19, \dots$

No other place can be reached. Give the places $0, 1, 2, \dots$ the numbers $1, 1, 0, -1, -1, 0$, and then the same six again and again. Each of them is the sum of its two neighbours: $1 = 1 + 0$, then $0 = 1 + (-1)$, and so on. So when a penny is split or two are merged, the sum of the numbers under all pennies stays the same. Now begin the list one place later, $1, 0, -1, -1, 0, 1$, and again and again. This works in the same way. So we have two sums that never change. For a penny on place $1$ they are $1$ and $0$. Among the six pairs $(1, 1)$, $(1, 0)$, $(0, -1)$, $(-1, -1)$, $(-1, 0)$, $(0, 1)$ the pair $(1, 0)$ stands only once. So the last penny must stand on a place that leaves the remainder $1$ when divided by $6$.
:::

[Dan Piponi made this game](https://blog.sigfpe.com/2007/09/arboreal-isomorphisms-from-nuclear.html) in 2007, to understand a strange theorem about trees.

:::try trees
A *tree* is either a bare point, or it has a left branch and a right branch, and each of these is a tree. Think of a penny on place $n$ as "a row of $n$ trees". What does the rule say then? And what does the solution of the game give you?
+++ A hint
Take the first tree of the row, and look at whether it is a bare point.
+++ Ours
In a row of $n \ge 1$ trees the first one is bare, or it is not. If it is bare, leave it out: a row of $n - 1$ trees is left. If it is not, put its two branches in its place: this is a row of $n + 1$ trees. In both cases one can go back. So the rows of $n$ trees correspond exactly to the rows of $n - 1$ and the rows of $n + 1$ trees taken together. That is the rule, and merging is the way back.

So each solution of the game is a recipe that makes from each tree a row of seven trees, and from each row of seven trees one tree, so that the one undoes the other. No tree is left over. For two trees, or six, there is no recipe of this kind, that is, made only of these steps.
:::

The recipe was found by Andreas Blass, who called it ["Seven trees in one"](https://arxiv.org/abs/math/0212377). He came to it by a calculation that seems to be complete nonsense. If $T$ is the number of all trees, the rule says $T = 1 + T^2$. "So" $T$ is a solution of $x^2 - x + 1 = 0$, and such a number is not real. But its sixth power is $1$, and so $T^7 = T$.

There are infinitely many trees, and their number is certainly no root of an equation. Yet the result is true. What is going on?

# Everything that follows
@ What else becomes zero?

Let us write $x^n$ for a penny on place $n$. A position with several pennies is a sum, for instance $x^2 + 2x^5$. The rule says
$$x^n = x^{n-1} + x^{n+1} \quad (n \ge 1),$$
and for that it is enough that $x = 1 + x^2$, or
$$x^2 - x + 1 = 0 .$$

One equation has been imposed on the polynomials. What follows from it? Everything that one can get by calculating. If something is $0$, each multiple of it is $0$, with any polynomial as the factor. If two things are $0$, their sum is $0$. Nothing else is needed.

:::law All that follows
Let $a_1, \dots, a_k$ be elements of a commutative ring $R$. The smallest set that contains $0$ and all $a_i$, and with two elements their sum, and with an element all its multiples, consists of the elements
$$r_1a_1 + r_2a_2 + \dots + r_ka_k \quad \text{with } r_1, \dots, r_k \text{ in } R .$$
:::

*Proof.* All these must be in the set. And they are closed under the two steps: a sum of two such expressions is another one, and so is a multiple. $\square$

We say that $f = 0$ *follows* from $a_1 = 0, \dots, a_k = 0$ if $f$ is in this set. A set that is closed in this way is called an *ideal*. The factors $r_i$ are the proof. Whoever has them can convince anybody by multiplying out.

:::try sixten
In the whole numbers let $6 = 0$ and $10 = 0$. What follows? And what follows from $a = 0$ and $b = 0$ in general?
+++ Ours
$2 = 2 \cdot 6 - 10$, so $2 = 0$. As $6$ and $10$ are multiples of $2$, all multiples of $2$ are $0$, and nothing else. In general one gets the multiples of the greatest common divisor of $a$ and $b$, because it can be written as $ra + sb$.
:::

:::try altitudes
Let $a$, $b$, $c$ be the corners of a triangle in the plane, and let $h$ be a point. We calculate with coordinates, and write $u \cdot v = u_1v_1 + u_2v_2$. The altitude through $a$ consists of the points $h$ with $(h - a) \cdot (b - c) = 0$. Show that the equation of the third altitude follows from the equations of the other two. What are the factors?
+++ A hint
Write down the three expressions, each with the letters moved on by one, $a \to b \to c \to a$. Add them.
+++ Ours
Multiply out:
$$(h - a) \cdot (b - c) + (h - b) \cdot (c - a) + (h - c) \cdot (a - b) = 0 .$$
For $h \cdot (b - c + c - a + a - b) = 0$, and $a \cdot b$, $a \cdot c$, $b \cdot c$ each stand there twice, with different signs. So the third expression is minus the first minus the second. The factors are $-1$ and $-1$. So if a point lies on two altitudes, it lies on the third. The three altitudes meet, and the proof is one line that a child could check.
:::

:::try powersums
Three numbers have the sum $0$. Show that then the sum of their cubes is three times their product. What is the factor?
+++ A hint
Put $z = -x - y$ first, to see that it is true. Then divide $x^3 + y^3 + z^3 - 3xyz$ by $x + y + z$.
+++ Ours
$$x^3 + y^3 + z^3 - 3xyz = (x + y + z)(x^2 + y^2 + z^2 - xy - xz - yz) .$$
So the left side follows to be $0$ from $x + y + z = 0$. The line says more than the question asked. It holds for all numbers, and it also shows what happens when the sum is not $0$.

If the sum of $x$, $y$, $z$ is $0$ and none of them is, one can write it as $\frac{x^2}{yz} + \frac{y^2}{xz} + \frac{z^2}{xy} = 3$.
:::

## Four moves with debts

Now to the pennies. If the penny can go from $1$ to $7$, then $x^7 - x = 0$ must follow from $x^2 - x + 1 = 0$. It does.

:::try factor
Find the factor $q$ with $x^7 - x = q \cdot (x^2 - x + 1)$.
+++ A hint
$x^3 + 1 = (x + 1)(x^2 - x + 1)$, and $x^6 - 1 = (x^3 - 1)(x^3 + 1)$.
+++ Ours
$x^7 - x = x(x^3 - 1)(x^3 + 1) = x(x^3 - 1)(x + 1)(x^2 - x + 1)$. So
$$q = x(x + 1)(x^3 - 1) = x^5 + x^4 - x^2 - x .$$
:::

What does $q$ say about the game? If one splits a penny on place $n$, the position changes by $x^{n-1} - x^n + x^{n+1}$, and that is $x^{n-1}(x^2 - x + 1)$. So each split adds one term $x^{n-1}$ to $q$, and each merger takes one away. In $q$ there are four terms. So one would have to split on the places $6$ and $5$ and to merge on the places $3$ and $2$. *These are only four moves.*

:::piece debts
:::

*The same game, but now a place may have less than nothing.* Do the four moves, in any order you like.

With debts the game is easy. One may do first what one can pay for only later. So the ring, where one can always subtract, does not see the whole difficulty of the game. The shortest solution without debts has $18$ moves.

:::try balance
Write down a solution without debts, and for each place the number of splits minus the number of mergers. Compare with a friend who has found another solution. Why must you get the same?
+++ Ours
One gets $-1$ on the places $2$ and $3$, $1$ on the places $5$ and $6$, and $0$ elsewhere. For if $q$ and $q'$ are the balances of two solutions, then $q(x^2 - x + 1) = x^7 - x = q'(x^2 - x + 1)$. So $(q - q')(x^2 - x + 1) = 0$. But a product of two polynomials other than $0$ is not $0$, since the product of the two leading terms remains. So $q = q'$.
:::

How bad is it that the ring knows no debts? Imagine that a rich friend stands beside you. The friend puts a heap of pennies on each place, as many as you like, and only asks that exactly the same heaps are there at the end.

:::law A friend is enough
Let $p$ and $p'$ be two positions of the game. If $p - p'$ is a multiple of $x^2 - x + 1$ by a polynomial with whole coefficients, there is a position $s$ such that one can come from $p + s$ to $p' + s$.
:::

*Proof.* Let $p' - p = q \cdot (x^2 - x + 1)$. A term $c\,x^{n-1}$ of $q$ with $c > 0$ stands for $c$ splits on place $n$, and with $c < 0$ for $-c$ mergers there. These are finitely many moves. Let $s$ have so many pennies on each of the places in question that one can do them all, one after the other, without ever running out. At the end one has $p + s + q \cdot (x^2 - x + 1) = p' + s$. $\square$

So one needs the friend only for the time between. Marcelo Fiore and Tom Leinster [proved in 2002](https://arxiv.org/abs/math/0212377) that the friend is not needed at all, as long as in neither of the two positions all pennies are on place $0$. They proved it for a whole class of such rules. So here the calculation with the "number" $T$ was no nonsense. It says what is possible, and only the way takes more work.

:::try zerosix
From $x^2 - x + 1 = 0$ also follows $x^6 - 1 = 0$. Can one bring a penny from place $0$ to place $6$? With a friend? How little must the friend lend?
+++ A hint
A penny on place $0$ that is alone cannot do anything.
+++ Another hint
Let the friend lend one penny, on place $2$ or on place $1$.
+++ Ours
Alone, no: a single penny on place $0$ cannot be split, and there is nothing to merge it with.

With one more penny on place $2$ one can merge the two into a penny on place $1$, bring it to $7$, and split it into $6$ and $8$. That is not yet what we want, because now the friend's penny is on place $8$. But a penny can go back from $8$ to $2$. (It is the way from $1$ to $7$, moved by one place and backwards. The penny on place $6$ stands by and does not disturb.) So one penny is enough.
:::

:::answer 0
A first answer. **What follows when one lets something be zero?** What is a proof that something follows?
:::

# A world where it holds
@ How does one show that something does not follow?

The factors prove that something follows. What proves that something does *not* follow? That we have not found any factors is no proof.

With the pennies we knew what to do. We gave each place a number so that the rule was respected. In the language of the ring: we chose something for $x$ for which $x^2 - x + 1$ really is $0$. The complex numbers contain such a number,
$$w = \frac{1 + \sqrt3\,i}2 .$$
Its powers $1, w, w^2, \dots, w^5$ are the corners of a regular hexagon, and $w^6 = 1$. If $x^3 - x$ followed from $x^2 - x + 1$, it would have to be $0$ for $x = w$. It is not.

This is the general method. *Go to a world in which the equations hold. What does not hold there does not follow.*

## Bars in a box

Can one cover a board of $10 \times 10$ fields with bars of $1 \times 4$ fields, so that they lie across or upright and never overlap? There are $100$ fields, and $100 = 25 \cdot 4$.

:::piece bars
:::

*Put bars on the board.* Press a field, and a bar of four begins there and goes to the right or down. Press a bar to take it away. The colours count $0, 1, 2, 3$ along the diagonals.

:::try board
How many bars can you place? Prove that all $25$ are impossible. Which boards of $a \times b$ fields can be covered with bars of length $n$?
+++ A hint
Write $x^iy^j$ for the field in column $i$ and row $j$, both counted from $0$. What is a bar? What is the board?
+++ Another hint
Choose a world with $1 + x + x^2 + x^3 = 0$ and $1 + y + y^2 + y^3 = 0$.
+++ Ours
A bar is $x^iy^j(1 + x + x^2 + x^3)$ or $x^iy^j(1 + y + y^2 + y^3)$. Choose $x = y = i$ with $i^2 = -1$. Then $1 + i + i^2 + i^3 = 0$, so each bar is $0$. The board is
$$(1 + x + \dots + x^9)(1 + y + \dots + y^9),$$
and as $1 + i + \dots + i^9 = 1 + i$, it is $(1 + i)^2 = 2i$. This is not $0$. So the board is no sum of bars.

In general take $x = y = \zeta$, where $\zeta = \cos\frac{2\pi}n + i\sin\frac{2\pi}n$ for $n \ge 2$. Its powers go round a circle in $n$ steps, and $1 + \zeta + \dots + \zeta^{n-1} = \frac{\zeta^n - 1}{\zeta - 1} = 0$. The board becomes
$$\frac{(\zeta^a - 1)(\zeta^b - 1)}{(\zeta - 1)^2} .$$
If the board can be covered, this is $0$. So $\zeta^a = 1$ or $\zeta^b = 1$, that is, $n$ divides $a$ or $b$. And if $n$ divides one of the sides, one can lay all bars parallel to it.
:::

:::law Bars in a box
Let $a, b, n \ge 1$. A board of $a \times b$ fields can be covered without overlap by bars of $n$ fields in a row if and only if $n$ divides $a$ or $b$.
:::

One can also see it [by counting colours](A:comb.games.bars). But the world of the complex numbers says more. It says that it does not help to be allowed *negative* bars that take away what others have put there twice. Debts are no help here, because every combination of bars is $0$, with any factors.

:::try bricks
[The seven year old son of Nicolaas de Bruijn](https://en.wikipedia.org/wiki/De_Bruijn%27s_theorem) had bricks of $1 \times 2 \times 4$ and could not fill a box of $6 \times 6 \times 6$ with them. The volume would allow $27$ bricks. Help the father to an explanation.
+++ A hint
Three letters now. Is there one value for all three that makes every brick $0$, whichever way it lies?
+++ Ours
A brick is a product of three factors, $1$, and $1 + x$ and $1 + y + y^2 + y^3$, with the letters $x, y, z$ in some order, times $x^iy^jz^k$. For $x = y = z = i$ with $i^2 = -1$ the long factor is $0$, whichever letter it has. So every brick is $0$. The box is $(1 + i + \dots + i^5)^3 = (1 + i)^3 \neq 0$. So it cannot be done.
:::

## A world where one can compare

On an endless board of squares there are pegs, finitely many, as many as you like, all on one side of a border. They jump as in the game with one player: a peg jumps over a neighbour, along a row or a column, onto the empty square behind it, and the neighbour is taken away. *How far beyond the border can a peg get?*

One row is easy, with two pegs. For the second row one needs four, for the third eight, and for the fourth already [twenty](https://en.wikipedia.org/wiki/Conway%27s_Soldiers). John Conway, who invented the game, found that nobody gets to the fifth row, with however many pegs.

Again we give each square a power of $x$. Let the target be a square in the fifth row, and let a square with the distance $n$ from it (counted in steps along rows and columns) have the value $x^n$. A peg that jumps towards the target changes $x^{n+2} + x^{n+1}$ into $x^n$. So we take $x$ with
$$x^2 + x = 1, \quad x = \frac{\sqrt5 - 1}2 = 0.618\dots$$

:::try soldiers
Show that no jump makes the total value larger. Then add up the values of *all* squares on the near side of the border. Why is the fifth row out of reach?
+++ A hint
The nearest row on the near side has the distances $5$, then $6$ twice, $7$ twice, and so on. The next row has everything multiplied by $x$.
+++ Another hint
$1 - x = x^2$ and $1 + x = \frac1x$.
+++ Ours
A jump towards the target keeps the total. In every other jump the peg lands on a square that is not nearer to the target than the square in the middle. As $0 < x < 1$, its new value is at most that of the peg that is taken away, and the value of the jumping peg is lost. So the total gets smaller.

The nearest row has the sum $x^5(1 + 2x + 2x^2 + \cdots) = x^5 \cdot \frac{1 + x}{1 - x}$. All rows together have
$$x^5 \cdot \frac{1 + x}{1 - x} \cdot \frac1{1 - x} = \frac{x^5}{x \cdot x^2 \cdot x^2} = 1 .$$
A peg on the target has the value $x^0 = 1$. But finitely many pegs occupy only a part of the squares. Their value is less than $1$, and it never grows.
:::

The equation $x^2 + x = 1$ makes the good jumps worth nothing. In addition the real numbers know what is larger. So they can also judge the bad jumps, which no equation could forgive. [The whole argument](A:comb.games.soldiers) is a world with an order.

## The best of all worlds

The method has a weak point. We have to *find* a world. Suppose that $f$ does not follow from the equations. Is there always a world that shows it?

There is one, and one gets it for nothing. Take the ring as it is, and simply *declare* two elements to be equal if their difference follows from the equations. One can calculate with this. If $r$ and $r'$ are equal in this sense, and $s$ and $s'$ too, then
$$(r + s) - (r' + s') = (r - r') + (s - s'), \quad rs - r's' = r(s - s') + (r - r')s',$$
and both follow. So sums and products are the same, whichever name one uses. This new ring is written $R/I$, where $I$ is the ideal of all that follows. In it all the equations hold. And *nothing holds in it that does not follow.*

:::law What holds everywhere follows
Let $a_1, \dots, a_k$ and $f$ be elements of a commutative ring $R$. Then $f = 0$ follows from $a_1 = 0, \dots, a_k = 0$ if and only if the following holds: whenever a ring map from $R$ to a commutative ring sends all $a_i$ to $0$, it also sends $f$ to $0$.
:::

*Proof.* If $f = r_1a_1 + \dots + r_ka_k$, each such map sends $f$ to $0$. Conversely apply the condition to the map from $R$ to $R/I$ that gives each element its new name. It sends all $a_i$ to $0$, so it sends $f$ to $0$. That is, $f$ is in $I$. $\square$

So there are no truths without a proof here. What holds in every world can be calculated, with finitely many steps. This is not to be taken for granted.

:::read R:dev.ring.quotient.kill.what-else-is-zero | What else becomes zero?
How one calculates in such a ring, and how one finds out what has become of the old elements.
:::

:::read R:dev.ring.quotient.kill.maps-out | Which maps leave a quotient?
Whoever wants to leave the new ring must respect the equations, and need not do anything else.
:::

But the new ring is often as hard to understand as the question. We would prefer worlds that we know, numbers above all. When are they enough?

# A contradiction or a world
@ Is there a solution, if nothing speaks against it?

It may happen that $1 = 0$ follows. From $6 = 0$ and $35 = 0$ it does, since $1 = 6 \cdot 6 - 35$. Then everything follows, and no world is left but the one in which there is only $0$. We call this a *contradiction*.

Suppose that there is no contradiction. Then $R/I$ is a world with $1 \neq 0$. But it may be a poor one, where one cannot divide. We would like to have a *field*, a commutative ring with $1 \neq 0$ in which every element other than $0$ has an inverse.

:::try more
Let there be no contradiction. Show: if one element of $R/I$ has no inverse, one can impose one more equation, and there is still no contradiction. What does one get if one does this as long as possible?
+++ A hint
Let $c$ be an element without an inverse, $c \neq 0$. Impose $c = 0$.
+++ Ours
After $c = 0$ is imposed, a contradiction would mean $1 = rc$ in $R/I$. But $c$ has no inverse. So there is none. The world has become smaller, since $c$ was not $0$ before.

If one goes on until no such $c$ is left, every element other than $0$ has an inverse. So one has reached a field.
:::

Does this come to an end? In many cases one can see it. In general it is a theorem that [one can always go to the end](A:ring.maximal.above), even if infinitely many steps are needed. So we have:

:::law A contradiction or a world
Let equations $a = 0$ be given for some elements $a$ of a commutative ring $R$, finitely or infinitely many. Either $1 = 0$ follows from finitely many of them, or there is a field and a ring map from $R$ to this field that sends all these elements to $0$.
:::

Not both can be true, since a ring map sends $1$ to $1$, and in a field $1 \neq 0$. *So either there is a calculation that ends in $1 = 0$, or there is a solution.* One of the two must exist. Let us use this for something that has nothing to do with calculating.

## Three colours

Some points are joined by lines. Give each point one of three colours, so that two points that are joined never have the same colour.

:::piece net
:::

*Press a point to change its colour.* Two of the nets can be coloured, and two cannot.

Take the three complex numbers with $z^3 = 1$ as the colours. For each point $v$ we take a letter $x_v$ and write down $x_v^3 = 1$. For two points $v$ and $w$ that are joined we want $x_v \neq x_w$. This is not an equation. But we have $x_v^3 - x_w^3 = 0$, that is,
$$(x_v - x_w)(x_v^2 + x_vx_w + x_w^2) = 0,$$
and so we ask for $x_v^2 + x_vx_w + x_w^2 = 0$.

:::try cubes
Show: a net can be coloured with three colours if and only if $1 = 0$ does not follow from these equations. The coefficients are rational numbers.
+++ A hint
In one direction put in the three complex numbers. In the other direction you get a field, but you do not know which. How many solutions has $z^3 = 1$ in it?
+++ Another hint
Can $x_v = x_w$ hold in that field for two joined points?
+++ Ours
Let there be a colouring. Put for $x_v$ the complex number that belongs to the colour of $v$. All equations hold, so $1 = 0$ cannot follow.

Conversely, suppose that there is no contradiction. Then there is a field $K$, to which the rational numbers are mapped too, and elements $x_v$ of $K$ that satisfy all equations. In a field $z^3 = 1$ has at most three solutions. So the $x_v$ have at most three different values, and these are our colours. If $v$ and $w$ were joined and $x_v = x_w$, the second equation would say $3x_v^2 = 0$. But $3$ has an inverse, because $\frac13$ is a rational number, and $x_v$ has one, because $x_v \cdot x_v^2 = 1$. So this would give $1 = 0$, which does not hold in a field.
:::

So if a net cannot be coloured, there is a calculation that proves it. One can even find such calculations by hand.

:::try triangle
Let $u, v, w$ be three points of which any two are joined. Show that $x_u + x_v + x_w = 0$ follows. Then show that four points of which any two are joined lead to $1 = 0$. And what about a wheel, a ring of five points and a sixth one in the middle that is joined with all of them?
+++ A hint
Subtract the equation for $u, w$ from the one for $u, v$.
+++ Another hint
From $x_v^2 + x_vx_w + x_w^2 = 0$ follows $(x_v - x_w)^2 = -3x_vx_w$.
+++ Ours
Write $u, v, w$ for the letters too. Then $(u^2 + uv + v^2) - (u^2 + uw + w^2) = (v - w)(u + v + w)$. So this is $0$. Multiply it by $v - w$. As $(v - w)^2 = -3vw$, we get $-3vw(u + v + w) = 0$. Now multiply by $v^2w^2$ and by $-\frac13$. This gives $u + v + w = 0$.

If a fourth point $z$ is joined with $u$ and $v$ too, then $u + v + z = 0$, so $z = w$. If $z$ and $w$ are also joined, then $0 = z^2 + zw + w^2 = 3w^2$, and so $1 = 0$.

In the wheel let $m$ be the middle and $r_1, \dots, r_5$ the ring. The triangles $m, r_1, r_2$ and $m, r_2, r_3$ give $r_1 = r_3$. In the same way $r_3 = r_5$, then $r_5 = r_2$. But $r_1$ and $r_2$ are joined, and so $1 = 0$.
:::

The calculation is exactly what one says when one argues with colours: "the third point of a triangle has the third colour". But the theorem says that a calculation exists for every net that cannot be coloured, however large and tangled it is.

## Infinitely many countries

:::try infinite
A net has infinitely many points. Suppose that every finite part of it can be coloured with three colours. Show that the whole net can be coloured.
+++ A hint
How many equations does a calculation use?
+++ Ours
Suppose not. Then the equations of the whole net have no solution in any field, in which the rational numbers are contained. For from such a solution we got a colouring, and it did not matter how many points there were. So $1 = 0$ follows. But this is a finite sum $r_1a_1 + \dots + r_ka_k = 1$. In the equations $a_1, \dots, a_k$ only finitely many points occur. So already for the net of these points and of the lines between them $1 = 0$ follows. Then this finite part cannot be coloured, against the assumption.
:::

:::law Colouring without end
Let $k \ge 1$. If each finite part of a net can be coloured with $k$ colours so that joined points have different colours, the whole net can be coloured in this way.
:::

*Proof.* For $k = 1$ it is clear, since then no two points are joined. For $k \ge 2$ take $x_v^k = 1$ for each point and $x_v^{k-1} + x_v^{k-2}x_w + \dots + x_w^{k-1} = 0$ for joined points. The argument is the same. If $x_v = x_w$, the second equation says $kx_v^{k-1} = 0$, and $k$ and $x_v$ have inverses. $\square$

This is [a theorem of Nicolaas de Bruijn and Paul Erdős](https://en.wikipedia.org/wiki/De_Bruijn%E2%80%93Erd%C5%91s_theorem_(graph_theory)) from 1951. It has [other proofs](A:logic.models.colouring), and the thought is always the same one: a contradiction is a finite thing.

:::answer 1
There are now two ways to be sure, one for "follows" and one for "does not follow". **What follows when one lets something be zero?** Say it again, and say how one finds out.
:::

# Rules that quarrel
@ Can one decide it without an idea?

We know what it means that something follows. But we still need an idea each time, factors or a world. Can one find out by a procedure that never needs an idea?

With one letter one can. From $x^2 - x + 1 = 0$ make a *rule*: replace $x^2$ by $x - 1$, wherever it stands. The degree gets smaller, and in the end there is something of the form $a + bx$. Do this with $x^7 - x$:
$$x^3 \to x \cdot (x - 1) = x^2 - x \to -1, \quad x^6 \to 1, \quad x^7 - x \to 0 .$$
What ends at $0$ follows. And if something else than $0$ is left, it does not follow, since a multiple of $x^2 - x + 1$, other than $0$, has at least the degree $2$. This is division with remainder.

With several equations and several letters there is a difficulty that one can study with small change.

## Small change

In a purse there are cents ($1$), nickels ($5$), dimes ($10$) and quarters ($25$). A machine exchanges coins, always for fewer:

*five cents for a nickel, two nickels for a dime, a nickel and two dimes for a quarter.*

One puts a purse into the machine, and it works until it cannot exchange anything any more.

:::piece coins
:::

*Find a purse that ends in two different ways, depending on which exchange you do first.* Then switch on the fourth rule.

:::try quarrel
Which is the smallest purse with two different ends? Which exchange is missing?
+++ A hint
Two exchanges can only disturb each other if they want the same coin.
+++ Ours
Two nickels and two dimes, worth $30$ cents. One can exchange the two nickels, and has three dimes. Or one exchanges a nickel and the two dimes, and has a nickel and a quarter. Both purses can go no further. So *three dimes for a nickel and a quarter* should be a rule too. It is true, the values agree. But the machine had not been told.
:::

This is the thought of Bruno Buchberger, from his [doctoral thesis of 1965](https://en.wikipedia.org/wiki/Gr%C3%B6bner_basis). *Look for the places where two rules quarrel. If the two ways end differently, make a new rule out of it. Go on until no quarrel is left.*

:::law When nobody quarrels
A machine has finitely many exchanges, and each of them makes the number of coins smaller. Suppose that for any two exchanges that are possible in the same purse one can go on after the one and after the other in such a way that one reaches the same purse. Then each purse has exactly one end, whatever one does.
:::

*Proof.* Each purse has an end, as the number of coins cannot fall for ever. Suppose that some purse has two ends, and take one with as few coins as possible. Call it $P$. On the way to the first end the first step leads to a purse $A$, on the way to the second to a purse $B$. Both have fewer coins than $P$, so each of them has only one end. By assumption one can come from $A$ and from $B$ to the same purse $C$. An end of $C$ is an end of $A$ and of $B$. So $A$ and $B$ have the same end. That contradicts the choice of $P$. $\square$

:::try overlaps
Check the condition for the four rules. How many cases are there really?
+++ A hint
If the two exchanges use different coins, one can do both, in any order.
+++ Another hint
If they want the same coins, it is enough to look at the smallest purse in which both are possible. The other coins stand by.
+++ Ours
The rules with cents and with nickels use different coins, and so on. Three pairs want the same coins. *Two nickels* and *a nickel and two dimes* need at least two nickels and two dimes. The ways lead to three dimes and to a nickel and a quarter, and the new rule joins them. *A nickel and two dimes* and *three dimes* need a nickel and three dimes. The first gives a quarter and a dime. The second gives two nickels and a quarter, and then a dime and a quarter: the same. *Two nickels* and *three dimes* use different coins. So two cases have to be looked at, and both end well.
:::

:::try fewest
Show that with the four rules the machine always ends at the purse that has the smallest number of coins among all purses of the same value.
+++ A hint
What do the purses look like in which no exchange is possible? How many of them are there for a given value?
+++ Ours
In such a purse there are at most four cents, at most one nickel, and at most two dimes, but not a nickel and two dimes. Without the quarters the nickels and dimes are worth $0, 5, 10, 15$ or $20$, each in one way, and the cents add $0$ to $4$. So each value from $0$ to $24$ comes up exactly once. With the quarters this means: for each value there is exactly one purse in which the machine stops.

Now take a purse of the given value with as few coins as possible. No exchange is possible in it, since it would make the number still smaller. So it is the one where the machine stops.
:::

## The same with polynomials

Write $c, n, d, q$ for the coins, and a purse as a product, for instance $n^2d^2$. Then the rules are equations: $c^5 = n$, $n^2 = d$, $nd^2 = q$. And $d^3 = nq$ *follows* from them:
$$d^3 - nq = -d^2(n^2 - d) + n(nd^2 - q) .$$
Both sides of the quarrel stand in this line, each with its factor. So the new rules are never invented. They are always consequences.

For polynomials one does the same thing. One decides for each equation which of its terms shall be replaced by the others, and one looks at the quarrels. That one [may stop when all quarrels are settled](A:ring.groebner.buchberger), and that [this always happens after finitely many steps](A:ring.groebner.algorithm), is the theorem of Buchberger. (One must agree on an order of the terms, so that everything is replaced by something smaller. For the coins it was the number of coins.) After that a machine can decide whether something follows.

:::try decide
Let $x^2 = y$ and $xy = 1$. Use both as rules from left to right, find the quarrel, and add a rule. Which elements are left? Does $x^3 = 1$ follow? Does $x = 1$ follow?
+++ A hint
The two rules quarrel about $x^2y$.
+++ Ours
$x^2y$ becomes $y^2$ by the first rule and $x$ by the second. So $y^2 \to x$ is a new rule. It quarrels with the second one about $xy^2$: this becomes $x \cdot x \to y$ or $1 \cdot y$. That is the same. The first and the third use different letters. So all is settled, and each polynomial ends in exactly one way as $a + bx + cy$.

$x^3 = x \cdot x^2 \to xy \to 1$. So $x^3 = 1$ follows. But $x$ and $1$ are both finished, and they are different. So $x = 1$ does not follow.
:::

One can use this to find equations that nobody has written down.

:::try eliminate
Let $x^2 = 2$ and $y^2 = 3$, and let $s = x + y$. Find an equation for $s$ alone. Is there one of a smaller degree that follows from these two?
+++ A hint
Everything ends as $a + bx + cy + d\,xy$. Calculate $s^2$, $s^3$ and $s^4$ in this form.
+++ Ours
$s^2 = 5 + 2xy$, so $(s^2 - 5)^2 = 4x^2y^2 = 24$, and that is
$$s^4 - 10s^2 + 1 = 0 .$$
There is none of a smaller degree with rational coefficients. The two rules do not quarrel, as they use different letters. So the forms $a + bx + cy + d\,xy$ are all different. Now $1$, $s = x + y$, $s^2 = 5 + 2xy$ and $s^3 = 11x + 9y$. If a combination of these is $0$, the term $xy$ shows that $s^2$ does not occur, then $1$ does not either. And $x + y$ and $11x + 9y$ are no multiples of each other.

The equation has the four solutions $\pm\sqrt2 \pm \sqrt3$. We have only said what the squares of $x$ and $y$ are, and so nobody can know which of the two roots was meant.
:::

It matters here that the letters may change places. If one distinguishes $xy$ from $yx$, one can also look for quarrels, but the search need not end. More than that: [Emil Post and Andrei Markov proved in 1947](https://en.wikipedia.org/wiki/Word_problem_(mathematics)) that there are finite lists of equations between words for which no procedure at all can decide what follows.

# What no world shows
@ What do numbers not see?

Let a machine decide, then. We go back to the worlds, because there is something that we have passed over. By our law, $f$ follows if it is $0$ in *every* commutative ring where the equations hold. If we look only into fields, do we see enough?

:::try table
A table of four numbers has the square $0$:
$$\begin{pmatrix} a & b \\ c & d \end{pmatrix}^2 = \begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix} .$$
Show that then $a + d = 0$, if the entries are in a field.
+++ A hint
Write down the four equations. Two of them contain the factor $a + d$.
+++ Ours
The equations are $a^2 + bc = 0$, $b(a + d) = 0$, $c(a + d) = 0$ and $bc + d^2 = 0$. Suppose that $a + d \neq 0$. Then $b = c = 0$, so $a^2 = 0$ and $d^2 = 0$. So $a = d = 0$, and $a + d = 0$ after all.
:::

This holds in every field. Does $a + d = 0$ then *follow* from the four equations? All four are of the second degree, so every combination of them has only terms of degree two and higher. But $a + d$ has degree one. *It does not follow.*

So there must be a world in which the table has the square $0$ and $a + d$ is not $0$. One is easy to give. Take a ring with an element $e \neq 0$ for which $e^2 = 0$, for example the clock with $4$ hours and $e = 2$. There
$$\begin{pmatrix} e & 0 \\ 0 & 0 \end{pmatrix}^2 = 0, \quad a + d = e \neq 0 .$$
An element whose square is $0$ is what fields do not see. In a field it would have to be $0$ itself.

:::try cube
So $a + d$ does not follow. But show that $(a + d)^3 = 0$ follows. And $(a + d)^2 = 0$? The coefficients are rational numbers.
+++ A hint
Let $t = a + d$. What is $t \cdot (a - d)$?
+++ Ours
$t(a - d) = a^2 - d^2 = (a^2 + bc) - (bc + d^2) = 0$. So $ta = td$, and $t^2 = t(a + d) = 2ta$. So $t^3 = 2t^2a = 4ta^2$. But $a^2 = -bc$, so $t^3 = -4tbc = -4c \cdot (tb) = 0$.

$t^2 = 0$ does not follow. The second degree of a combination is a combination of the four expressions with numbers as factors, and in none of these there is a term $ad$. But $t^2 = a^2 + 2ad + d^2$ has one. There is a world for it too: take $u$ and $v$ with $u^2 = v^2 = 0$, but $2uv \neq 0$, and the table with $u$ and $v$ on the diagonal.
:::

:::try clock
On the clock with $72$ hours, which hours become $0$ in every field to which this clock can be mapped? Which of them have a power that is $0$?
+++ A hint
If the clock is mapped to a field, $72 = 0$ holds there.
+++ Ours
In such a field $72 = 2^3 \cdot 3^2$ is $0$. So $2 = 0$ or $3 = 0$. If the number $a$ is a multiple of $6$, it is $0$ in both cases. If $a$ is not even, the clock with $2$ hours, which is a field, does not send it to $0$. If $a$ is not divisible by $3$, the clock with $3$ hours does not. So it is exactly the multiples of $6$ that become $0$.

They are also the ones with a power that is $0$: $6^3 = 216 = 3 \cdot 72$. And if a power of $a$ is divisible by $72$, then $2$ and $3$ divide $a$.
:::

## A trick with one more letter

The fields said that $a + d$ is $0$. That was not quite right, but it was not quite wrong either: some power is $0$. This is always so.

:::law What fields see
Let $a_1, \dots, a_k$ and $f$ be elements of a commutative ring $R$. The following two statements say the same.
1. Whenever a ring map from $R$ to a field sends all $a_i$ to $0$, it sends $f$ to $0$.
2. For some $m \ge 1$ the equation $f^m = 0$ follows from $a_1 = 0, \dots, a_k = 0$.
:::

:::try rabinowitsch
The second statement gives the first, since in a field $f^m = 0$ means $f = 0$. Prove the converse.
+++ A hint
"$f$ is not $0$" is not an equation. But in a field one can say it with one more letter $t$ and one equation.
+++ Another hint
$1 - tf = 0$. Now use "a contradiction or a world". And how can $1 - tf$ have an inverse among the polynomials in $t$?
+++ Ours
Add to $R$ a letter $t$, and to the equations $1 - tf = 0$. In a field all these cannot hold together: $f$ would be $0$, and so $1 = 0$. So there is a contradiction, that is, $1$ is a combination of the $a_i$ and of $1 - tf$, with polynomials in $t$ as factors.

Read this in the ring $S = R/I$, where all $a_i$ are $0$. There it says $1 = h(t) \cdot (1 - tf)$ for a polynomial $h(t) = h_0 + h_1t + \dots + h_nt^n$ with coefficients in $S$. Compare the coefficients: $h_0 = 1$, then $h_1 = h_0f = f$, $h_2 = h_1f = f^2$, and so on up to $h_n = f^n$. And before $t^{n+1}$ stands $0 = h_nf = f^{n+1}$. So $f^{n+1} = 0$ in $S$, and that means that $f^{n+1}$ is in $I$.
:::

The trick is known by the name of [J. L. Rabinowitsch, 1929](https://en.wikipedia.org/wiki/Rabinowitsch_trick). At its heart is a sum that we want to stop: the inverse of $1 - tf$ can only be $1 + tf + t^2f^2 + \cdots$, and this is a polynomial only if the powers of $f$ come to an end.

If the equations are polynomials in finitely many letters with complex coefficients, one does not even need all fields. [The complex numbers alone are enough](A:ring.comm.weak-nullstellensatz): if there is no contradiction, there is a solution in complex numbers.

## Two or three

A point moves through space, and at the time $t$ it is at $x = t^3$, $y = t^4$, $z = t^5$. Its path satisfies
$$y^2 = xz, \quad x^3 = yz, \quad z^2 = x^2y .$$

:::try curve
Show that these three equations describe exactly this path: every solution in complex numbers is $(t^3, t^4, t^5)$ for some $t$. Then show that two equations are enough, $y^2 = xz$ and $x^5 + z^3 = 2x^2yz$.
+++ A hint
If $x \neq 0$, try $t = \frac yx$.
+++ Another hint
For the second part calculate $(x^3 - yz)^2$, with $y^2 = xz$.
+++ Ours
If $x = 0$, then $y = 0$ and $z = 0$, so $t = 0$. If $x \neq 0$, let $t = \frac yx$. Then $z = \frac{y^2}x = t^2x$, and $x^3 = yz = tx \cdot t^2x = t^3x^2$, so $x = t^3$. So $y = tx = t^4$ and $z = t^2x = t^5$.

If $y^2 = xz$, then
$$(x^3 - yz)^2 = x^6 - 2x^3yz + y^2z^2 = x\,(x^5 - 2x^2yz + z^3) .$$
So let the two equations hold. If $x \neq 0$, then $x^3 = yz$, and together with $y^2 = xz$ this was all that we used above. If $x = 0$, then $y = 0$ and $z^3 = 0$, so $z = 0$. Conversely the point on the path satisfies both.
:::

So two equations have the same solutions as three. Do the three then *follow* from the two? No.

:::try three
Show that among all equations that hold on the path no two can be chosen from which all others follow.
+++ A hint
Give $x$, $y$ and $z$ the weights $3$, $4$ and $5$. Which weights have $y^2 - xz$, $x^3 - yz$ and $z^2 - x^2y$?
+++ Ours
A term $x^iy^jz^k$ becomes $t^{3i + 4j + 5k}$. Call the exponent its weight. If an expression is $0$ on the path, its part of each single weight is. The weights $0, 3, 4, 5, 6, 7$ belong to one term each, $1, x, y, z, x^2, xy$, and no term has the weight $1$ or $2$. So there is no equation of a weight below $8$. Our three have the weights $8$, $9$ and $10$, and they are the only ones of these weights, up to a factor.

Suppose that all follow from two expressions $f$ and $g$. In a combination $rf + sg$ only the constant terms of $r$ and $s$ can contribute to the weights $8$, $9$ and $10$, since each letter adds at least $3$, and $8 + 3 = 11$. So these parts are combinations of two things, with numbers as factors. But our three are independent, as they have different weights.
:::

What the solutions show and what follows are two different things. The two equations describe the path, but they forget that $x^3 - yz$ is $0$ and remember only that its square is.

:::read R:dev.ring.quotient.kill.polynomial-ring | What is a polynomial ring for?
Here a letter was added so that something could be said about it. What makes a letter free?
:::

:::answer 2
Fields see almost everything. **What follows when one lets something be zero?** What do you have to add now?
:::

# Your turn
@ Which equations, and which world?

In each problem something is imposed. Write it as equations. Then look for factors, or for a world.

## Four problems

:::try pegs
**The last peg.** The board has $33$ holes, as in the picture, and there is a peg in each of them except the one in the middle. A move: a peg jumps over a neighbour into the empty hole behind it, along a row or a column, and the neighbour is taken away. At the end one peg is left. Where can it be?
+++ A hint
Write $x^iy^j$ for the hole $i$ steps to the right of the middle and $j$ steps above it, also with negative exponents. A move replaces $1 + x$ by $x^2$, and calculating with $1 + 1 = 0$ is allowed. Which equation makes a move worth nothing?
+++ Another hint
There is a field with four elements $0, 1, w, w^2$, in which $1 + 1 = 0$ and $1 + w + w^2 = 0$. Put in $x = y = w$, and then $x = w$, $y = w^2$.
+++ Ours
In the field with four elements $w^3 = 1$ and $1 + w = w^2$. So a move does not change the sum over all pegs, if each peg counts $w^{i + j}$, in whichever direction one jumps. The same holds with $w^{i - j}$, since $w^2$ satisfies $1 + w^2 = w = w^4$ too.

Three holes side by side count $w^k(1 + w + w^2) = 0$. The full board consists of $11$ such threes, so it counts $0$. Without the middle it counts $1$. So for the last peg $w^{i + j} = 1$ and $w^{i - j} = 1$. So $3$ divides $i + j$ and $i - j$, therefore $2i$ and $2j$, and so $i$ and $j$. On the board these are [only five holes](A:comb.games.solitaire): the middle, and the middle holes of the four outer edges.

Whoever ends at such an edge could have ended in the middle. For the last jump went, say, from $(1, 0)$ over $(2, 0)$ to $(3, 0)$, and instead of that the peg on $(2, 0)$ could have jumped over $(1, 0)$ to $(0, 0)$.
:::

:::piece pegs
:::

*Press a peg, and then the hole into which it shall jump.* The holes it can reach have a gold ring.

:::try coins134
**A strange currency.** In a country there are coins of the values $1$, $3$ and $4$. A machine knows two exchanges: three ones for a three, a one and a three for a four. Find the quarrels, and add rules until every purse has one end with the smallest number of coins. Does it help to begin with the largest coins when one wants to pay $6$?
+++ A hint
Write $a$, $b$, $c$ for the coins. The two rules $a^3 \to b$ and $ab \to c$ quarrel about $a^3b$.
+++ Another hint
One of the new rules does not make the number of coins smaller. Why does the machine still stop?
+++ Ours
From $a^3b$ one gets $b^2$ and $a^2c$. Both are worth $6$. Two coins are better, so $a^2c \to b^2$. This quarrels with $ab \to c$ about $a^2bc$: one gets $b^3$ and $ac^2$, both worth $9$ and with three coins. Choose $b^3 \to ac^2$. The rest is settled. $a^3c$ gives $bc$, and $ab^2 \to bc$. And $ab^3$ gives $b^2c$, and $a^2c^2 \to b^2c$.

A rule never makes the number of coins larger, and the last one, which keeps it, makes the number of threes smaller. The other rules lower the number of coins. So the machine stops. The purses in which it stops are $c^k$, $bc^k$, $b^2c^k$, $ac^k$ and $a^2$. They are worth $4k$, $4k + 3$, $4k + 6$, $4k + 1$ and $2$. So each value comes up exactly once. As with the quarters, a purse with the smallest number of coins can be led to this end, and the number does not grow on the way. So the end has the smallest number.

For $6$ the best purse is $3 + 3$. Whoever begins with the largest coin takes $4 + 1 + 1$. That is the rule $a^2c \to b^2$.
:::

:::try sum
**Two that vanish.** In a commutative ring let $u^m = 0$ and $v^n = 0$ with $m, n \ge 1$. Which power of $u + v$ must be $0$? Show that no smaller one must be, if the ring contains the rational numbers.
+++ A hint
Multiply out $(u + v)^k$. Which terms remain?
+++ Ours
$(u + v)^k$ is a sum of terms $u^iv^{k - i}$ with whole numbers before them. If $k = m + n - 1$, then $i \ge m$ or $k - i \ge n$, so all are $0$.

For $k = m + n - 2$ one term remains, $\binom{k}{m - 1}u^{m-1}v^{n-1}$. In the ring of polynomials in $u$ and $v$, where one imposes just $u^m = 0$ and $v^n = 0$, it is not $0$: every combination of $u^m$ and $v^n$ consists of terms in which $u$ has at least the exponent $m$ or $v$ at least the exponent $n$. So $m + n - 1$ is the right exponent.
:::

:::try square
**Only six colourings.** In a net with at least one point each point is joined to some others, and every point lies in some triangle. Two triangles that share a side are called neighbours. Suppose that from each triangle one can reach each other one by going from neighbour to neighbour, and that the net can be coloured with three colours. Show that there are only six colourings, and that they differ only in the names of the colours.
+++ A hint
What does $x_u + x_v + x_w = 0$ do when one goes to a neighbour?
+++ Ours
In a triangle the three colours are different, and there are six ways to choose them. If two triangles share the side $u, v$, the third point of each is $-x_u - x_v$. So its value is determined. Going from neighbour to neighbour one finds the values of all points, since each lies in some triangle. So the colours of one triangle determine the colouring, and there are at most six. As one may exchange the names of the three colours, there are exactly six.
:::

:::answer 3
**What follows when one lets something be zero?** Answer for the last time, for a friend who knows how to calculate with polynomials and nothing else.
:::

:::ours
**Our answer.** If $a_1, \dots, a_k$ are to be $0$ in a commutative ring, exactly the sums $r_1a_1 + \dots + r_ka_k$ must be $0$ too. The factors are the proof, and it is always finite. What does not follow is shown by a world: a ring map that sends all $a_i$ to $0$ but not the element in question. One such world always exists, the ring in which one has declared all that follows to be $0$.

If $1$ does not follow, there is even a field in which the equations hold. So for each system of equations there is a calculation that ends in $1 = 0$ or a solution in some field. That is why the colours of an infinite net can be found from its finite parts.

Fields do not see everything. What is $0$ in all of them need not follow, but one of its powers does. And for polynomials in finitely many letters over the rational numbers a machine can decide what follows, if it looks for the places where two rules quarrel.
:::

## Still open

Let $s$ and $t$ run through the complex numbers. The points $(s^4, s^3t, st^3, t^4)$ form a surface in a space with the coordinates $a, b, c, d$. (If one looks only at the directions of these points, one has a curve in space.) It is described by four equations,
$$ad = bc, \quad b^3 = a^2c, \quad c^3 = bd^2, \quad ac^2 = b^2d .$$
Are *two* equations enough, as for our path, if in each of them all terms have the same degree? If one calculates not with complex numbers but in a field where $p = 0$ for some prime $p$, the answer is yes. For the complex numbers [this was a well known open question in 2005](https://arxiv.org/abs/math/0511291), and we have found no answer to it since. 
