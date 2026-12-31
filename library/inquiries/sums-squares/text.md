title: On the dots
question: Which squares and cubes have all their corners on the dots?
design: sums-squares
needs: prime factors and calculating with remainders; perpendicular vectors, products of matrices and determinants; in one place an integral
colour: #9a1660
form: chapters

# Set askew
@ Which squares fit on dotted paper?

Take a sheet of dotted paper, on which the neighbouring dots are one unit apart. Draw a square whose four corners are dots. If its sides follow the rows and columns, its area is $1$, $4$, $9$, and so on. But a square may also stand askew.

:::piece board
:::

*Pull the round corner. The square follows, and the numbers below keep the areas you have found. Which areas up to $20$ can you find, and which seem to be missing?*

You only move one corner, and still all four are on dots, every time.

:::try corners
Start in a corner of the square and walk along a side: $a$ to the right and $b$ up, where $a$ and $b$ are whole numbers, perhaps negative or $0$, but not both $0$. How does one walk along the next side? Why does one arrive at a dot again?
+++ Ours
A quarter turn to the left carries the step "$a$ to the right, $b$ up" to "$a$ up, $b$ to the left". So the next side is $-b$ to the right and $a$ up. These are whole numbers again. The other two sides are the same steps backwards. So if one side leads from a dot to a dot, all corners are dots.
:::

:::try area
Find the area of the square with the side "$a$ to the right, $b$ up". Do not use the theorem of Pythagoras, but find it on the way: draw a larger square around the askew one, with sides along the rows and columns.
+++ A hint
Let $a$ and $b$ be positive. The larger square contains the askew one and four triangles in the corners.
+++ Ours
Let $a, b > 0$. The larger square has the side $a + b$. In each of its corners there is a right triangle with the short sides $a$ and $b$. So the askew square has the area
$$(a + b)^2 - 4 \cdot \frac{ab}2 = a^2 + b^2 .$$
If $a$ or $b$ is negative, the picture is the same after a turn or in a mirror. If one of them is $0$, the square is not askew, and the formula holds too.
:::

So the areas are exactly the numbers $1, 2, 3, \dots$ that are a **sum of two squares** of whole numbers, where $0$ counts as a square. Up to $20$ these are $1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20$. The areas $3, 6, 7, 11, 12, 14, 15, 19$ are missing.

*Do you see a rule in this list?*

:::try four
Show that no number that leaves $3$ on division by $4$ occurs. Which of the missing areas does this explain?
+++ A hint
What does a square leave on division by $4$?
+++ Ours
An even number has a square that is divisible by $4$. An odd number $2m + 1$ has the square $4(m^2 + m) + 1$, which leaves $1$. So a sum of two squares leaves $0$, $1$ or $2$. This explains $3, 7, 11, 15, 19$, but not $6, 12, 14$.
:::

For the others something else is responsible.

:::try three
Suppose that a square on the dots has an area that is divisible by $3$. Show that $3$ divides both $a$ and $b$. What follows for the area? Which of $3, 6, 12, 15, 21, 24, 27$ are possible?
+++ A hint
Which remainders can $a^2$ leave on division by $3$?
+++ Ours
A number that is not divisible by $3$ is $3m \pm 1$, and its square leaves $1$. So $a^2 + b^2$ leaves $0$, $1$ or $2$, and $0$ only if both $a$ and $b$ are divisible by $3$.

Then $a = 3a'$ and $b = 3b'$, and the area is $9(a'^2 + b'^2)$. So with $3$ also $9$ divides the area, and after division by $9$ an area of a square on the dots remains. This excludes $3, 6, 12, 15, 21, 24$. With $27$ there would remain $3$, which has just been excluded.
:::

This explains $6$ and $12$. For $14$ it will be the $7$.

So the factor $3$ enters only in pairs. The $5$ is different: it occurs alone, with $5 = 2^2 + 1^2$. *What does $5$ have that $3$ does not have?*

:::answer 0
**Which squares fit on the dots?** And what do you expect for cubes, if the dots fill the whole space? Write down what you believe now.
:::

:::found
A square on the dots has the area $a^2 + b^2$. The factor $3$ occurs in such an area only in pairs. Numbers that leave $3$ on division by $4$ never occur.
:::

# A pattern that turns
@ What makes a prime number an area?

Put many askew squares of area $5$ side by side, so that they cover the sheet. Their corners form a pattern, a *lattice*, and it contains one dot in five. If the side is $(2, 1)$, for example, every fifth dot in each column is a corner.

Now go the other way round. Do not begin with squares, but with a pattern, and look for the squares in it.

Take a whole number $p \ge 1$ and a whole number $n$. In the row with the number $y$ colour the dots at the places $x$ for which
$$p \quad\text{divides}\quad y - nx .$$
In each column $x$, exactly every $p$th dot is coloured: those with $y = nx$, $nx + p$, $nx - p$ and so on.

:::piece pattern
:::

*Choose $p$ and then $n$. The rings show where the coloured dots go if one turns the sheet by a quarter turn. Find an $n$ for which they all fall on coloured dots. For which $p$ is there one?*

:::try turn
The quarter turn carries the dot $(x, y)$ to $(-y, x)$. Show: the pattern falls on itself exactly if $p$ divides $n^2 + 1$.
+++ A hint
The dot $(1, n)$ is coloured. Where does it go?
+++ Ours
The dot $(1, n)$ is coloured, and it goes to $(-n, 1)$. This is coloured exactly if $p$ divides $1 - n \cdot (-n) = 1 + n^2$. So the condition is necessary.

Now let $p$ divide $n^2 + 1$, and let $(x, y)$ be coloured, so $y = nx + pt$ with a whole number $t$. For $(-y, x)$ we have to look at
$$x - n(-y) = x + n(nx + pt) = (1 + n^2)x + p\,nt .$$
This is divisible by $p$. So each coloured dot goes to a coloured dot. After four quarter turns everything is back where it was. So each coloured dot is also reached, and the pattern falls on itself.
:::

If the pattern survives the turn, it can be nothing but a pattern of squares.

:::law A pattern that survives the turn
Let $p$ divide $n^2 + 1$, $p \ge 1$. Then the coloured dots are the corners of equal squares that cover the plane. Each square has the area $p$. So $p$ is a sum of two squares.
:::

:::try squares
Prove it. Let $v$ be a coloured dot other than $(0, 0)$ that lies as near as possible to $(0, 0)$, and let $w$ be the place to which the quarter turn carries it.
+++ A hint
If two dots are coloured, so are their sum and their difference, taken coordinate by coordinate. So the corners of all squares that one builds from $v$ and $w$ are coloured. Why is no other dot coloured?
+++ Another hint
Suppose that a coloured dot lies in one of the squares and is not a corner of it. How far away is the nearest corner?
+++ Ours
If $p$ divides $y - nx$ and $y' - nx'$, it divides the sum and the difference. So sums and differences of coloured dots are coloured. By assumption $w$ is coloured too. So all dots $kv + lw$ with whole numbers $k, l$ are coloured, and they are the corners of squares with the side $s$, the length of $v$, that cover the plane.

Let $u$ be any coloured dot. It lies in one of these squares, perhaps on the edge. The nearest corner of this square is at most half a diagonal away, that is, at most $\frac{s}{\sqrt2} < s$. The difference between $u$ and this corner is a coloured dot nearer to $(0, 0)$ than $v$. So it is $(0, 0)$, and $u$ is a corner.

Now the area. We know two ways to write the coloured dots. They are the dots $kv + lw$ with whole numbers $k, l$. By the rule $y = nx + pt$ they are also the dots $x\,(1, n) + t\,(0, p)$ with whole numbers $x, t$. So each of the pairs $v, w$ and $(1, n), (0, p)$ can be written with whole numbers by the other one. Write this with two tables $M$ and $N$ of whole numbers: the one leads from the first pair to the second, and the other leads back. As $v$ and $w$ are perpendicular and not $0$, the product $NM$ can only be the unit table, with $1$ in the diagonal and $0$ elsewhere. So $\det N \cdot \det M = 1$. Both determinants are whole numbers, so they are $1$ or $-1$.

So the determinants of the two pairs are equal up to the sign. With $v = (a, b)$ and $w = (-b, a)$ the first one is $a \cdot a - b \cdot (-b) = a^2 + b^2 = s^2$. The second one is $1 \cdot p - n \cdot 0 = p$. So $p = s^2 = a^2 + b^2$.
:::

For $p = 13$ the piece finds $n = 5$, since $26 = 5^2 + 1$, and in the pattern lies the square with the side $(3, 2)$. We did not have to look for the two squares. One multiple of $13$ that is a square plus $1$ was enough. [Euclid's algorithm for $13$ and $5$](R:dev.nt.squares.descent.times-one-hundred-and-thirty) finds them too.

## Which primes have such a number?

:::try none
Let $p$ be a prime that leaves $3$ on division by $4$. Show that $p$ divides no number $n^2 + 1$. Use the theorem of Fermat: if $p$ does not divide $n$, then $p$ divides $n^{p-1} - 1$.
+++ A hint
Suppose that $n^2$ leaves the same remainder as $-1$. The number $\frac{p - 1}2$ is odd.
+++ Ours
Suppose that $p$ divides $n^2 + 1$. Then $p$ does not divide $n$. Modulo $p$ we have $n^2 = -1$, so
$$n^{p-1} = (n^2)^{\frac{p-1}2} = (-1)^{\frac{p-1}2} = -1 ,$$
because $\frac{p-1}2$ is odd. By Fermat's theorem it is $1$. So $p$ divides $2$. But $p \ge 3$.
:::

:::try some
Let $p = 4m + 1$ be a prime, and let $n = 1 \cdot 2 \cdot 3 \cdots 2m$. Show that $p$ divides $n^2 + 1$. Use [Wilson's theorem](A:grp.foundations.wilson-theorem): $p$ divides $(p - 1)! + 1$.
+++ A hint
In $1 \cdot 2 \cdots 4m$ put the first factor with the last one, the second with the last but one, and so on.
+++ Ours
Modulo $p$ we have $4m = -1$, $4m - 1 = -2$, and so on down to $2m + 1 = -2m$. So
$$(p - 1)! = (1 \cdot 2 \cdots 2m) \cdot (-1)(-2) \cdots (-2m) = (-1)^{2m}\,n^2 = n^2 .$$
By Wilson's theorem this is $-1$ modulo $p$.
:::

So the primes $5, 13, 17, 29, 37, \dots$ are areas, and $2 = 1 + 1$ is one too. The primes $3, 7, 11, 19, \dots$ are not. [Fermat's theorem on two squares has a page of its own](A:ring.gauss.fermat), with other proofs.

## Squares on the corners of squares

What about $65 = 5 \cdot 13$? One can treat the corners of large squares like a new dotted paper.

:::piece nest
:::

*The thin lines are the new paper. Its cells are squares on the old dots. Choose a cell, and draw a square on the new paper. Make the area $65$. In how many different positions can you do it? Squares that differ only by a shift count as one position.*

:::try nest
Show without calculation: if $m$ and $n$ are areas of squares on the dots, so is $mn$.
+++ Ours
Cover the plane with squares of the area $m$ on the dots. Their corners are a dotted paper on which the distances are $\sqrt m$ times as large and the areas $m$ times as large. On this paper draw the square that has the area $n$ on the ordinary paper. Its corners are corners of the first squares, so they are dots. Its area is $mn$.
:::

With coordinates: if the cell has the side $(a, b)$, the step "$c$ along, $d$ across" is
$$c\,(a, b) + d\,(-b, a) = (ac - bd,\ bc + ad) ,$$
and so $(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (bc + ad)^2$.

:::law The areas of the squares on the dots
A whole number $n \ge 1$ is the area of a square on the dots if and only if every prime that leaves $3$ on division by $4$ occurs in $n$ an even number of times.
:::

:::try whole
Put the proof together. One step is still missing: if a prime $p$ that leaves $3$ on division by $4$ divides $a^2 + b^2$, it divides $a$ and $b$.
+++ A hint
Suppose that $p$ does not divide $a$. Then there is a number $n$ for which $p$ divides $b - na$.
+++ Ours
*The missing step.* Suppose that $p$ divides $a^2 + b^2$, but not $a$. Then the multiples of $a$ leave all remainders modulo $p$, so there is an $n$ with $na = b$ modulo $p$. So $0 = a^2 + b^2 = a^2(1 + n^2)$ modulo $p$. As $p$ does not divide $a$, it divides $1 + n^2$. We have seen that this is impossible. So $p$ divides $a$, and then it divides $b^2$ and $b$.

*Only these numbers.* Let $n = a^2 + b^2$, and let $p$ be such a prime that divides $n$. Then $a = pa'$, $b = pb'$ and $n = p^2(a'^2 + b'^2)$. The same can be said of the smaller number $\frac n{p^2}$. So $p$ is taken away in pairs until it no longer occurs.

*All these numbers.* Such an $n$ is a product of factors $2$, of primes that leave $1$ on division by $4$, and of squares $p^2$. Each of them is an area. Then so is the product.
:::

:::answer 1
**Which squares fit on the dots?** Say it now for an area that is given with its prime factors. And what changes, do you think, if the dots fill the space?
:::

:::found
If $p$ divides $n^2 + 1$, a pattern of dots survives a quarter turn, and it is made of squares with the area $p$. Areas can be multiplied, by drawing on the corners of squares. The primes that leave $3$ on division by $4$ occur only in pairs.
:::

# Into space
@ Does more room help?

Now let the dots fill the space, one at each point with three whole coordinates. There are new distances. From $(0, 0, 0)$ to $(1, 1, 1)$ it is $\sqrt3$, a length that does not exist on the paper. ([Not every $\sqrt n$ is a distance in space](R:dev.nt.squares.three.a-line-through-a-sphere): $\sqrt7$ is still missing.) So perhaps there is a square with the area $3$ at last.

:::try sides
Look for a square with the area $3$ in space. Its sides are two steps $u$ and $v$ with whole coordinates, both of the length $\sqrt3$ and perpendicular to each other.
+++ A hint
Which steps have the length $\sqrt3$? When are $u = (u_1, u_2, u_3)$ and $v$ perpendicular?
+++ Ours
$u_1^2 + u_2^2 + u_3^2 = 3$ is possible only with $\pm1, \pm1, \pm1$. The same holds for $v$. They are perpendicular if $u_1v_1 + u_2v_2 + u_3v_3 = 0$. But this is a sum of three numbers $\pm1$, so it is odd. There is no such square.
:::

With $6 = 4 + 1 + 1$ and $11 = 9 + 1 + 1$ it fails as well. This is no accident.

:::law Space does not help
A number $n$ is the area of a square with its corners on the dots of space if and only if it is the area of a square on dotted paper.
:::

The proof has a helper. Two steps $u$ and $v$ in space have a third one that is perpendicular to both,
$$w = (u_2v_3 - u_3v_2,\ u_3v_1 - u_1v_3,\ u_1v_2 - u_2v_1) .$$
If $u$ and $v$ are perpendicular and both have the length $\sqrt n$, then $w$ has the length $n$, because in general $|w|^2 = |u|^2|v|^2 - (u \cdot v)^2$. And its coordinates are whole numbers. This helper is called the *cross product* of $u$ and $v$.

:::try helper
Let $u, v$ be the sides of a square with the area $n$ on the dots of space, and let $w$ be as above. Show for each of the three coordinates:
$$n\,(u_i^2 + v_i^2) + w_i^2 = n^2 .$$
+++ A hint
Make $u$, $v$ and $w$ into three perpendicular steps of the length $1$, and write them as the rows of a table. What do you know about its columns?
+++ Ours
The steps $\frac u{\sqrt n}, \frac v{\sqrt n}, \frac wn$ have the length $1$ and are perpendicular to each other. Write them as the rows of a table $T$, and let $T^{\mathsf T}$ be the table with rows and columns exchanged. The product $T\,T^{\mathsf T}$ is the *unit table*, with $1$ in the diagonal and $0$ elsewhere. Then $T^{\mathsf T}T$ is the unit table too, so also the columns of $T$ have the length $1$. For the column $i$ this says
$$\frac{u_i^2}n + \frac{v_i^2}n + \frac{w_i^2}{n^2} = 1 .$$
Multiply by $n^2$.
:::

:::try gain
Prove the law. Let $p$ be a prime that leaves $3$ on division by $4$, and suppose that it occurs in $n$ an odd number of times, say $2e + 1$ times. Show that $p$ divides all coordinates of $u$ and $v$. Why is this the end?
+++ A hint
How often does $p$ occur in $w_i^2$, at least? A square contains each prime an even number of times.
+++ Another hint
Then look at $n\,(u_i^2 + v_i^2) = n^2 - w_i^2$.
+++ Ours
By the equation $n$ divides $w_i^2$. So $p$ occurs in $w_i^2$ at least $2e + 1$ times, and as the number of times is even, at least $2e + 2$ times (or $w_i = 0$). It occurs $4e + 2 \ge 2e + 2$ times in $n^2$. So $p^{2e+2}$ divides $n^2 - w_i^2 = n\,(u_i^2 + v_i^2)$. As $n$ contains only $2e + 1$ factors $p$, the prime $p$ divides $u_i^2 + v_i^2$. By what we know from the paper, it divides $u_i$ and $v_i$. This holds for $i = 1, 2, 3$.

So $p^2$ divides $n = u_1^2 + u_2^2 + u_3^2$. If $e = 0$, this is a contradiction, because then $p$ occurs only once in $n$. If $e \ge 1$, divide $u$ and $v$ by $p$. The result is a square on the dots with the area $\frac n{p^2}$, in which $p$ occurs $2(e - 1) + 1$ times. Repeat this. After $e$ steps $p$ occurs once in the area, and we have just seen that this is impossible.

So in $n$ all such primes occur an even number of times, and $n$ is an area on the paper. The other direction is clear: the paper lies in the space.
:::

## Cubes

A cube on the dots has three sides $u, v, t$ of the same length $\sqrt n$. The third one lies in the direction of the helper $w$. This decides everything about the length.

:::try edge
Show that the edge of a cube with all its corners on the dots of space is a whole number.
+++ A hint
$w$ has the length $n$, and $t$ has the length $\sqrt n$, in the same direction or the opposite one.
+++ Ours
So $w = \pm\sqrt n \cdot t$. Take a coordinate $t_i \ne 0$. Then $\sqrt n = \pm\frac{w_i}{t_i}$ is a fraction. A whole number whose root is a fraction is a square. So $\sqrt n$ is a whole number.
:::

So in space the edges are $1, 2, 3, \dots$, and one might think that all these cubes lie straight. They do not.

:::piece crate
:::

*Each row is one edge of a box. The three lengths are right already. Press a number to change its sign, until all three pairs of edges are perpendicular. Then the box is a cube.*

The rows $(1, 2, 2)$, $(2, 1, -2)$, $(2, -2, 1)$ give a cube with the edge $3$ that stands askew. For the edge $2$ there is none.

:::try powers
Show that a cube on the dots with the edge $1, 2, 4, 8, \dots$ lies straight: each edge is parallel to a row of dots.
+++ A hint
Let $x^2 + y^2 + z^2$ be divisible by $4$. What about $x$, $y$ and $z$?
+++ Ours
A square leaves $0$ or $1$ on division by $4$. So if $4$ divides $x^2 + y^2 + z^2$, all three squares leave $0$, and $x, y, z$ are even. Let $(x, y, z)$ be an edge of the length $2^k$ with $k \ge 1$. Then all coordinates are even. Halve them, and repeat this until the length is $1$. A step of the length $1$ with whole coordinates is $(\pm1, 0, 0)$, $(0, \pm1, 0)$ or $(0, 0, \pm1)$. So the edge was $2^k$ times such a step.
:::

*For every other whole number $m \ge 1$ there is an askew cube with the edge $m$.* Why? In space itself it is not easy to see.

## Two crystals

What is an askew cube good for? Lay a second dotted sheet on the first, and turn it around one dot. After a small turn nearly all dots miss each other. But for some turns many of them meet again.

:::piece turned
:::

*Two whole numbers $p$ and $q$, not both $0$, fix the turn: the point $(1, 0)$ goes to $(a, b)$ divided by $c$, where $a = q^2 - p^2$, $b = 2pq$ and $c = p^2 + q^2$. If $a, b, c$ have a common factor, divide by it first. The dots that meet are gold. Find a turn for which one dot in $13$ meets another one, and one with one in $25$. Can it be one in two, or one in three?*

If a turn around the dot $(0, 0)$ carries another dot $(x, y)$ to a dot $(x', y')$, its cosine and its sine are the fractions
$$\frac{xx' + yy'}{x^2 + y^2} \quad\text{and}\quad \frac{xy' - yx'}{x^2 + y^2} .$$
So it is enough to look at turns of the following kind. Let $a^2 + b^2 = c^2$ with whole numbers that have no common factor, $c \ge 1$, and turn by the angle for which $(c, 0)$ goes to $(a, b)$. Then the dot $(x, y)$ goes to
$$\Bigl(\frac{ax - by}c,\ \frac{bx + ay}c\Bigr) .$$

:::try meet
Show that exactly one dot in $c$ comes to lie on a dot.
+++ A hint
There seem to be two conditions. Show that the second one follows from the first. What do $a$ and $c$ have in common?
+++ Ours
If a prime divided $a$ and $c$, it would divide $b^2$, and $a, b, c$ would have a common factor. So $a$ and $c$ have none.

Suppose that $c$ divides $ax - by$. Then
$$a\,(bx + ay) = b\,(ax - by) + (a^2 + b^2)\,y$$
is divisible by $c$, and so $c$ divides $bx + ay$. So there is only one condition: $c$ divides $ax - by$. For each $y$ exactly one $x$ among $c$ neighbouring numbers satisfies it, because the multiples of $a$ leave all remainders on division by $c$.
:::

For $3^2 + 4^2 = 5^2$ it is one dot in five.

:::try share
What can one say about $c$? Show first that $c$ is odd, and then that each prime factor of $c$ leaves $1$ on division by $4$.
+++ A hint
A prime that leaves $3$ on division by $4$ and divides $a^2 + b^2$ divides $a$ and $b$.
+++ Ours
If $c$ were even, $4$ would divide $a^2 + b^2$, and $a$ and $b$ would be even as well. If a prime that leaves $3$ on division by $4$ divided $c$, it would divide $a^2 + b^2$ and so $a$ and $b$. In both cases there would be a common factor. So only primes that leave $1$ are left. On paper there is no turn for which one dot in three meets another one.
:::

In space one dot in three is possible. The askew cube with the edge $3$ shows how to lay the dots on each other: divide its three edges by $3$, and send the straight unit steps to them.

:::try mirror
The dot $(x, y, z)$ goes to $\frac13(x + 2y + 2z,\ 2x + y - 2z,\ 2x - 2y + z)$. Show that one dot in three comes to lie on a dot. Which dots do not move at all?
+++ Ours
We have $2 = -1$ modulo $3$. So the three sums are $x - y - z$, $-(x - y - z)$ and $-(x - y - z)$ modulo $3$. All of them are divisible by $3$ exactly if $x - y - z$ is. For given $y$ and $z$ this is so for every third $x$.

A dot does not move if $x + 2y + 2z = 3x$, that is, $x = y + z$. Then the other two coordinates are $\frac13(3y)$ and $\frac13(3z)$, so they stay too. The map is the mirror whose plane is $x = y + z$, and this plane is full of dots.

If one also sends each dot $(x, y, z)$ to $(-x, -y, -z)$, which carries the dots to themselves, the mirror becomes a turn: the half turn around the line through $(0, 0, 0)$ and $(1, -1, -1)$. For it too, one dot in three comes to lie on a dot.
:::

In a metal such as copper the atoms sit at the corners and in the middles of the faces of cubes, and two crystals can lie in just this way to each other, mirrored in a common plane. They are called *twins*. [Copper with very many thin twins](https://doi.org/10.1126/science.1092905) is much stronger than ordinary copper.

:::try copper
Give the cubes the edge $2$. Then the atoms are the dots for which $x + y + z$ is even. Show that also of these dots exactly one in three comes to lie on such a dot.
+++ A hint
Let $(x', y', z')$ be the image, and suppose that it is a dot. Compare $3x' = x + 2y + 2z$ with $x$: are both even or both odd?
+++ Ours
Suppose that the image $(x', y', z')$ of an atom is a dot. As $3x' = x + 2y + 2z$, the numbers $x'$ and $x$ are both even or both odd. The same holds for $y'$ and $y$, because $3y' = 2x + y - 2z$, and for $z'$ and $z$, because $3z' = 2x - 2y + z$. So with $x + y + z$ also $x' + y' + z'$ is even, and the image is an atom.

So an atom comes to lie on an atom exactly if $3$ divides $x - y - z$. The step $(2, 0, 0)$ leads from atoms to atoms, and it changes $x - y - z$ by $2$. So in each row of atoms in this direction the remainders $0, 2, 1$ on division by $3$ come in turn, and every third atom is right.
:::

The dots that meet are called a [*coincidence site lattice*](https://en.wikipedia.org/wiki/Grain_boundary).

:::found
In space no new areas of squares appear. The edge of a cube is a whole number, and still the cube may stand askew. If one divides an askew cube by its edge, one gets a way to lay the dots on themselves so that some of them meet.
:::

# One more direction
@ Is there enough room in four?

A point can have four coordinates. One need not see this space, one can calculate in it: lengths are $\sqrt{x_1^2 + x_2^2 + x_3^2 + x_4^2}$, and two steps are perpendicular if the sum of the products of their coordinates is $0$.

:::try first
Find a square with the area $3$ on the dots of the four-dimensional space.
+++ Ours
For example $u = (1, 1, 1, 0)$ and $v = (1, -1, 0, 1)$. Both have the length $\sqrt3$, and $1 - 1 + 0 + 0 = 0$.
:::

The third direction did not help, and the fourth one does. How far does it help? Let us not only look for a square, but for a whole cube: four edges of the same length, each two of them perpendicular.

:::piece signs
:::

*In each row stand the same four numbers $a, b, c, d$, not all $0$. So all four rows have the same length. Press an entry to change its sign, until any two rows are perpendicular, whatever the numbers are.*

One solution is
$$\begin{pmatrix} a & b & c & d \\ -b & a & -d & c \\ -c & d & a & -b \\ -d & -c & b & a \end{pmatrix} .$$
If $a$ and $b$ are not both $0$, the square on the paper with the side $(a, b)$ and the next side $(-b, a)$ stands in the upper left corner.

So whenever a whole number $n \ge 1$ is a sum $a^2 + b^2 + c^2 + d^2$ of four squares of whole numbers, there is a four-dimensional cube with the edge $\sqrt n$ on the dots. For $n = 3$ it has the edges $(1, 1, 1, 0)$, $(-1, 1, 0, 1)$, $(-1, 0, 1, -1)$, $(0, -1, 1, 1)$. *Which numbers are sums of four squares?*

## Nesting again

:::try product
Let $m, n \ge 1$ be sums of four squares of whole numbers. Show that $mn$ is one, by putting one cube on the corners of the other.
+++ A hint
Write the edges of a cube as the rows of a table $A$. What is $A\,A^{\mathsf T}$?
+++ Ours
The entries of $A\,A^{\mathsf T}$ are the sums of the products of two rows. So a table $A$ of whole numbers gives a cube with the edge $\sqrt m$ exactly if
$$A\,A^{\mathsf T} = m\,I ,$$
where $I$ is the unit table. If also $B\,B^{\mathsf T} = n\,I$, then
$$(BA)(BA)^{\mathsf T} = B\,(A\,A^{\mathsf T})\,B^{\mathsf T} = m\,B\,B^{\mathsf T} = mn\,I .$$
So $BA$ is a cube with the edge $\sqrt{mn}$. Its rows are the edges of $B$, measured on the new paper with the cells $A$. The first row consists of four whole numbers, and the sum of their squares is $mn$.
:::

Nobody has to multiply out a formula here. It would also be long: [the rule for products of four squares](A:nt.squares.euler-four) has sixteen products.

## Balls on a pattern

So only the prime numbers are missing. $2 = 1 + 1 + 0 + 0$. For an odd prime $p$ we build a pattern again. On the paper we needed a number $n$ for which $p$ divides $n^2 + 1$, and this often did not exist. Now there is more room.

:::try pigeons
Let $p$ be an odd prime. Show that there are whole numbers $a, b$ for which $p$ divides $a^2 + b^2 + 1$.
+++ A hint
How many different remainders do the squares $0^2, 1^2, \dots, \bigl(\frac{p-1}2\bigr)^2$ leave? And the numbers $-1 - b^2$?
+++ Ours
If $x^2$ and $y^2$ leave the same remainder, $p$ divides $(x - y)(x + y)$. For two different numbers from $0$ to $\frac{p-1}2$ both factors are not $0$ and smaller than $p$ in size, so this does not happen. So the squares of these $\frac{p+1}2$ numbers leave $\frac{p+1}2$ different remainders. In the same way the numbers $-1 - b^2$ leave $\frac{p+1}2$ different remainders. Together this is $p + 1$, but there are only $p$ remainders. So some $a^2$ and some $-1 - b^2$ leave the same one.
:::

Now colour the dots $(x, y, z, w)$ for which
$$p \text{ divides } z - (ax + by) \quad\text{and}\quad p \text{ divides } w - (bx - ay) .$$
For given $x$ and $y$ every $p$th $z$ and every $p$th $w$ are right. So one dot in $p^2$ is coloured.

:::try lengths
Show that for each coloured dot the number $x^2 + y^2 + z^2 + w^2$ is divisible by $p$.
+++ Ours
Modulo $p$ we have
$$z^2 + w^2 = (ax + by)^2 + (bx - ay)^2 = (a^2 + b^2)(x^2 + y^2) = -(x^2 + y^2) .$$
:::

So each coloured dot other than $(0, 0, 0, 0)$ has one of the distances $\sqrt p, \sqrt{2p}, \sqrt{3p}, \dots$ from $(0, 0, 0, 0)$. We need one with the first of these distances. To find it, count space. Suppose that all coloured dots except $(0, 0, 0, 0)$ were at least $\sqrt{2p}$ away from it. Then any two coloured dots are at least $\sqrt{2p}$ apart, since their difference is a coloured dot. *Put a ball with the radius $\tfrac12\sqrt{2p}$ around each of them.* The balls do not overlap. Two of them may touch in one point, but no more.

:::try disc
Try it first on the paper, with the dots for which $p$ divides $y - nx$, where $p$ divides $n^2 + 1$. There one dot in $p$ is coloured, and for each coloured dot $p$ divides $x^2 + y^2$. Why can the discs with the radius $\tfrac12\sqrt{2p}$ not lie side by side without overlapping?
+++ A hint
Look at all coloured dots with $0 \le x < Mp$ and $0 \le y < Mp$, where $M$ is a large whole number. How many are there? In which square do all their discs lie?
+++ Ours
Modulo $p$ we have $x^2 + y^2 = x^2 + n^2x^2 = 0$. So the distances from $(0, 0)$ are $\sqrt p, \sqrt{2p}$ and so on. If $\sqrt p$ did not occur, the discs would not overlap. Each of them has the area $\pi \cdot \frac{2p}4 = \frac\pi2\,p$.

Take a whole number $M \ge 1$. In each of the $Mp$ columns with $0 \le x < Mp$ there are $M$ coloured dots with $0 \le y < Mp$. So these are $M^2p$ dots. Their discs, with the radius $r = \frac12\sqrt{2p}$, all lie in a square with the side $Mp + 2r$. If they did not overlap,
$$M^2p \cdot \frac\pi2\,p \le (Mp + 2r)^2, \quad\text{that is,}\quad \frac\pi2 \le \Bigl(1 + \frac{2r}{Mp}\Bigr)^2 .$$
This would hold for every $M$. But for large $M$ the right side comes as near to $1$ as one likes, and $\frac\pi2 > 1$. The discs would need more paper than there is.
:::

:::try ball
The ball with the radius $r$ in four dimensions has the volume $\frac{\pi^2}2 r^4$. Finish the proof for an odd prime $p$. If you want, derive the volume too: over each point $(x, y)$ of a disc stands a disc.
+++ A hint
Count the coloured dots whose four coordinates are at least $0$ and smaller than $Mp$, as on the paper.
+++ Ours
A ball with the radius $r = \frac12\sqrt{2p}$ has the volume
$$\frac{\pi^2}2 \cdot \Bigl(\frac{2p}4\Bigr)^2 = \frac{\pi^2}8\,p^2 .$$
Take a whole number $M \ge 1$ and all coloured dots whose four coordinates are at least $0$ and smaller than $Mp$. For each of the $(Mp)^2$ choices of $x$ and $y$ there are $M$ right values of $z$ and $M$ of $w$. So these are $M^4p^2$ dots, and their balls lie in a four-dimensional box with the edge $Mp + 2r$. If the balls did not overlap,
$$M^4p^2 \cdot \frac{\pi^2}8\,p^2 \le (Mp + 2r)^4, \quad\text{that is,}\quad \frac{\pi^2}8 \le \Bigl(1 + \frac{2r}{Mp}\Bigr)^4 .$$
This would hold for every $M$. But for large $M$ the right side comes as near to $1$ as one likes, and $\frac{\pi^2}8 > 1$, since $\pi^2 > 9$. So two balls overlap. The difference of their centres is a coloured dot other than $(0, 0, 0, 0)$ that is nearer to it than $\sqrt{2p}$. So its distance is $\sqrt p$, and $x^2 + y^2 + z^2 + w^2 = p$.

*The volume.* Over the point $(x, y)$ with the distance $s$ from the centre stands the disc $z^2 + w^2 \le r^2 - s^2$ with the area $\pi(r^2 - s^2)$. The points with a distance between $s$ and $s + ds$ fill a ring with the area $2\pi s\,ds$. So the volume is
$$\int_0^r \pi(r^2 - s^2)\,2\pi s\,ds = 2\pi^2\Bigl(\frac{r^4}2 - \frac{r^4}4\Bigr) = \frac{\pi^2}2\,r^4 .$$
:::

:::law Four directions are enough
Every whole number $n \ge 0$ is a sum of four squares. So for every $n \ge 1$ there are a square with the area $n$ and a cube with four edges of the length $\sqrt n$ on the dots of the four-dimensional space.
:::

This is a theorem of Joseph Louis Lagrange. If one looks for a proof with nearest corners instead of balls, as for the quarter turn, one meets a cell whose middle is [exactly as far from the corners as the edge is long](R:dev.nt.squares.halves.one-single-point).

## Back to space

And now the askew cubes in space. For four numbers there are two different tables of signs with the same first row. Let $A$ be the one above and
$$B = \begin{pmatrix} a & b & c & d \\ -b & a & d & -c \\ -c & -d & a & b \\ -d & c & -b & a \end{pmatrix} .$$

:::try tilt
Let $m = a^2 + b^2 + c^2 + d^2$ with whole numbers $a, b, c, d$ that are not all $0$. (1) What stands in the first row and in the first column of $A\,B^{\mathsf T}$? (2) Why does this give a cube with the edge $m$ in space?
+++ A hint
$A$ and $B$ have the same first row, and the rows of $B$ are perpendicular to each other.
+++ Ours
(1) The first row of $A$ is the first row of $B$. So the first row of $A\,B^{\mathsf T}$ contains the products of the first row of $B$ with all rows of $B$, that is $(m, 0, 0, 0)$. The rows of $A$ are perpendicular to each other too, so the first column is $(m, 0, 0, 0)$ from top to bottom.

(2) From $B\,B^{\mathsf T} = mI$ follows $B^{\mathsf T}B = mI$. So the table $C = A\,B^{\mathsf T}$ satisfies $C\,C^{\mathsf T} = A\,B^{\mathsf T}B\,A^{\mathsf T} = m\,A\,A^{\mathsf T} = m^2 I$. So its four rows have the length $m$ and are perpendicular. The first one is $(m, 0, 0, 0)$, and the other three begin with $0$. If one leaves out this $0$, three perpendicular rows with three coordinates and the length $m$ remain.
:::

If one multiplies out, the cube has the edges
$$\begin{aligned}
&(a^2 + b^2 - c^2 - d^2,\ 2(bc - ad),\ 2(bd + ac)) ,\\
&(2(bc + ad),\ a^2 - b^2 + c^2 - d^2,\ 2(cd - ab)) ,\\
&(2(bd - ac),\ 2(cd + ab),\ a^2 - b^2 - c^2 + d^2) .
\end{aligned}$$
For $a = b = c = 1$, $d = 0$ this is $(1, 2, 2)$, $(2, 1, -2)$, $(-2, 2, -1)$, up to a sign in the last row the cube that we have seen. These three rows, divided by $m$, are the table of a turn of the space: it sends the three unit steps to the *columns* of this table. It is the turn that [belongs to the quaternion](A:geo.quaternions.rotation) $\frac1{\sqrt m}(a + bi + cj + dk)$, which has the length $1$.

:::try askew
Show: there is an askew cube with the edge $m$ on the dots of space for each whole number $m \ge 1$ that is not one of $1, 2, 4, 8, \dots$
+++ A hint
If $p$ divides $m$, one can enlarge a cube with the edge $p$. So it is enough to consider odd primes. When does the cube above lie straight?
+++ Another hint
The entries outside the diagonal are twice $bc \pm ad$, $bd \pm ac$ and $cd \pm ab$. What follows if all of them are $0$?
+++ Ours
If $m$ is not a power of two, it has an odd prime factor $p$. An askew cube with the edge $p$, enlarged $\frac mp$ times, is askew and has the edge $m$. So we need one for each odd prime $p$.

Write $p = a^2 + b^2 + c^2 + d^2$. As $p$ is no square, at least two of the four numbers are not $0$. In the formulas above the three numbers in the diagonal are odd, because each differs from $p = a^2 + b^2 + c^2 + d^2$ by an even number. So they are not $0$. If the cube lay straight, all other entries would be $0$. Then $bc - ad = 0$ and $bc + ad = 0$, so $bc = ad = 0$, and in the same way $bd = ac = 0$ and $cd = ab = 0$. So all products of two of the four numbers are $0$, but there are two whose product is not $0$. So the cube stands askew.
:::

:::answer 2
**Which squares and cubes fit on the dots?** You know it now for two, three and four directions. What do you expect for five, for six, for eight?
:::

:::found
In four directions each of the lengths $\sqrt1, \sqrt2, \sqrt3, \dots$ is the edge of a cube on the dots. The proof counts space: balls around the dots of a pattern would need more than there is. Two of these cubes together give the askew cubes in space.
:::

# Counting directions
@ What happens with five, six, seven?

In general, let $k \ge 1$ be the number of directions, and let $n \ge 1$ be a whole number. Write the edges of a cube as the rows of a table $A$ with $k$ rows and $k$ columns, a *matrix*. Let $A^{\mathsf T}$ be the same table with rows and columns exchanged. Then the entry of $A\,A^{\mathsf T}$ in the row $i$ and the column $j$ is the product of the edges $i$ and $j$. So $A$ is a *cube with $k$ edges* of the length $\sqrt n$ exactly if
$$A\,A^{\mathsf T} = n\,I ,$$
where $I$ has the entry $1$ in the diagonal and $0$ elsewhere. We consider only tables of whole numbers. We ask for which $k$ and $n$ there is one.

Two cubes with edges of the *same* length $\sqrt n$ can be set side by side: a table for $k$ directions and one for $l$ directions, along the diagonal of a larger table with zeros elsewhere, are a table for $k + l$ directions and the same $n$.

:::try blocks
What do you get in this way for $4, 5, 6, 7, 8$ directions from what we know?
+++ Ours
For $8$ take the same cube for four directions twice: each $n \ge 1$ is possible. In the same way for $12, 16, \dots$

For $6 = 4 + 2$ or $2 + 2 + 2$ each $n$ that is a sum of two squares is possible. For $5 = 4 + 1$ and $7 = 4 + 3$ each square $n$ is possible. But for these numbers the cube $\sqrt n \cdot I$ would do as well.
:::

Is there more? The odd numbers of directions are quickly settled.

:::try odd
Let $k$ be odd. Show that $n$ is a square, if there is a cube with $k$ edges of the length $\sqrt n$ on the dots.
+++ A hint
The determinant of a product is the product of the determinants.
+++ Ours
From $A\,A^{\mathsf T} = nI$ we get $(\det A)^2 = n^k$, and $\det A$ is a whole number. So $n^k$ is a square. In it each prime occurs $k$ times as often as in $n$. As $k$ is odd, each prime occurs in $n$ an even number of times. So $n$ is a square.
:::

For $6$ this says nothing, since $n^6$ is always a square. Is there a cube with six edges of the length $\sqrt3$? With the zeros there is much room: each row contains three numbers $\pm1$ in six places. Four perpendicular rows are easy, for they fit in the first four places. *And then?*

## The exchange

Suppose that there is a cube with six edges of the length $\sqrt n$. Take six numbers $x_1, \dots, x_6$, and let $y_1, \dots, y_6$ be the sums that one gets if one multiplies the columns of $A$ by the numbers $x_1, \dots, x_6$:
$$y_j = a_{1j}x_1 + a_{2j}x_2 + \dots + a_{6j}x_6 .$$

:::try sums
Show that $y_1^2 + \dots + y_6^2 = n\,(x_1^2 + \dots + x_6^2)$.
+++ Ours
The row $y = (y_1, \dots, y_6)$ is $x_1$ times the first edge plus $x_2$ times the second, and so on. The edges are perpendicular and have the length $\sqrt n$. So the square of the length of $y$ is $x_1^2 n + \dots + x_6^2 n$.
:::

The same can be done with the cube for *four* directions, which exists for every whole number $n \ge 1$. With its table $H$ one gets from $x_1, \dots, x_4$ four sums $z_1, \dots, z_4$ with
$$z_1^2 + z_2^2 + z_3^2 + z_4^2 = n\,(x_1^2 + x_2^2 + x_3^2 + x_4^2) .$$
Put this in:
$$y_1^2 + y_2^2 + y_3^2 + y_4^2 + y_5^2 + y_6^2 = z_1^2 + z_2^2 + z_3^2 + z_4^2 + n x_5^2 + n x_6^2 .$$
Here $x_1, \dots, x_4$ can be calculated from $z_1, \dots, z_4$. So we may turn this round: we choose $z_1, \dots, z_4, x_5, x_6$ as we like, all of them fractions. They determine $x_1, \dots, x_4$, and all the $x_i$ together determine the $y_j$. Take the cube with $n = 5$ that stands first in the piece below, for example. Its first *column* is $(0, 1, 1, 1, 1, 1)$, so $y_1 = x_2 + x_3 + x_4 + x_5 + x_6$. With the table $H$ for $(a, b, c, d) = (2, 1, 0, 0)$ this is
$$y_1 = -\tfrac15z_1 + \tfrac25z_2 + \tfrac35z_3 + \tfrac15z_4 + x_5 + x_6 .$$ *Now choose them so cleverly that nearly everything cancels.*

:::try cancel
Show that one can choose the numbers so that $y_1^2 = z_1^2$, $y_2^2 = z_2^2$, $y_3^2 = z_3^2$, $y_4^2 = z_4^2$, while $x_5$ and $x_6$ remain free.
+++ A hint
$y_1$ is a sum $c\,z_1 + \dots$ of multiples of the six free numbers. When does the equation $y_1 = z_1$ determine $z_1$ from the other five? And what does one do if it does not?
+++ Ours
Write $y_1 = c z_1 + R$, where $R$ contains only the other five numbers. If $c \ne 1$, the equation $y_1 = z_1$ has the solution $z_1 = \frac R{1 - c}$. If $c = 1$, the equation $y_1 = z_1$ says only $R = 0$, and it does not determine $z_1$. Then take $y_1 = -z_1$ instead, with the solution $z_1 = -\frac R2$. In both cases $y_1^2 = z_1^2$, and $z_1$ has become a sum of multiples of the other five numbers. Put it in everywhere.

Now $y_2$ depends on $z_2, z_3, z_4, x_5, x_6$ only. Do the same with $y_2$ and $z_2$, and so on. After four steps only $x_5$ and $x_6$ are free, and everything depends on them.
:::

What is left is
$$y_5^2 + y_6^2 = n x_5^2 + n x_6^2 .$$
Put $x_5 = 1$ and $x_6 = 0$. Then $n = y_5^2 + y_6^2$ *with two fractions*. So if there is a cube with six edges of the length $\sqrt n$, wherever it stands, then $n$ is a sum of two squares of fractions.

:::piece exchange
:::

*Here are cubes with six edges. Below the squares stands the next $y$, written with the numbers that are still free. Cancel one square after another. You choose the sign each time, if both are possible. At the end stands the number $n$ as a sum of two squares. Different signs can lead to different sums.*

:::try fractions
Let $n \ge 1$ be a whole number, and suppose that $n = y^2 + y'^2$ with two fractions. Show that $n$ is then also a sum of two squares of whole numbers.
+++ A hint
What does the law on areas say about $nr^2$, if $r$ is a common denominator?
+++ Ours
Let $r \ge 1$ be a common denominator. Then $nr^2 = s^2 + t^2$ with whole numbers $s, t$. By the law on areas each prime that leaves $3$ on division by $4$ occurs in $nr^2$ an even number of times. In $r^2$ it occurs an even number of times too, and so also in $n$. By the same law $n$ is a sum of two squares.
:::

This shows that the two whole numbers exist. [A line through a circle](R:dev.nt.squares.three.a-line-through-a-sphere) even finds them, if one begins with the fractions.

So $\sqrt3$ is not possible for six edges, and neither is any $\sqrt n$ that is not possible for two. If $k = 4m + 2$, the same proof works with $m$ tables $H$: they take care of $4m$ directions, and after $4m$ exchanges two squares are left.

:::law What counts is the remainder on division by four
Let $k \ge 1$ and $n \ge 1$ be whole numbers. In the $k$-dimensional space there is a cube with $k$ edges of the length $\sqrt n$ and all corners on the dots

for $k = 1, 3, 5, 7, \dots$ if and only if $n$ is a square,

for $k = 2, 6, 10, 14, \dots$ if and only if $n$ is a sum of two squares,

for $k = 4, 8, 12, 16, \dots$ always.
:::

More room does not always help. With four directions everything is possible, and with six directions less is possible again, because a cube must use them all. John Conway, Eric Rains and Neil Sloane [studied this question in 1999](https://arxiv.org/abs/math/0207177) for many other patterns of dots.

:::found
A cube with $k$ edges uses up its directions four at a time. What is left over decides: nothing, one direction, two, or three. The proof exchanges squares until only the rest remains.
:::

# Weighing together
@ Why should one weigh four things at once?

You want to know the weights of four things. You have a balance with two pans that shows the difference between left and right, and each reading is wrong by a small random error. The errors have the mean $0$ and the same variance, which is not $0$, and they are independent of each other. There is time for four weighings.

One may weigh each thing alone. *One can do better with the same balance and the same number of weighings.*

:::piece weigh
:::

*Each row is one weighing. Press an entry to put the thing in the left pan, in the right pan, or beside the balance. The numbers at the bottom tell how large the variance of each calculated weight is, compared with that of a single reading. Make all of them as small as you can. Then try it with three things and three weighings.*

If the thing $j$ lies in the weighing $i$ on the left, write $1$, on the right $-1$, beside the balance $0$. This is a table $A$ with $k$ rows and $k$ columns. The readings are $A$ times the weights, plus the errors.

:::try bound
Suppose that the weight of the first thing is calculated from the readings as $c_1 r_1 + \dots + c_k r_k$, with fixed numbers $c_i$, and that this gives the right weight whenever the readings have no errors, whatever the $k$ weights are. Show that its variance is at least $\frac1k$ times that of one reading. When is it equal?
+++ A hint
Show first that the variance is $c_1^2 + \dots + c_k^2$ times that of one reading. Then put only the first thing on the balance, with the weight $1$. What do you get for $c$?
+++ Another hint
Use the inequality of Cauchy and Schwarz.
+++ Ours
Let $e_1, \dots, e_k$ be the errors and $\sigma^2$ the variance of each. The calculated weight has the error $c_1e_1 + \dots + c_ke_k$. Its mean is $0$, so its variance is the mean of its square. If one multiplies out, one finds $c_i^2e_i^2$ with the mean $c_i^2\sigma^2$, and $2c_ic_je_ie_j$ with the mean $0$, because the errors are independent. So the variance is $(c_1^2 + \dots + c_k^2)\,\sigma^2$.

Let $a = (a_1, \dots, a_k)$ be the first column of $A$. If the first thing has the weight $1$ and all others $0$, the exact readings are $a_1, \dots, a_k$. So $c_1a_1 + \dots + c_ka_k = 1$. By the inequality of Cauchy and Schwarz
$$1 \le (c_1^2 + \dots + c_k^2)(a_1^2 + \dots + a_k^2) \le (c_1^2 + \dots + c_k^2) \cdot k ,$$
since each $a_i$ is $0$ or $\pm1$. So $c_1^2 + \dots + c_k^2 \ge \frac1k$. It is equal exactly if all $a_i$ are $\pm1$ and $c$ is a multiple of $a$, that is $c = \frac1k\,a$.
:::

:::try perfect
Show: all $k$ weights can be calculated with the smallest possible variance, $\frac1k$ times that of one reading, exactly if each entry of $A$ is $1$ or $-1$ and $A^{\mathsf T}A = k\,I$.
+++ A hint
The rule for the first thing must give $0$ if only the second thing lies on the balance.
+++ Ours
Suppose that all reach it. Then all entries are $\pm1$, and the rule for the thing $j$ is $\frac1k$ times the column $j$. If only another thing $l$ lies on the balance, this rule must give $0$. So the columns $j$ and $l$ are perpendicular. This is $A^{\mathsf T}A = kI$.

Conversely, if $A^{\mathsf T}A = kI$ and all entries are $\pm1$, the rule $\frac1k A^{\mathsf T}$ gives the right weights for exact readings, and each has the variance $k \cdot \frac1{k^2} = \frac1k$ times that of one reading.
:::

So a perfect plan for $k$ things is a cube on the dots with $k$ edges of the length $\sqrt k$. (From $A^{\mathsf T}A = kI$ follows $A\,A^{\mathsf T} = kI$.) *And no coordinate of an edge may be $0$.* By the law on the remainder there is no such plan for $3, 5, 6$ or $7$ things.

So what is best for three things? One has to say what one wants. If only the first thing counts, the rows $(1, 1, 1)$, $(1, -1, 0)$, $(1, 0, -1)$ give it $\frac13$ of the variance of a reading, and the two others $\frac23$. Now let us make the *largest* of the three variances as small as possible.

:::try largest
Show that with three things and three weighings the largest of the three variances is at least $\frac12$ times that of one reading. Find a plan for which each of the three is exactly half of that of one reading.
+++ A hint
If a thing lies beside the balance at least once, look again at the proof of the bound for this thing.
+++ Another hint
Otherwise all nine entries are $\pm1$. Subtract the first row from the two others. What does this say about the determinant? The rules for the three weights are the rows of the table $A^{-1}$.
+++ Ours
Suppose that all three weights can be calculated. The numbers $c$ of the three rules are the rows of a table $C$, and $C\,A$ is the unit table, since the rules are right for all weights. So $C = A^{-1}$, and $\det A \ne 0$.

*A thing lies beside the balance at least once.* Then its column $a$ contains at most two numbers $\pm1$, and the inequality of Cauchy and Schwarz gives $1 \le (c_1^2 + c_2^2 + c_3^2) \cdot 2$. So already this thing has at least $\frac12$.

*All entries are $\pm1$.* If one subtracts the first row from the two others, the determinant stays the same, and two rows now have only the entries $0$ and $\pm2$. So $4$ divides $\det A$. On the other hand $|\det A|$ is the volume of a box, perhaps a slanting one, whose three edges have the length $\sqrt3$. So it is at most $3\sqrt3 < 8$. Hence $\det A = \pm4$. Each entry of $A^{-1}$ is, up to the sign, a determinant $\pm1 \pm 1$ of two rows and two columns, divided by $\det A$. So it is $0$ or $\pm\frac12$, and $c_1^2 + c_2^2 + c_3^2$ is a multiple of $\frac14$. By the bound it is at least $\frac13$, and so at least $\frac12$.

*A plan.* Take the rows $(1, 1, 1)$, $(1, -1, 1)$, $(1, 1, -1)$. Half the sum of the last two readings is the first weight. Half the difference of the first and the second reading is the second weight, and half the difference of the first and the third is the third one. Each has $\frac14 + \frac14 = \frac12$.
:::

Back to the perfect plans. For $6$ things there is none, because $6$ is no sum of two squares. But $10 = 9 + 1$ is one. There is a cube with ten edges of the length $\sqrt{10}$ on the dots. Is there also one with $\pm1$ only?

:::try signs
Let $k \ge 3$, and let $r, s, t$ be three rows of a table with entries $\pm1$, each two of them perpendicular. Show that $4$ divides $k$.
+++ A hint
Calculate $(r + s) \cdot (r + t)$ in two ways.
+++ Ours
If one multiplies out, $r \cdot r = k$ remains, and the other three products are $0$. On the other hand, each coordinate of $r + s$ and of $r + t$ is $0$ or $\pm2$. So each of the $k$ products is $0$ or $\pm4$, and the sum is divisible by $4$.
:::

So the perfect plans have $k = 1$, $2$ or a multiple of $4$. The square on the paper with the side $(1, 1)$ is the plan for two things, and from it one gets plans for $4, 8, 16, \dots$ by putting blocks together: from a plan $A$ for $k$ things one makes
$$\begin{pmatrix} A & A \\ A & -A \end{pmatrix}$$
for $2k$ things. [Finite fields give more of them](A:comb.algebraic.hadamard), for example with $12$. Such tables are called *Hadamard matrices*, after Jacques Hadamard.

*Is there one for every multiple of $4$?* Nobody knows. For a long time $668$ was the smallest open case. In August 2026 L. Alpöge, P. Voinov and S. Reynolds-Haertle announced tables for it and for the eleven other open sizes below $2000$. [A paper whose third version is of 13 December 2026](https://arxiv.org/abs/2610.27175) has checked them and counts $61$ sizes up to $10\,000$ for which no table is known.

:::found
With $k$ weighings no weight gets a smaller variance than $\frac1k$ of that of a reading. All $k$ weights reach this together exactly if the plan is a cube on the dots whose edges have only the coordinates $\pm1$. The law on cubes excludes some $k$, and a simple look at three rows excludes more.
:::

# What the dots do not tell
@ What does it mean if the test says nothing?

There is a card game in which any two cards have exactly one picture in common. Suppose that there is more than one card, that each card shows $n + 1$ pictures with $n \ge 2$, and that, the other way round, any two pictures are together on exactly one card. Then [there are $n^2 + n + 1$ cards and as many pictures, and each picture is on $n + 1$ cards](R:dev.geo.projective.order.one-picture-in-common). Such a pack is also called a *projective plane of the order $n$*. With $3$ pictures on each card one has $7$ cards, with $8$ pictures $57$.

(The reading behind this link begins with four pictures, no three of them on one card. Here one can find them: take two cards, and on each of them two pictures that are not on the other. If three of the four were on one card, two of these three would come from the same one of our two cards. Only this card has both, but the third picture is not on it.)

:::piece pack
:::

*Each row is a card, and each column is a picture. Four cards are ready. Press the places in the last three rows to complete the pack.*

Can one make a pack with $7$ pictures on each card? It would have $43$ cards. Write $1$ in the table if the picture is on the card, and $0$ if not. The rows are not perpendicular, so this is not a cube. But the products of the rows are nearly as regular as those of a cube: $n + 1$ for a row with itself and $1$ for two different rows.

:::try pack
Give a number $x_j$ to each picture, let $L_i$ be the sum of the numbers on the card $i$, and let $w$ be the sum of all $x_j$. Show
$$L_1^2 + L_2^2 + \dots = n\,(x_1^2 + x_2^2 + \dots) + w^2 .$$
+++ A hint
How often does $x_j^2$ occur on the left, and how often $2x_jx_l$?
+++ Ours
On the left $x_j^2$ occurs $n + 1$ times, once for each card with the picture $j$. On the right it occurs $n$ times in the first part and once in $w^2$. The product $2x_jx_l$ of two different pictures occurs on the left once, for the only card that has both, and on the right once, in $w^2$.
:::

This calls for an exchange. For $n = 6$ there are $43$ squares on the left. On the right stand $43$ squares with the factor $6$, and one more.

:::try six
Finish it: there is no pack with $43$ cards. What do you do about the fact that $43$ is not divisible by $4$?
+++ A hint
Add $6x_{44}^2$ on both sides. Then use eleven tables $H$ for $n = 6$.
+++ Another hint
After $43$ exchanges three squares are left. Which?
+++ Ours
With a further free number $x_{44}$ we have
$$L_1^2 + \dots + L_{43}^2 + 6x_{44}^2 = 6\,(x_1^2 + \dots + x_{44}^2) + w^2 = z_1^2 + \dots + z_{44}^2 + w^2 ,$$
where each block of four $x_j$ has been replaced by four $z_j$, with the cube for $6$ in four directions. The $x_j$ can be calculated from the $z_j$. So we may choose $z_1, \dots, z_{44}$ freely.

As before choose $z_1$ so that $L_1^2 = z_1^2$, then $z_2$ so that $L_2^2 = z_2^2$, and so on up to $z_{43}$. Then only $z_{44}$ is free. Put $z_{44} = 1$. There remains
$$6x_{44}^2 = 1 + w^2$$
with fractions $x_{44}$ and $w$. So $x_{44} \ne 0$, and $6 = \bigl(\frac1{x_{44}}\bigr)^2 + \bigl(\frac w{x_{44}}\bigr)^2$ is a sum of two squares of fractions. Then it would be a sum of two squares of whole numbers. It is not.
:::

This is [the theorem of Bruck and Ryser](A:geo.projective.bruck-ryser): if $n$ leaves $1$ or $2$ on division by $4$ and there is a pack with $n + 1$ pictures on each card, then $n$ is the area of a square on dotted paper.

For $n = 10$ the test says nothing, since $10 = 9 + 1$. That is not the same as "there is one". Clement Lam, Larry Thiel and Stanley Swiercz [reported in 1989](https://doi.org/10.4153/CJM-1989-049-4) that computers had gone through all cases that were left after much mathematics, and that there is no pack with $11$ pictures on each card. Nobody can check such a calculation by hand, and Lam himself called it [an experimental result](https://lawrencecpaulson.github.io/papers/Lam_finite_Proj_plane_order_10.pdf). In 2020 Curtis Bright and four others [repeated the hardest part of the search](https://arxiv.org/abs/2012.04715) in another way. Their numbers of cases differ from the earlier ones, but the answer is the same. Their programs also wrote down reasons that other programs can check. So this answer rests on computers, and we have not checked it here. And for $n = 12$, with $157$ cards, nobody knows.

## Why the test is complete for cubes and not for cards

An exchange calculates with fractions. So it can only notice what already goes wrong with fractions.

:::try enough
Suppose that there is a table $A$ with six rows and columns, filled with *fractions*, and $A\,A^{\mathsf T} = nI$ with a whole number $n \ge 1$. Show that there is also one with whole numbers.
+++ Ours
In the exchange it was never used that the entries of $A$ are whole numbers. Only $n$ has to be a whole number, for the table $H$. So $n$ is a sum of two squares of fractions, and therefore of whole numbers, $n = a^2 + b^2$. Then three blocks with the rows $(a, b)$ and $(-b, a)$ along the diagonal are a cube of whole numbers.
:::

So it is with cubes in every number $k$ of directions, if the edge is $\sqrt n$ with a whole number $n \ge 1$: *if one is possible with fractions, one with the same edge is possible with whole numbers,* perhaps in another position. For $k = 4m + 2$ the proof is the same. For $k = 4m$ there is always one. If $k$ is odd, $(\det A)^2 = n^k$ shows that $\sqrt n$ is $|\det A|$ divided by $n^{(k-1)/2}$, a fraction, so it is a whole number, and there is the straight cube. (For the edge $\frac12$ there is a cube with fractions, but surely none on the dots. There $n = \frac14$ is not a whole number.)

For the ten things on the balance and for the cards one asks for more. All entries must be $\pm1$, or all must be $0$ or $1$. Of this the exchange knows nothing, and so it stays silent about ten things to weigh, although there is no perfect plan for them.

:::found
"The test finds no obstacle" does not mean "it exists". For cubes with the edge $\sqrt n$, $n$ a whole number, the test is complete. For packs of cards and for perfect plans it is not.
:::

# Your turn
@ What would you exchange, and what would you count?

Four problems. In each of them you have to find out for yourself which of our instruments fits: a remainder, an area, a determinant, a pattern or an exchange.

:::try apart
**Equal distances.** Three points that are all equally far from each other, four such points, five such points: show that three do not fit on dotted paper, that four fit on the dots of space, and that five do not fit on the dots of the four-dimensional space.
+++ A hint
For three points: what can you say about the area of a triangle with its corners on the dots?
+++ Another hint
For five points let the edges from the first one be the rows of a table $A$, all of the length $\sqrt s$. What is $A\,A^{\mathsf T}$, and what is its determinant? For equal distances the product of two different edges is $\frac s2$.
+++ Ours
*Three points on paper.* Let the sides be $(a, b)$ and $(c, d)$ from one corner. The area of the triangle is $\frac12|ad - bc|$, a fraction. But a triangle with three equal sides of the length $\sqrt s$ has the area $\frac{\sqrt3}4 s$, and $s = a^2 + b^2$ is a whole number. As $\sqrt3$ is no fraction, this is impossible.

*Four points in space.* Take $(0, 0, 0)$, $(1, 1, 0)$, $(1, 0, 1)$, $(0, 1, 1)$. All six distances are $\sqrt2$.

*Five points in four dimensions.* The four edges $u_1, \dots, u_4$ from the first point have $u_i \cdot u_i = s$. From $|u_i - u_j|^2 = s$ follows $u_i \cdot u_j = \frac s2$ for $i \ne j$. So $A\,A^{\mathsf T} = \frac s2(I + J)$, where all entries of $J$ are $1$. The determinant of $I + J$ is $5$: the row $(1, 1, 1, 1)$ is multiplied by $5$, and each row perpendicular to it by $1$. So
$$(\det A)^2 = 5\Bigl(\frac s2\Bigr)^4 .$$
Then $\sqrt5$ would be a fraction. It is not.
:::

:::try table
**A table with zeros in the diagonal.** A table with $k$ rows and columns has zeros in the diagonal and $\pm1$ everywhere else, and any two rows are perpendicular. For $k = 6$ the first table in the piece with the exchange is one. Show that there is none for $k = 3, 5, 7, \dots$ and none for $k = 22$.
+++ A hint
How long are the rows?
+++ Another hint
For odd $k$: count the places in which two rows both have an entry other than $0$.
+++ Ours
Each row has the length $\sqrt{k - 1}$. So the table is a cube with $n = k - 1$.

Let $k \ge 3$ be odd. Two rows both have entries $\pm1$ in $k - 2$ places, and elsewhere one of them has $0$. So their product is a sum of $k - 2$ numbers $\pm1$. This is an odd number of odd numbers, so it is not $0$.

Let $k = 22 = 4 \cdot 5 + 2$. Then $n = 21$ would be a sum of two squares. But $21 = 3 \cdot 7$ contains the prime $3$ once.
:::

Such tables are called *conference matrices*, because [Vitold Belevitch met them around 1950](https://en.wikipedia.org/wiki/Conference_matrix) when he studied networks for telephone conferences.

:::try triangles
**Other dots.** On triangular paper the dots are the corners of equal triangles with the side $1$ that cover the plane. Show that no square has all four corners on these dots. Which areas have the triangles with three equal sides, compared with the smallest one? Find those up to $13$ times as large.
+++ A hint
How large is a parallelogram with its corners on these dots?
+++ Another hint
Steps are $x$ to the right and $y$ along a second direction with the angle of $60$ degrees.
+++ Ours
A step is $xe + yf$ with whole numbers $x, y$, where $e$ and $f$ have the length $1$ and the angle of $60$ degrees between them. Its length has the square $x^2 + xy + y^2$, a whole number.

The parallelogram from $xe + yf$ and $x'e + y'f$ has the area $|xy' - x'y| \cdot \frac{\sqrt3}2$, since the one from $e$ and $f$ has the area $\frac{\sqrt3}2$. A square with the side $xe + yf$ would have the area $x^2 + xy + y^2 \ge 1$. So $\sqrt3$ would be a fraction. It is not.

A turn by $60$ degrees carries dots to dots. So each step is a side of a triangle with three equal sides on the dots, and it is $x^2 + xy + y^2$ times as large as the smallest one. Up to $13$ this gives $1, 3, 4, 7, 9, 12, 13$. The factor $2$ is here what $3$ is on square paper.
:::

:::try five
**Five edges in six directions.** In six directions there is no cube with six edges of the length $\sqrt3$. Are there at least *five* perpendicular steps of the length $\sqrt3$ on the dots?
+++ A hint
If there were five, there would be a sixth direction, perpendicular to all of them, with a step $w$ of whole numbers. How long is it?
+++ Another hint
Look at the determinant of the table with these six rows. Then make $w$ longer or shorter by a fraction.
+++ Ours
No. Let $u_1, \dots, u_5$ be such steps. The equations $u_i \cdot w = 0$ are five equations with whole numbers for six unknowns, so there is a solution $w \ne 0$ in fractions, and after multiplication in whole numbers. Let $l = w \cdot w$. For the table $A$ with the rows $u_1, \dots, u_5, w$ the product $A\,A^{\mathsf T}$ has the diagonal $3, 3, 3, 3, 3, l$ and zeros elsewhere. So $(\det A)^2 = 3^5\,l$. Then $3l$ is the square of a whole number $g > 0$, namely of $\frac{|\det A|}9$, and this is whole because its square is.

The step $w' = \frac3g\,w$ has fractions as coordinates, and $w' \cdot w' = \frac{9l}{g^2} = 3$. So $u_1, \dots, u_5, w'$ is a table of fractions with $A'A'^{\mathsf T} = 3I$. By the exchange $3$ would be a sum of two squares. It is not.

So one cannot get further than the four rows with which we began.
:::

:::answer 3
**Which squares and cubes have all their corners on the dots?** Write the answer for somebody who has a sheet of dotted paper and has never thought about it. What is the reason that holds everything together?
:::

:::ours
*Squares.* On paper a square has the area $a^2 + b^2$, and these are the whole numbers $n \ge 1$ in which each prime that leaves $3$ on division by $4$ occurs an even number of times. In space there are no others. From four directions on there is a square for every whole number $n \ge 1$ as area.

*Cubes.* What counts is the number of directions, and of this only the remainder on division by $4$. With $4, 8, 12, \dots$ directions every length $\sqrt n$ with a whole number $n \ge 1$ is possible. If two directions are left over, $n$ must be the area of a square on the paper. If one or three are left over, the edge must be a whole number.

*The reason.* Three things hold it together. A square on the dots makes new paper, so everything can be nested and multiplied. For four directions there is always a cube, because the balls around the dots of a pattern would otherwise not find room. And with this cube $n$ times four squares becomes four squares, which can be cancelled one by one. So directions disappear four at a time, and the last ones decide.

*What it does not say.* On a balance the coordinates must also be $\pm1$. The law still excludes many cases there. A pack of cards is not a cube, but the same exchange excludes many packs. Where law and exchange are silent, one has to search.
:::

## What nobody knows

Is there a perfect plan for weighing $k$ things for every $k$ that is a multiple of $4$? Is there a pack of cards with $13$ pictures on each card? *Is there any pack in which $n$, one less than the number of pictures on a card, is not a power of a prime?* The questions can be explained in a minute. But among the numbers $n$ that are no powers of primes and about which the test says nothing, $10$ is the only one for which the third question has been answered.

:::read R:dev.nt.squares.descent.times-one-hundred-and-thirty | How does one get from a multiple of a prime to the prime itself?
The pattern shows that there is a square with the area $p$. For a prime with many digits one wants to find it, too. Here is a way that takes a few lines of calculation.
:::

:::read R:dev.nt.squares.ways.twenty-four-points | How many ways are there?
We asked whether there is a square with the area $n$. How many there are can be read from the divisors of $n$.
:::

:::read R:dev.geo.projective.order.one-picture-in-common | When does a plane made only of points and lines have coordinates?
The packs of cards, how one builds them from fields, and what is special about six.
:::
