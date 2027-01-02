title: The missing three
question: When is there only one way to factor, and what is missing when there are several?
design: unique-factorisation
needs: primes and remainders, calculating with polynomials, complex numbers in the plane
colour: #216b36
form: chapters

# A world without three
@ What does somebody see who does not know the number 3?

Imagine people who know only the numbers $1, 5, 9, 13, 17, 21$ and so on, always four further. They can multiply, for the product of two such numbers is again one of them. They have discovered that some numbers can be split, such as $45 = 5 \cdot 9$, and that others cannot. Now they have a problem. One of them has found
$$693 = 9 \cdot 77 .$$
Another one has found
$$693 = 21 \cdot 33 .$$
They have checked everything. None of the four factors can be split any further.

We smile, since we see at once what is wrong. For us $9 = 3 \cdot 3$ and $77 = 7 \cdot 11$, and $21 = 3 \cdot 7$ and $33 = 3 \cdot 11$. The four small numbers have only been put together in different ways. But $3$, $7$ and $11$ do not exist in that world. Nobody there can say what is missing.

:::piece world
:::

*Press numbers until you find some that can be split in several ways.* Then show the missing numbers.

:::try indivisible
Which numbers of the world $1, 5, 9, 13, \dots$ cannot be split there? Describe them by the prime numbers that we know.
+++ A hint
All its numbers are odd. An odd prime leaves the remainder $1$ or $3$ on division by $4$. What is the remainder of a product of two primes of the second kind?
+++ Ours
A number of this world is a product of odd primes, and the number of those with the remainder $3$ is even, since $3 \cdot 3 = 9$ leaves the remainder $1$. A prime with the remainder $1$ can be split off alone, and so can any two with the remainder $3$. So exactly these cannot be split: the primes with the remainder $1$, and the products of two primes with the remainder $3$, which may be equal.
:::

So the people of this world have two kinds of indivisible numbers and do not know it. Some of them, such as $5$ and $13$, are really simple. Others, such as $9$ and $21$, are couples.

:::try kinds
How could a clever person in this world find out, without leaving it, that $9$ is a couple and $5$ is not?
+++ A hint
Look at what $9$ divides.
+++ Ours
$9$ divides $21 \cdot 21 = 441 = 9 \cdot 49$, but it does not divide $21$. So one half of $9$ is in the first factor and the other half in the second. With $5$ this never happens: if $5$ divides a product, it divides one of the factors, since $5$ is a prime in our world, and since the quotient has the right remainder.
:::

A number that cannot be split is called *irreducible*. A number that divides a product only if it divides one of the factors is called *prime*. At school both words mean the same. In the small world they do not, and that is the whole trouble.

:::try couples
Take $2k$ different primes with the remainder $3$, where $k \ge 1$, and multiply them. In how many ways can the product be split in the small world into irreducible numbers?
+++ Ours
One has to divide $2k$ things into pairs. The first can choose its partner among $2k - 1$, the first of those that remain among $2k - 3$, and so on. So there are $(2k - 1)(2k - 3) \cdots 3 \cdot 1$ ways. For $k = 2$ there are three, for example
$$3 \cdot 7 \cdot 11 \cdot 19 = 21 \cdot 209 = 33 \cdot 133 = 57 \cdot 77 .$$
For $k = 5$ there are $945$.
:::

But one thing remains in order. In every splitting of the same number the *number* of the factors is the same. Each prime with the remainder $1$ gives one factor, and each two with the remainder $3$ give another one.

:::read R:dev.nt.division.exponents.one-factorisation | Why can a number not be factored in two ways?
In our own world this does not happen. There are two reasons, and one of them does nothing but subtract. In the small world one cannot subtract: $9 - 5$ is not there.
:::

:::answer 0
A first answer. **What is missing when there are several ways to factor?** Would the people of the small world be able to understand your answer?
:::

# The clock of the missing
@ How can one describe what is not there?

The missing numbers of the small world come in one kind, those with the remainder $3$. In other worlds there are more kinds. Take the numbers $1, 6, 11, 16, 21, \dots$ with the remainder $1$ on division by $5$. There
$$6 \cdot 6 \cdot 6 \cdot 6 = 1296 = 16 \cdot 81 .$$

:::try four
Show that $6$, $16$ and $81$ cannot be split in this world. What is new here?
+++ Ours
$6 = 2 \cdot 3$, and neither $2$ nor $3$ is there. The divisors of $16$ are $1, 2, 4, 8, 16$, and only $1$ and $16$ have the remainder $1$. The divisors of $81$ are $1, 3, 9, 27, 81$, with the remainders $1, 3, 4, 2, 1$. So all three are irreducible. The new thing is that one splitting has four factors and the other has two. Now not even the number of factors is determined.
:::

What makes the difference? In the world with the step $5$ there are four kinds of primes, with the remainders $1, 2, 3, 4$. (The prime $5$ occurs in no number of this world.) Two missing numbers can be combined to something that exists if their remainders have the product $1$. For $2$ and $3$ this is so. The prime $2$ alone needs four copies of itself, since $2 \cdot 2 \cdot 2 \cdot 2 = 16$ is the first power with the remainder $1$.

So what counts is not the missing number itself, but its remainder. The remainders that can occur form a small table in which one can multiply. For the step $4$ there are two, for the step $5$ there are four.

:::law When the number of factors is fixed
Let $m \ge 1$, and take the world of all positive whole numbers with the remainder $1$ on division by $m$ (for $m = 1$, of all of them). Let $h$ be the number of remainders that have no common divisor with $m$ greater than $1$.
1. Factorisation into irreducible numbers is unique for every number of this world exactly if $h = 1$, so for $m = 1$ and $m = 2$.
2. For every number of this world all splittings into irreducible numbers have the same number of factors exactly if $h \le 2$, so for $m = 1, 2, 3, 4, 6$.
:::

For $h = 1$ every number without a common divisor with $m$ is there, with all its divisors, and everything is as usual. For $h \ge 2$ uniqueness is lost at once. There are infinitely many primes of every kind, [as Dirichlet proved](A:nt.analytic.dirichlet). If there is a kind other than $1$ that gives $1$ with itself, take two different primes $p$ and $q$ of this kind. Then $p^2 \cdot q^2 = pq \cdot pq$. What remains is the length.

:::piece table
:::

*Choose a step, and then a missing prime for each of the two places.* The piece shows the table of the kinds, and how many of a kind one has to collect until something exists.

:::try fixed
Show that for $h = 2$ the number of factors is fixed.
+++ Ours
There are two remainders, $1$ and another one, $r$. If $r \cdot r$ had the remainder $r$, one could cancel $r$, and $r$ would be $1$. So $r \cdot r$ has the remainder $1$. Now everything is as with the step $4$. The irreducible numbers are the primes of the kind $1$ and the products of two primes of the kind $r$. If a number contains $a$ primes of the first and $b$ of the second kind, counted with repetition, every splitting has $a + \frac b2$ factors.
:::

:::try fails
Show that for $h > 2$ there is always a number with splittings of different lengths. There are primes of every kind, and you may use that.
+++ A hint
Suppose first that there is a kind $r$ for which $r \cdot r$ is not $1$. Do as with $6^4 = 16 \cdot 81$.
+++ Another hint
If $r \cdot r = 1$ for every kind, take two different kinds $r$ and $s$ other than $1$, and also the kind of $rs$. What do you get from one prime of each?
+++ Ours
*First case.* Let $r$ be a kind with $r \cdot r \neq 1$, and let $k \ge 3$ be the first exponent with $r^k = 1$. Choose a prime $p$ of the kind $r$ and a prime $q$ of the kind that together with $r$ gives $1$. Then $p^k$, $q^k$ and $pq$ are irreducible, and $(pq)^k = p^k \cdot q^k$. On the left there are $k$ factors, on the right two.

*Second case.* Let $r \cdot r = 1$ for every kind. Since $h > 2$, there are two different kinds $r, s$ other than $1$. The kind $rs$ is neither $1$ nor $r$ nor $s$. Choose primes $p, q, l$ of the kinds $r, s, rs$. Then $pql$ has the kind $1$, and no smaller part of it does. So $pql$ is irreducible, and so are $p^2$, $q^2$ and $l^2$. And $(pql)^2 = p^2 \cdot q^2 \cdot l^2$ has two factors on the left and three on the right.
:::

:::try eight
In the world with the step $8$ find a number that has splittings of different lengths.
+++ A hint
Here $3 \cdot 3$, $5 \cdot 5$ and $7 \cdot 7$ all have the remainder $1$.
+++ Ours
We are in the second case. Take $3$, $5$ and $7$. Then $105 = 8 \cdot 13 + 1$ is irreducible, and
$$105 \cdot 105 = 9 \cdot 25 \cdot 49 .$$
:::

## How far apart the lengths can be

In the world with the step $5$ there is a number with splittings into two and into four factors. Can one splitting be a hundred times as long as another one?

:::try pigeon
Take $h$ missing primes or more in the world with the step $m$, in a row, equal or not, where $h$ is the number of the kinds. Show that some of them, standing next to each other, have a product that exists.
+++ A hint
Multiply the first one, the first two, the first three, and so on, and look at the kinds of these products. Begin with the empty product $1$.
+++ Ours
Let $p_1, \dots, p_h$ be the first $h$ of them. The products $1$, $p_1$, $p_1p_2$, up to $p_1 \cdots p_h$ are $h + 1$ numbers, and there are only $h$ kinds. So two of them have the same kind. The longer one is the shorter one times the primes between, and so these have the product $1$ as a kind.
:::

:::try ratio
Conclude that an irreducible number contains at most $h$ prime numbers. How many times as long as another splitting of the same number can a splitting be, if $h \ge 2$?
+++ Ours
If a number of the world contains more than $h$ primes, one can split off a part made of at most $h$ of them that exists, and what remains exists too. So the number is not irreducible.

The primes that exist appear as single factors in every splitting. We take them away. Then let $P$ be the number of the other primes, counted with repetition. Each factor contains at least $2$ and at most $h$ of them. So the number of factors is between $\frac Ph$ and $\frac P2$. So a splitting is at most $\frac h2$ times as long as another one. The primes that we took away add the same number to both lengths, and that only makes the ratio smaller.
:::

For the step $5$ the bound is $\frac42 = 2$, and $6^4 = 16 \cdot 81$ reaches it. So the number of kinds does not only tell whether something goes wrong, but also how much can go wrong at most. For $h = 2$ the bound is $1$, and we have a second proof that the number of factors is fixed.

Keep in mind how we have won. We did not list the missing numbers, for there are infinitely many. We have sorted them into kinds, and we have multiplied the kinds. A finite table of what is missing tells how badly factorisation fails.

# A ruler in two parts
@ In how many ways can one split a row?

Factorisation can also fail in places where nobody expects numbers to be missing. Take a set of whole numbers $A$ and another one, $B$, both with $0$. Add each number of $A$ to each number of $B$. Can it happen that every number from $0$ to $11$ comes out exactly once?

An everyday example is the clock. An hour of the day is an hour from $0$ to $11$ and in addition $0$ or $12$. So
$$\{0, 1, \dots, 23\} = \{0, 1, \dots, 11\} + \{0, 12\} .$$

:::piece ruler
:::

*Press numbers in the two upper rows.* Below you see how often each sum occurs. The aim is that each field of the ruler is reached once and nothing lies beyond it.

:::try six
Find all ways for the numbers from $0$ to $5$. The order of the two sets does not matter.
+++ Ours
There are three: $\{0\} + \{0, 1, 2, 3, 4, 5\}$, then $\{0, 1\} + \{0, 2, 4\}$ and $\{0, 1, 2\} + \{0, 3\}$. That there are no others follows from what we shall prove in a moment.
:::

What does this have to do with factors? Write a set as a polynomial, $\{0, 1, 2\}$ as $1 + X + X^2$. Adding sets then becomes multiplying polynomials. The two ways that are not trivial say
$$(1 + X)(1 + X^2 + X^4) = (1 + X + X^2)(1 + X^3) .$$
On both sides stands $1 + X + \dots + X^5$.

:::try minus
Show that none of the four factors is a product of two polynomials without negative coefficients, except if one of them is a constant. Which polynomial is missing?
+++ A hint
Allow negative coefficients, and factor $1 + X^3$ and $1 + X^2 + X^4$.
+++ Ours
With negative coefficients
$$1 + X^3 = (1 + X)(1 - X + X^2), \quad 1 + X^2 + X^4 = (1 + X + X^2)(1 - X + X^2) .$$
None of the three factors that occur here [comes apart any further](A:ring.reduction.quadratic), since neither $1 + X + X^2$ nor $1 - X + X^2$ has a real zero. As this factorisation is unique, the only possible factors of $1 + X^3$ are $1 + X$ and $1 - X + X^2$ and their products, up to a constant. One of them has a negative coefficient. It is the same for the other. The polynomials $1 + X$ and $1 + X + X^2$ do not come apart anyway. So $1 - X + X^2$ is what is missing. It stands once on each side, hidden in different partners.
:::

This is the small world again, with a different kind of absence. Whoever knows only sets does not know a set in which one element occurs minus once.

In this case one can say exactly how many ways there are.

:::law Splitting a row
Let $n \ge 2$. The ways to write $\{0, 1, \dots, n - 1\}$ as $A + B$, so that each number arises exactly once, correspond to the ways to write $n$ as a product $n = d_1 \cdot d_2 \cdots d_k$ of numbers greater than $1$, where the order of the factors matters and $k \ge 1$. The order of $A$ and $B$ does not count.
:::

For $n = 6$ there are the three products $6$, $2 \cdot 3$ and $3 \cdot 2$. For $n = 12$ there are eight: $12$, $2 \cdot 6$, $6 \cdot 2$, $3 \cdot 4$, $4 \cdot 3$, $2 \cdot 2 \cdot 3$, $2 \cdot 3 \cdot 2$ and $3 \cdot 2 \cdot 2$.

:::try build
Which sets belong to $12 = 2 \cdot 3 \cdot 2$? Think of a number that is written with three digits, of which the first has two values, the second three, and the third two.
+++ A hint
$24$ hours, $60$ minutes, $60$ seconds: what are the values of the places? Give the places to $A$ and to $B$ in turn.
+++ Ours
The places have the values $1$, $2$ and $2 \cdot 3 = 6$. So each number from $0$ to $11$ is in exactly one way a sum $a + 2b + 6c$ with $a$ from $\{0, 1\}$, $b$ from $\{0, 1, 2\}$ and $c$ from $\{0, 1\}$. The first and third place go to $A$, the second to $B$:
$$A = \{0, 1, 6, 7\}, \qquad B = \{0, 2, 4\} .$$
:::

:::try why
Why are there no others? Let $1$ be in $A$, and let $d$ be the smallest number in $B$ other than $0$. Show that $B$ consists of multiples of $d$, and that $A$ consists of whole blocks $kd, kd + 1, \dots, kd + d - 1$.
+++ A hint
The numbers $1, \dots, d - 1$ can only be in $A$. Now go from block to block, and suppose that everything is right up to the number $kd - 1$.
+++ Another hint
There are three possibilities for $kd$: it is a sum of two earlier numbers, or it is in $A$, or it is in $B$.
+++ Ours
Since $B$ has nothing between $0$ and $d$, all of $0, \dots, d - 1$ are in $A$. Suppose that $A$ and $B$ have the right form below $kd$, and that $kd < n$.

If $kd$ is a sum $a + b$ with $a, b < kd$, then $b$ is a multiple of $d$, and so is $a$. The whole block of $a$ is in $A$, so with $b$ it reaches the whole block of $kd$. So nothing else in this block may be in $A$ or $B$, for it would be reached twice.

If $kd$ is in $B$, then $kd$ and the first block of $A$ reach the whole block of $kd$, and again nothing else in it may be in $A$ or $B$.

If $kd$ is in $A$ and is not such a sum, then no number of its block is a sum of earlier numbers, for these always reach whole blocks. Suppose that $kd + j$ is in $B$ with $0 < j < d$. Then $kd + d$ arises twice, as $(kd + j) + (d - j)$ and as $kd + d$, where $d - j$ is in $A$ and $d$ is in $B$. That is forbidden. So the numbers of the block can only be in $A$, and all of them are.

So $A$ and $B$ have the form that was claimed. In particular $n = d \cdot n'$. If one divides $B$ by $d$ and takes from $A$ only the numbers of the blocks, one gets a splitting of $\{0, \dots, n' - 1\}$, in which now $1$ is in the other set, if $n' > 1$. The first factor is $d$. One goes on in the same way with $n'$. If $B = \{0\}$, one takes $d = n$ and is done.
:::

## Boxes

The same thing happens to drawings. Take a point, a segment, a square and a cube. A segment times a segment is a square, a square times a segment is a cube. If one puts figures side by side and calls that a sum, one may write $X$ for a segment. Then $X^2$ is a square, and $1$ is a point. The equation above says something about figures of several pieces: *a point, a segment and a square, times a point and a cube, is the same as a point and a segment, times a point, a square and a four-dimensional cube.*

For networks that hang together this does not happen. [They can be split into indivisible networks in only one way](https://en.wikipedia.org/wiki/Cartesian_product_of_graphs). For networks of several pieces it can, and our equation is the example.

# Dots without gaps
@ How does one read a message without spaces?

In Morse code an *S* is three dots, and an *O* is three dashes. The call for help *SOS* is [sent without gaps](https://en.wikipedia.org/wiki/Morse_code), as if it were one letter: $\cdot\cdot\cdot---\cdot\cdot\cdot$. Somebody who does not know this can read it in many other ways, for example as *VTB* or as *IJS*.

Here, too, something is put together from indivisible parts, and one asks whether the parts can be found again. But now the order counts. Nobody confuses *AB* with *BA*.

:::piece words
:::

*Write a message with the two keys.* The piece shows all ways to split it into words of the chosen list.

:::try overlap
With the words $0$, $01$ and $10$ a message can sometimes be read in two ways. Find the shortest one. What do you miss in the list?
+++ Ours
It is $010 = 0 \cdot 10 = 01 \cdot 0$. Messages with one or two signs can be read in at most one way. The two cuts are at different places, and between them stands a $1$. This $1$ is not a word of the list.
:::

:::try backwards
Every message made of the words $0$, $01$ and $11$ can be read in only one way. Why? And how long must one sometimes wait until one knows the first word?
+++ A hint
Read from the end.
+++ Another hint
Compare the messages $0111\dots1$ with an even and with an odd number of ones.
+++ Ours
If the last sign is $0$, the last word is $0$. If the message ends in $01$, the last word is $01$, and if it ends in $11$, it is $11$. So the last word is certain. One takes it away and goes on.

But from the beginning one has to be patient. $0111$ is $01 \cdot 11$, and $01111$ is $0 \cdot 11 \cdot 11$. So whoever hears a $0$ and then many ones knows the first word only when the ones have stopped. No number of signs is enough in all cases.
:::

What is the common reason behind all failures? Let $M$ be a collection of messages that contains the empty message and, with any two messages, the one after the other. The indivisible messages in $M$ are its words. If two splittings of a message do not cut at the same places, a piece remains between two cuts. We call it a *splinter*.

:::law The missing splinter
Let $M$ be as described. Every message in $M$ can be split into indivisible ones in only one way exactly if $M$ has the following property: whenever $u$, $v$, $uw$ and $wv$ are in $M$, then $w$ is in $M$.
:::

In the example $u = 0$, $v = 0$ and $w = 1$. The messages $uw = 01$ and $wv = 10$ are there, but the splinter $1$ is not.

:::try splinter
First suppose that $M$ has the property. Show that all splittings are unique.
+++ A hint
Take a shortest message with two splittings, and compare the two first words.
+++ Ours
Let $x_1x_2 \cdots x_r = y_1y_2 \cdots y_s$ be a shortest message with two different splittings. If $x_1 = y_1$, one could take away the first word and would get a shorter one. So $x_1$ and $y_1$ are different, and both begin the same message. So one of them, say $y_1$, is longer, and $y_1 = x_1w$ with a $w$ that is not empty. The rest is then $x_2 \cdots x_r = wy_2 \cdots y_s$.

Now put $u = x_1$ and $v = y_2 \cdots y_s$, which may be empty. Then $u$, $v$, $uw = y_1$ and $wv = x_2 \cdots x_r$ are in $M$. So $w$ is in $M$, and $y_1 = x_1w$ could be split. But it was indivisible.
:::

:::try converse
Now suppose that all splittings are unique, and that $u$, $v$, $uw$, $wv$ are in $M$. Show that $w$ is in $M$.
+++ Ours
The message $uwv$ can be split in two ways: first $u$ and then $wv$, or first $uw$ and then $v$, and each part goes on into indivisible ones. Both must give the same splitting. So this one splitting has a cut after $u$ and a cut after $uw$. What stands between the two cuts is $w$, and it consists of whole words. So $w$ is in $M$, also if it is empty.
:::

So here the missing thing can be shown directly, with its own signs. Whoever adds the missing splinters gets new words, and perhaps new splinters. After finitely many steps this stops for a finite list of words, since every splinter is the end of a word of the list. If one adds $1$ to $0$, $01$ and $10$, then $01$ and $10$ are no longer indivisible. Only $0$ and $1$ remain, and everything can be read again.

:::try enough
Somebody wants many short words. Show that among the words with one or two signs one can choose at most four so that each message can be read in only one way.
+++ A hint
[McMillan's inequality](A:prob.codes.mcmillan) says: if all messages can be read in only one way, then the sum of the numbers $2^{-l}$ over the lengths $l$ of the words is at most $1$.
+++ Ours
Each word has at most two signs, so it contributes at least $\frac14$. So there are at most four. The four words $00$, $01$, $10$, $11$ show that four are possible.
:::

# Numbers of the wrong shape
@ Can one see a missing number?

Now to a world in which the lack is less obvious. Let $s = \sqrt{-5}$, and take all numbers $a + bs$ with whole $a$ and $b$. One can add, subtract and multiply there. In the plane of the complex numbers they form a grid of rectangles with the sides $1$ and $\sqrt5$. And here
$$6 = 2 \cdot 3 = (1 + s)(1 - s) .$$

:::try norm
Show that none of the four factors can be split. The square of the distance from $0$ helps: for $a + bs$ it is $a^2 + 5b^2$.
+++ Ours
For a product these squares are multiplied. For the four factors they are $4$, $9$, $6$ and $6$. If one of them were a product of two numbers other than $\pm1$, both would have values greater than $1$, for only $1$ and $-1$ have the value $1$. So one of the two values would be $2$ or $3$. But $a^2 + 5b^2$ is never $2$ or $3$.
:::

What is missing is a common part of $2$ and $1 + s$. As with a missing person, we can look for the traces. Whatever the common part is, all its multiples should be there, and among them $2$ and $1 + s$ and all that one gets from them by adding and by multiplying with numbers of our world. Such a collection is called an *ideal*.

:::piece lattice
:::

*Compare the grids.* The multiples of a number form the old grid, turned and stretched. The other collections have the same right to be called multiples of something. But look at their cells.

A collection of this kind consists of the multiples of one number exactly if it has the *shape* of the whole grid. The multiples of $2$ and $1 + s$ together have another shape. Their cell cannot be turned and stretched into a rectangle with the sides $1$ and $\sqrt5$. So the missing number is a number of the wrong shape.

:::read R:dev.nt.whole.splitting.no-number-to-divide | What does a prime split into if there is no number to divide it?
Such collections can be multiplied. If one does this with the four missing factors of $21$, all three splittings of $21$ turn out to be the same.
:::

How many wrong shapes are there? One might expect very many. There is one.

:::law Two shapes
Let $s = \sqrt{-5}$, and let $L$ be a set of numbers $a + bs$ that contains more than $0$, and with any two numbers their sum and their difference, and with each number its product with $s$. Then $L$ can be turned and stretched into the grid with the basis $1, s$ or into the grid with the basis $1, \frac{1 + s}2$. Not both are possible.
:::

:::try shortest
Prove it. Divide all numbers of $L$ by a shortest one other than $0$. Then $1$ is in the new grid $L'$, and no number in it except $0$ is shorter than $1$. Which numbers $x + ys$ with small $y > 0$ can be in it?
+++ A hint
With $1$ also $s$ is in $L'$. Take a number $z = x + ys$ in $L'$ with the smallest $y > 0$. Then $y = \frac1m$ with a whole number $m$. One can choose $x$ between $-\frac12$ and $\frac12$.
+++ Another hint
From $x^2 + 5y^2 \ge 1$ it follows that $m \le 2$.
+++ Ours
The heights $y$ of the numbers of $L'$ are the multiples of the smallest one, for otherwise subtracting would give a smaller one. As $s$ has the height $1$, the smallest one is $\frac1m$. The numbers of height $0$ in $L'$ are the whole numbers, since between them there would be one shorter than $1$. So $L'$ has the basis $1, z$, and by subtracting whole numbers from $z$ we get $-\frac12 \le x \le \frac12$. Now $1 \le x^2 + 5y^2 \le \frac14 + \frac5{m^2}$, so $m^2 \le \frac{20}3$ and $m \le 2$.

For $m = 1$ also $z - s = x$ is in $L'$, so $x = 0$ and $L'$ has the basis $1, s$.

For $m = 2$ the number $2z - s = 2x$ is in $L'$, so $x$ is $0$ or $\pm\frac12$. If $x = 0$, then $sz = -\frac52$ would be in $L'$, which is false. So $x = \pm\frac12$, and as whole numbers may be added, $L'$ has the basis $1, \frac{1 + s}2$.

The two shapes are different. In the first grid the shortest numbers other than $0$ are $\pm1$, and the shortest ones that are not multiples of them have the length $\sqrt5$. In the second these lengths are $1$ and $\sqrt{\frac32}$.
:::

So there are two kinds, the right shape and the wrong one. That reminds us of the world $1, 5, 9, \dots$ with its two kinds of primes. And indeed the comparison is exact. Two wrong shapes give a right one when multiplied, and the number of factors is always the same here, too. In general there may be more shapes, and then [the same law as for the worlds with a step](A:ring.factors.carlitz) holds: the number of factors is fixed exactly if there are at most two kinds, provided there are primes of every kind.

:::try primes
For each of the primes $p = 3, 7, 23, 29, 41$ there is such a collection with a cell that is $p$ times as large as that of the whole grid. It has the right shape exactly if $p = a^2 + 5b^2$ with whole numbers $a$ and $b$. For which of the five is this so? What can you say about $2p$ in the other cases?
+++ Ours
It is $29 = 3^2 + 5 \cdot 2^2$ and $41 = 6^2 + 5 \cdot 1^2$. For $3$, $7$ and $23$ there is no such sum. But $6 = 1 + 5$, $14 = 9 + 5$ and $46 = 1 + 45$. The wrong shape times the missing part of $2$ is a right one. [This is always so](A:nt.ideals.five), and one can even read it off from the last digit: for primes that end in $1$ or $9$ and leave the remainder $1$ on division by $4$, $p$ itself has the form $a^2 + 5b^2$, for those that end in $3$ or $7$ and leave the remainder $3$, it is $2p$.
:::

:::answer 1
Couples, kinds, a minus, a splinter, a wrong shape. **What is missing when there are several ways to factor?** Answer again. What do the examples have in common?
:::

# Twenty-six
@ What does one gain if factorisation is unique?

The number $26$ stands between $25$ and $27$, between a square and a cube. Fermat claimed that no other whole number stands like this directly after a square and directly before a cube. The proof shows what unique factorisation is good for, and also how it can deceive.

We look for whole numbers with $x^2 + 2 = y^3$. With $t = \sqrt{-2}$ the left side comes apart:
$$(x + t)(x - t) = y^3 .$$
In the world of the numbers $a + bt$ factorisation [is unique](A:nt.diophantine.factor), up to signs. If a product of two numbers without a common factor is a cube, each of them is a cube.

:::try coprime
Let $x^2 + 2 = y^3$. Show that $x$ is odd. Then show that $x + t$ and $x - t$ have no common factor other than $\pm1$.
+++ A hint
A common factor divides the difference $2t$. Compare the squares of the distances from $0$.
+++ Ours
If $x$ were even, then $y^3$ would be even, so $y$ too, and $y^3$ would be divisible by $8$. But $x^2 + 2$ leaves the remainder $2$ on division by $4$.

For $a + bt$ the square of the distance is $a^2 + 2b^2$, and for a product these values are multiplied. A common factor divides $2t$, so its value divides $8$. It also divides $x + t$, so its value divides $x^2 + 2$, which is odd. So its value is $1$, and it is $1$ or $-1$.
:::

:::try sandwich
Finish the proof.
+++ A hint
Let $x + t = (a + bt)^3$. Multiply out, and compare what stands at $t$.
+++ Ours
Both $1$ and $-1$ are cubes, so $x + t$ itself is a cube $(a + bt)^3$ with whole $a$ and $b$. Multiplied out,
$$(a + bt)^3 = a(a^2 - 6b^2) + b(3a^2 - 2b^2)t .$$
So $b(3a^2 - 2b^2) = 1$. Then $b = \pm1$ and $3a^2 - 2 = \pm1$, so $a^2 = 1$ and $b = 1$. It follows that $x = a(1 - 6) = \pm5$ and $y^3 = 27$.
:::

The proof is so smooth that one would like to use it for every number $k$ in the place of $2$. For $x^2 + k = y^3$ it gives $b(3a^2 - kb^2) = 1$, so $b = \pm1$ and $3a^2 = k \pm 1$. So one only has to look whether $k + 1$ or $k - 1$ is three times a square.

:::piece cubes
:::

*Go through the values of $k$, and compare what the argument finds with what a search finds.* Where does the argument miss something?

:::try traitor
For $k = 26$ the argument gives $a = \pm3$, and so $x = \pm207$, $y = 35$. Indeed $207^2 + 26 = 35^3$. But everybody sees another solution: $1^2 + 26 = 3^3$. Where is the mistake?
+++ A hint
Write down two factorisations of $27$ with $u = \sqrt{-26}$.
+++ Ours
It is $27 = 3 \cdot 3 \cdot 3 = (1 + u)(1 - u)$. For $a + bu$ the square of the distance from $0$ is $a^2 + 26b^2$, and this is never $3$. So $3$, with the value $9$, cannot be split. The numbers $1 + u$ and $1 - u$ have the value $27$, and if one of them could be split, a factor would have the value $3$. So they cannot be split either, and there are two factorisations, one with three and one with two factors. The two numbers $1 + u$ and $1 - u$ have no common factor, their product is a cube, and still neither of them is a cube.
:::

So the argument was wrong, although it found a solution that one would hardly guess. A true result does not make a proof right.

:::try nineteen
For $k = 19$ the argument finds nothing, since neither $18$ nor $20$ is three times a square. But $18^2 + 19 = 343 = 7^3$. The world of the numbers $\frac{a + b\sqrt{-19}}2$, with $a$ and $b$ both even or both odd, [has only ideals of the right shape](A:nt.ideals.not-euclidean), so factorisation is unique there. Find the cube root of $-18 + \sqrt{-19}$ in it.
+++ A hint
It must have the value $7$, so $a^2 + 19b^2 = 28$.
+++ Ours
So $a = \pm3$, $b = \pm1$. Let $v = \sqrt{-19}$. Then $(3 + v)^3 = 27 + 27v + 9v^2 + v^3 = 27 - 171 + 27v - 19v = -144 + 8v$. Divided by $8$ this is
$$\left(\frac{3 + v}2\right)^3 = -18 + v .$$
Here nothing was wrong with the thought. We had only looked for the root in too small a world. The numbers with halves were missing.
:::

A proof that uses unique factorisation should say so, and give a reason. In the 1840s Ernst Eduard Kummer studied numbers that one gets by dividing a circle into equal parts. He saw that among them [factorisation is not always unique](https://en.wikipedia.org/wiki/Ideal_number), and he also found a remedy. He called what is missing *ideal numbers* and calculated with them as if they were there. That is where the word "ideal" comes from.

:::try common
Factorisation is also unique in the world of the numbers $\frac{a + b\sqrt{-7}}2$, with $a$ and $b$ both even or both odd. For $k = 7$ the argument finds nothing. But $1^2 + 7 = 2^3$. And here the halves alone do not help, for $1 + \sqrt{-7}$ is not a cube in the larger world either. What went wrong this time?
+++ A hint
Which step came before the cube roots?
+++ Ours
With $w = \sqrt{-7}$ we have $1 + w = 2 \cdot \frac{1 + w}2$ and $1 - w = 2 \cdot \frac{1 - w}2$. So both factors are divisible by $2$ in the larger world, and nothing says that they must be cubes. For $k = 2$ we had excluded a common factor, since $x$ was odd and so $y$ too. Here $y$ is even.

(And $1 + w$ is not a cube there. It has the value $8$, so its cube root would have the value $2$. The only numbers with this value are $\frac{\pm1 \pm w}2$, and their cubes are $\frac{\pm5 \pm w}2$.)
:::

:::answer 2
One argument, right for $2$, wrong for $26$ and for $7$, and for $19$ right in a larger world. **What is missing when there are several ways to factor?** How would you check whether one may trust such an argument?
:::

# Forty primes in a row
@ What do primes in a row have to do with shapes?

In 1772 Leonhard Euler noticed something strange about the formula $n^2 + n + 41$. For $n = 0$ it gives $41$, for $n = 1$ it gives $43$, then $47$, $53$, $61$ and so on. All of them are prime numbers, and this goes on up to $n = 39$.

:::piece row
:::

*Change the number $q$ in $n^2 + n + q$.* Dark fields are primes. For which $q$ does the row begin with primes as long as it possibly can?

:::try longest
Show that $n^2 + n + q$ cannot be prime for all $n$ from $0$ to $q - 1$, if $q \ge 2$. So $q - 1$ primes from $n = 0$ to $n = q - 2$ are the most that one can hope for.
+++ Ours
For $n = q - 1$ one gets $(q - 1)q + q = q^2$.
:::

For $q = 41$ the hope is fulfilled. It is also fulfilled for $q = 2, 3, 5, 11, 17$. One can search as long as one likes and finds no further $q$.

The reason lies in factorisation. Let $\theta = \frac{1 + \sqrt{1 - 4q}}2$. It satisfies $\theta^2 = \theta - q$. So one can calculate with the numbers $a + b\theta$. The square of the distance of $a + b\theta$ from $0$ is $a^2 + ab + qb^2$. And
$$n^2 + n + q = (n + \theta)(n + 1 - \theta) .$$
So Euler's numbers come apart in this world, though they are prime in ours.

:::law Primes in a row
Let $q \ge 2$. The numbers $n^2 + n + q$ with $0 \le n \le q - 2$ are all prime exactly if factorisation in the world of the numbers $a + b\theta$ is unique, up to the order and the sign.
:::

We prove both directions. First let one of the numbers not be prime.

:::try composite
Let $m = n^2 + n + q$ be composite with $0 \le n \le q - 2$, and let $p$ be its smallest prime factor. Show that $p < q$, that $p$ cannot be split in the world of $\theta$, and that $p$ nevertheless divides a product without dividing one of the factors.
+++ A hint
How large is $m$ at most? Which numbers $a^2 + ab + qb^2$ with $b \neq 0$ are smaller than $q$?
+++ Ours
It is $m \le (q - 2)^2 + (q - 2) + q = q^2 - 2q + 2 < q^2$ for $q \ge 2$. As $m$ is composite, $p^2 \le m$, so $p < q$.

If $p$ came apart into two numbers other than $\pm1$, each would have the value $p$, since the values are multiplied to $p^2$ and only $\pm1$ have the value $1$. But $4(a^2 + ab + qb^2) = (2a + b)^2 + (4q - 1)b^2$. For $b \neq 0$ this is at least $4q - 1$, so the value, a whole number, is at least $q$. For $b = 0$ it is a square. So the value $p$ does not occur.

But $p$ divides $m = (n + \theta)(n + 1 - \theta)$ and neither of the factors, for $\frac np + \frac1p\theta$ is not in our world. If factorisation were unique, $p$ would have to occur among the factors of one of them. So it is not unique.
:::

Now let all these numbers be prime. We show that all grids have the right shape, in the same way as for $\sqrt{-5}$.

:::try straight
Let $L$ be an ideal, not only $0$, divided by its shortest number. So $1$ and $\theta$ are in $L$, and no number in it except $0$ is shorter than $1$. Show that $L$ has a basis $1, z$ with $z = \frac{k + \theta}m$ and whole numbers $k$ and $m \ge 1$, and that $m$ divides $k^2 + k + q$.
+++ A hint
Multiply $z$ by $k + 1 - \theta$.
+++ Ours
As before the smallest height is that of $\theta$ divided by a whole number $m$. Let $z$ have this height. Then $mz - \theta$ has the height $0$, so it is a whole number $k$. The numbers of height $0$ are whole, and so $1, z$ is a basis.

With $z$ also $(k + 1 - \theta)z$ is in $L$. It is $\frac{(k + 1 - \theta)(k + \theta)}m = \frac{k^2 + k + q}m$, a rational number, so one of height $0$. So it is a whole number.
:::

:::try finish
Finish the proof. Show that $m = 1$.
+++ A hint
$z$ may be changed by whole numbers. So choose the real part of $z$ between $-\frac12$ and $\frac12$. What follows for $m$ from the fact that $z$ is not shorter than $1$?
+++ Ours
The imaginary part of $z$ is $\frac{\sqrt{4q - 1}}{2m}$. So $1 \le \frac14 + \frac{4q - 1}{4m^2}$, and $3m^2 \le 4q - 1$. For $q = 2$ this gives $m = 1$. For $q \ge 3$ it follows that $m \le q - 1$, since $3(q - 1)^2 - (4q - 1) = 3q^2 - 10q + 4$ is positive.

One may change $k$ by multiples of $m$, that changes $z$ by whole numbers. So let $0 \le k \le m - 1 \le q - 2$. Then $k^2 + k + q$ is one of our prime numbers. It is at least $q$, so greater than $m$. But $m$ divides it. So $m = 1$, and $L$ is the whole grid.

So every ideal has the right shape and consists of the multiples of one number. [Then factorisation is unique](R:dev.ring.factors.pid-unique.two-halves).
:::

For $q = 41$ one only has to know that $3m^2 \le 163$, so $m \le 7$. So one has to look at $k^2 + k + 41$ for $k \le 6$ only. The seven primes $41, 43, 47, 53, 61, 71, 83$ already prove that factorisation is unique, and then they guarantee the other thirty-three.

:::try seven
Check in the same way that seven primes are enough: if $k^2 + k + q$ is prime for all $k \ge 0$ with $3(k + 1)^2 \le 4q - 1$, then it is prime for all $k \le q - 2$. For which $q$ up to $50$ do you have to look at more than three numbers?
+++ Ours
In the last proof we used only $k \le m - 1$ with $3m^2 \le 4q - 1$. So these few primes give unique factorisation, and by the other direction this gives the whole row. One has to look at $k = 0, \dots, M - 1$, where $M$ is the greatest number with $3M^2 \le 4q - 1$. It is $M \ge 4$ if $4q - 1 \ge 48$, so for $q \ge 13$.
:::

Are there larger $q$? In 1952 Kurt Heegner, a private scholar from Berlin, published a proof that there are none. It was not accepted. Alan Baker in 1966 and Harold Stark in 1967 gave proofs that were, and Stark then compared his own with Heegner's and found that [Heegner had essentially been right](https://en.wikipedia.org/wiki/Stark%E2%80%93Heegner_theorem). Heegner had died in 1965. So $41$ is the last number of its kind.

# Your turn
@ What would you miss?

## Four problems

:::try even
**The world of the even numbers.** Take $1$ and all even positive numbers. Which of them cannot be split? Show that factorisation is not unique, but that the number of factors is always the same.
+++ A hint
How often can one divide by $2$?
+++ Ours
A number that is divisible by $4$ is $2$ times an even number. So exactly the numbers of the form $2u$ with an odd $u$ cannot be split. For example $36 = 2 \cdot 18 = 6 \cdot 6$. But each irreducible number contains the factor $2$ exactly once. So a number that contains $2$ exactly $e$ times has exactly $e$ factors in every splitting. Here all odd numbers greater than $1$ are missing.
:::

:::try powers
**Rulers of length $2^k$.** In how many ways can one write $\{0, 1, \dots, 2^k - 1\}$ as $A + B$, for $k \ge 1$? Describe the sets by the binary digits of their numbers.
+++ A hint
In how many ways can one write $2^k$ as a product of powers of $2$ greater than $1$ if the order matters?
+++ Ours
The factors are $2^{e_1}, 2^{e_2}, \dots$ with $e_1 + e_2 + \dots = k$ and $e_i \ge 1$. One gets such a sum if one writes $k$ ones in a row and decides at each of the $k - 1$ gaps whether to separate. So there are $2^{k - 1}$ ways.

One can also see this directly. Each number below $2^k$ has $k$ binary digits. Give each digit to $A$ or to $B$. $A$ consists of the numbers that have ones only at the places of $A$. There are $2^k$ ways to share the digits, and the order of $A$ and $B$ does not count. That gives $2^{k - 1}$, and these are all.
:::

:::try six2
**The shapes for $\sqrt{-6}$.** Show that there are two shapes for the ideals of the world $a + b\sqrt{-6}$ with whole $a$ and $b$. Which factorisation of $10$ shows that factorisation is not unique?
+++ A hint
Do everything as for $\sqrt{-5}$. If $z = \frac{k + s}m$ with $s = \sqrt{-6}$, then $m$ divides $k^2 + 6$.
+++ Ours
Let $1, z$ be the basis with a shortest number $1$, with $z = \frac{k + s}m$, and with the real part of $z$ between $-\frac12$ and $\frac12$. From $1 \le \frac14 + \frac6{m^2}$ one gets $m^2 \le 8$, so $m \le 2$. For $m = 1$ it is the right shape. For $m = 2$ the number $k^2 + 6$ is even, so $k$ is even, and one can take $z = \frac s2$. This grid has rectangular cells too, but with the sides $1$ and $\frac{\sqrt6}2$ in place of $1$ and $\sqrt6$. It is closed under multiplication by $s$, for $s \cdot \frac s2 = -3$. Stretched by $2$ it is the ideal with the basis $2, s$, so it does occur. The two shapes are different, since the ratio of the sides is different.

And $10 = 2 \cdot 5 = (2 + s)(2 - s)$. The values are $4, 25, 10, 10$, and $a^2 + 6b^2$ is never $2$ or $5$. So no factor can be split.
:::

:::try thirds
**Two and two.** In the world of the numbers $a + b\sqrt{-3}$ with whole $a$ and $b$ it is $4 = 2 \cdot 2 = (1 + \sqrt{-3})(1 - \sqrt{-3})$. Show that no factor can be split. Then show that the two factorisations become the same if one adds the numbers $\frac{a + b\sqrt{-3}}2$ with odd $a$ and $b$.
+++ A hint
Which numbers of the larger world have the distance $1$ from $0$?
+++ Ours
All factors have the value $4$, for the square of the distance $a^2 + 3b^2$. A factor other than $\pm1$ of one of them would have the value $2$, and $a^2 + 3b^2$ is never $2$.

In the larger world $\omega = \frac{1 + \sqrt{-3}}2$ has the value $\frac{1 + 3}4 = 1$, and its mirror image $\bar\omega = 1 - \omega$ is its reciprocal. So $1 + \sqrt{-3} = 2\omega$ and $1 - \sqrt{-3} = 2\bar\omega$ differ from $2$ only by factors that divide $1$. Such factors do not count, as signs do not. So the two factorisations are the same. Here no prime number was missing, but a unit. (There is a second remark: $2$ still does not split in the larger world, as $a^2 + ab + b^2$ is never $2$.)
:::

:::answer 3
**When is there only one way to factor, and what is missing when there are several?** Answer for the last time.
:::

:::ours
**Our answer.** Splitting is easy, one only has to go on until nothing can be split. That all ways lead to the same end is a special property. It holds if everything that cannot be split is prime, that is, if it cannot be shared out between two factors.

Where it does not hold, the irreducible things are couples or larger groups of things that do not exist in this world. One sees them only by their traces. In a world with a step they are ordinary primes with the wrong remainder. Among the sets it is a polynomial with a minus. Among messages it is a splinter that is not a word. Among the numbers $a + b\sqrt{-5}$ it is a grid of the wrong shape.

One need not know the missing things one by one. In our worlds with a step and in the worlds of quadratic numbers they come in finitely many kinds, and the kinds can be multiplied. If there is only one kind, nothing is missing. If there are two, at least the number of factors is certain.

And whether something is missing can depend on very little. That $n^2 + n + 41$ gives forty primes in a row is the same fact as that nothing is missing in a certain world.
:::

## Still open

Take a negative number under the root, and admit the halves wherever one can calculate with them, as for $-19$. Then it is known in which worlds factorisation is unique. There are nine. For positive numbers under the root it looks completely different. Unique factorisation seems to occur very often there. Gauss already conjectured that there are infinitely many such worlds. [Nobody has been able to prove it](https://en.wikipedia.org/wiki/List_of_number_fields_with_class_number_one). It is not even known whether there are infinitely many worlds of whole numbers of any finite degree in which factorisation is unique.
