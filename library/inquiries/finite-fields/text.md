title: Arithmetic for few
question: What does a world with finitely many numbers look like?
design: finite-fields
needs: calculating with remainders modulo a prime; polynomials, division with remainder and unique factorisation; dimension of a vector space; greatest common divisors; power series as a tool for counting
colour: #355e3b
form: chapters

# Four signs
@ How many numbers can a world have?

Suppose that you may invent arithmetic, but you get only four signs: $0$, $1$, $a$ and $b$. You need a table for addition and one for multiplication. Everything that one learned at school shall remain true: the order does not matter, brackets may be moved, $x(y + z) = xy + xz$, one can subtract, and one can divide by everything except $0$.

What $0$ and $1$ do is clear in most cells. The others are up to you.

:::piece tables
:::

*Press a cell to change it.* The piece reads all your entries and names the first rule that is broken. How many ways are there to break none?

A good start is to try what one knows from clocks, where after $3$ comes $0$ again. With $a = 2$ and $b = 3$ this gives $a \cdot a = 4 = 0$. And then one cannot divide by $a$: from $a \cdot a = 0$ would follow $a = 0$. *A clock with four hours has too much zero.*

:::try four
Show that at most one way of filling the tables obeys all rules.
+++ A hint
Add $1$ again and again: $1$, $1 + 1$, $1 + 1 + 1$. When does one come back to $0$?
+++ Another hint
If one comes back after three steps, then $0$, $1$ and $1 + 1$ are three of the signs. What is the fourth sign plus $1$?
+++ Ours
The sums $0$, $1$, $1 + 1$, … cannot all be different. If two of them are equal, subtract the shorter from the longer. So some sum of at least one $1$ is $0$. Take the shortest of these, with $m$ ones. We have $2 \le m \le 4$, since $1 \ne 0$.

$m = 4$ is impossible: $(1 + 1)(1 + 1) = 0$, but $1 + 1 \ne 0$. If $m = 3$, let $x$ be the sign that is not among $0$, $1$, $1 + 1$. Then $x + 1$ is not $x$, and it is not one of the other three, since $x$ would then be one of them as well. There is no fifth sign. So $m = 2$, and $1 + 1 = 0$. So $x + x = x(1 + 1) = 0$ for each $x$.

Now $a + 1$ is not $a$, not $1$ and not $0$. So $a + 1 = b$, and the whole addition follows, for instance $a + b = a + a + 1 = 1$.

For $a \cdot a$ the values $0$ and $a$ are excluded, since one could divide by $a$. If $a \cdot a = 1$, then $(a + 1)(a + 1) = 1 + a + a + 1 = 0$, and so $a + 1 = 0$. This is false. So $aa = b$. Then $ab = a(a + 1) = b + a = 1$, and $bb = b(a + 1) = 1 + b = a$.
:::

The piece says that these tables do obey all rules. So there is a world with four numbers. We call a set of numbers with all these rules, in which $0 \ne 1$, a **field**, and a finite one also a *world*.

With a prime number $p$ of signs one has the remainders modulo $p$. There is $2$, $3$, $4$, $5$, $7$. And six?

:::try prime
Let a world be given, and let $m \ge 1$ be the smallest positive number of ones whose sum is $0$. Show that $m$ is a prime number.
+++ A hint
The case $m = 4$ above shows how.
+++ Ours
$m = 1$ would say $1 = 0$, and this is excluded. If $m = rs$ with $1 < r, s < m$, then the sum of $r$ ones times the sum of $s$ ones is the sum of $m$ ones, that is, $0$. Neither factor is $0$. But in a field a product of two such factors is not $0$: divide by one of them.
:::

:::try powers
So each world contains the sums of ones, and these are the remainders modulo a prime $p$. Show that the whole world has $p^n$ numbers for some $n \ge 1$. So there is no world with six numbers, and none with ten.
+++ A hint
Numbers of the world can be added to one another, and they can be multiplied by the remainders modulo $p$. What is a set with these two operations?
+++ Ours
It is a vector space over the field $\mathbb{F}_p$ of the remainders modulo $p$. It is finite, so it has a finite basis $v_1, \dots, v_n$. Each number of the world is $c_1v_1 + \dots + c_nv_n$ with remainders $c_i$ in exactly one way. There are $p$ choices for each $c_i$. As $1 \ne 0$, $n$ is at least $1$.
:::

:::law Only powers of a prime
A field with finitely many elements has $p^n$ elements, where $p$ is a prime and $n \ge 1$. In it the sum of $p$ equal numbers is always $0$.
:::

This is a [short law](A:ring.multiple.field-size), and it only forbids. It does not say that there is a world with $8$ numbers, or with $2^{100}$. Nor does it say whether there might be several with $8$.

:::answer 0
**What does a world with finitely many numbers look like?** You know those with a prime number of numbers, and one with four. What do you expect of the others?
:::

# A sieve
@ Is there a world for each power of a prime?

A world with $4$ numbers is no accident. With $b = a + 1$ all four are $c + da$ with $c$ and $d$ modulo $2$, and $a^2 = a + 1$. So $a$ is a root of $x^2 + x + 1$, a polynomial that has no root modulo $2$. This works in general. Take a polynomial $f$ of degree $n \ge 1$ modulo $p$ that is no product of polynomials of smaller degree, an **irreducible** one. The $p^n$ expressions $c_0 + c_1t + \dots + c_{n-1}t^{n-1}$, with each product replaced by its remainder on division by $f$, are [a field](A:ring.splitting.quotient), and $t$ is a root of $f$. The same works over any field in place of the remainders modulo $p$.

So we need irreducible polynomials modulo $p$, one of each degree. Numbers without factors are found with a sieve. Do the same here.

:::piece sieve
:::

*Here are all polynomials modulo $2$ of the degrees $1$ to $5$, written by their coefficients:* $1011$ *stands for* $x^3 + x + 1$. *Press one that is not crossed out, and all its proper multiples among them are crossed out.* Which ones are left, and how many are there of each degree?

One finds $2$, $1$, $2$, $3$, $6$ for the degrees $1$ to $5$. So far the sieve has never run dry. But nobody writes down all polynomials of degree $100$. How can one be sure that something is left?

By a complete account. Every polynomial with leading coefficient $1$ is a product of irreducible ones with leading coefficient $1$, and up to their order in one way only. This follows from division with remainder, as for whole numbers. There are $q^n$ of degree $n$ over a world with $q$ numbers, for each of the $n$ other coefficients can be anything. So the irreducible ones have to be just numerous enough to produce so many products.

:::try account
Let $N_d$ be the number of irreducible polynomials of degree $d$ with leading coefficient $1$ over a field with $q$ elements. Show the following equation of power series:
$$1 + qz + q^2z^2 + q^3z^3 + \dots = \prod_{d \ge 1} \left(1 + z^d + z^{2d} + z^{3d} + \dots\right)^{N_d} .$$
+++ A hint
Write $z^{\deg f}$ for each polynomial $f$ with leading coefficient $1$, and add up.
+++ Another hint
If one multiplies out on the right, one chooses for each irreducible polynomial how often it occurs.
+++ Ours
On the left the coefficient of $z^n$ is the number of polynomials of degree $n$ with leading coefficient $1$. On the right there is one bracket for each irreducible polynomial $g$. A choice of the summand $z^{kd}$ in the bracket of $g$, with $d = \deg g$, stands for the factor $g^k$. If one chooses in all brackets, and in almost all of them the summand $1$, one gets $z^n$, where $n$ is the degree of the product of the chosen factors. Each polynomial arises from exactly one choice, since the factorisation is unique. For each $n$ only the finitely many brackets with $d \le n$ matter.
:::

:::try balance
Let $n \ge 1$. Derive from it that $q^n$ is the sum of $dN_d$ over all positive divisors $d$ of $n$.
+++ A hint
The left side is $\frac1{1 - qz}$, and the bracket is $\frac1{1 - z^d}$. A product becomes a sum if one takes $z\frac{F'}F$ for each series $F$.
+++ Ours
For a series $F$ with constant term $1$ let $L(F) = z\frac{F'}F$. The rule for products gives $L(FG) = L(F) + L(G)$, and this holds for our infinite product as well, since each power of $z$ feels only finitely many factors.

For $F = \frac1{1 - z^d}$ we get $L(F) = \frac{dz^d}{1 - z^d} = d\,(z^d + z^{2d} + \dots)$. For $F = \frac1{1 - qz}$ we get $qz + q^2z^2 + \dots$. So
$$qz + q^2z^2 + q^3z^3 + \dots = \sum_{d \ge 1} dN_d\,(z^d + z^{2d} + z^{3d} + \dots) .$$
The number $dN_d$ contributes to $z^n$ exactly if $d$ divides $n$.
:::

For $q = 2$ and $n = 6$ this is $64 = 1 \cdot 2 + 2 \cdot 1 + 3 \cdot 2 + 6N_6$. So $N_6 = 9$, and nobody had to sieve.

:::try left
Show that $N_n \ge 1$ for every $n \ge 1$ and for every finite field, whatever its number $q$ of elements.
+++ A hint
How much can the smaller divisors use up?
+++ Ours
For $n = 1$ we have $N_1 = q$. Let $n > 1$. Each summand is at most the whole, so $dN_d \le q^d$. The divisors $d < n$ of $n$ are at most $n - 1$. So
$$nN_n \ge q^n - (q + q^2 + \dots + q^{n-1}) = q^n - \frac{q^n - q}{q - 1} \ge q^n - (q^n - q) = q > 0 .$$
:::

So there is a world with $p^n$ numbers for every prime $p$ and every $n \ge 1$. And irreducible polynomials are not even rare. The smaller divisors of $n$ use up at most $q + q^2 + \dots + q^{\lfloor n/2 \rfloor} < 2q^{n/2}$ of the $q^n$. So of the polynomials of a large degree $n$ about one in $n$ is irreducible. There is also [an exact formula](A:nt.functions.irreducible-count).

There are usually many of them. For $8$ numbers one can take $x^3 + x + 1$ or $x^3 + x^2 + 1$. Are these two worlds, or two descriptions of one? With $8$ numbers one can settle it by trying. With $2^{100}$ one cannot, and a world does not say from which polynomial it was made. One needs something that is true in *every* world with $q$ numbers.

:::try everybody
Let a field have $q$ elements. Show that $x^q = x$ for *all* its elements.
+++ A hint
Let $x \ne 0$. Multiply all elements other than $0$ by $x$. What happens to the list, and what to the product of the list?
+++ Ours
For $x = 0$ it is true. Let $x \ne 0$, and let $c_1, \dots, c_{q-1}$ be all elements other than $0$. The products $xc_1, \dots, xc_{q-1}$ are different and not $0$. So they are the same elements in another order. The product of all of them is the same: $x^{q-1}c_1 \cdots c_{q-1} = c_1 \cdots c_{q-1}$. Divide by $c_1 \cdots c_{q-1}$.
:::

So $x^q - x$ has $q$ roots in a world with $q$ numbers. It has the degree $q$. So these are all its roots, and it is the product of the $q$ factors $x - c$. *Every number satisfies the same equation, and the equation has no other solutions.*

:::try same
Let $K$ be the field made with an irreducible polynomial $f$ of degree $n$ modulo $p$, and let $L$ be any field with $p^n$ elements. Show that $f$ has a root in $L$, and that $K$ and $L$ are the same up to the names of the numbers.
+++ A hint
In $K$ one has $t^q = t$ with $q = p^n$. What does this say about $f$ and $x^q - x$?
+++ Another hint
If $s$ is a root of $f$ in $L$, send $c_0 + c_1t + \dots$ to $c_0 + c_1s + \dots$.
+++ Ours
$t^q - t = 0$ in $K$ means that the remainder of $x^q - x$ on division by $f$ is $0$. So $f$ divides $x^q - x$. In $L$ the polynomial $x^q - x$ is a product of factors $x - c$. So $f$ is a number times a product of some of them, at least one, and it has a root $s$ in $L$.

The map $c_0 + c_1t + \dots + c_{n-1}t^{n-1} \mapsto c_0 + c_1s + \dots + c_{n-1}s^{n-1}$ keeps sums. It keeps products, because $f(s) = 0$, so that replacing by the remainder does no harm. Two different elements have different images: if $u \ne 0$ went to $0$, then $1 = u \cdot \frac1u$ would go to $0$, but it goes to $1$. Both sides have $p^n$ elements. So every element of $L$ is reached.
:::

:::law One world for each power
For every prime $p$ and every $n \ge 1$ there is a field with $p^n$ elements, and any two of them differ only in the names of their numbers.
:::

One writes $\mathbb{F}_q$ for [the field with $q$ elements](A:fld.power.one-field). It is *the* field, although nobody has to say which polynomial was used. For infinite fields the number of elements says very little: the fractions and the numbers $u + v\sqrt2$ with fractions $u$ and $v$ can both be put in a list. For each $N = 1, 2, 3, \dots$ write down the finitely many $u + v\sqrt2$ in which the numerators and denominators of $u$ and $v$ have at most the size $N$, and leave out what is there already. With $v = 0$ this lists the fractions. But no change of names turns one field into the other. It would keep $1$ and so $2 = 1 + 1$, and only the second field contains a solution of $x^2 = 2$. For if a fraction $\frac ab$ in lowest terms were one, then $a^2 = 2b^2$. So $a$ would be even, then $b$ too, and the fraction would not be in lowest terms.

:::read R:dev.fld.power.one-field.eight-elements | Is there a field with $8$ elements, and is there only one?
Here the same is done the other way round: one does not look for an irreducible polynomial at all. One takes a field in which $x^q - x$ falls into factors of degree $1$, with $q = p^n$ and where $p$ ones are $0$, and finds that the solutions of $x^q = x$ in it are a field by themselves.
:::

:::answer 1
**What does a world with finitely many numbers look like?** You know how many there are. But do you *see* one of them? How would you draw it?
:::

# The slide rule
@ Can one multiply by turning?

Take the world modulo $13$. Begin with $1$ and double again and again:
$$\begin{aligned} & 1,\ 2,\ 4,\ 8,\ 3,\ 6,\ 12, \\ & 11,\ 9,\ 5,\ 10,\ 7,\ \text{and again } 1 . \end{aligned}$$
All twelve numbers other than $0$ have come, each once. Write them round a circle in this order. Then multiplying by $2$ is a turn by one place, and multiplying by $8 = 2^3$ is a turn by three places. *Two such rings, one inside the other, are a slide rule.*

:::piece slide
:::

*Turn the inner ring until its $1$ stands at your first number. Look for the second number on the inner ring, and read the product outside.* Then change the world. What must one do to divide?

Turn back: division subtracts the places. The worlds with $8$ and $9$ numbers are not the clocks with $8$ and $9$ hours, where $2 \cdot 4 = 0$ and $3 \cdot 3 = 0$, and it works there as well. Is that always so? In the world modulo $13$ not every number visits all the others: $3$ gives only $1, 3, 9$. One has to choose the right one. Why is there always a right one?

For $x \ne 0$ let the **order** of $x$ be the smallest $m \ge 1$ with $x^m = 1$. It says how many different places the walk $1, x, x^2, \dots$ visits.

:::try orders
Let $x$ have the order $m$.
(a) Show that $x^k = 1$ exactly if $m$ divides $k$. What order has $x^r$, if $r \ge 1$ divides $m$?
(b) Let $y$ have the order $n$, and let $\gcd(m, n) = 1$. Show that $xy$ has the order $mn$.
+++ A hint
For (b): let $(xy)^k = 1$. Take the $m$th power.
+++ Ours
(a) Let $k = sm + e$ with $0 \le e < m$. Then $x^k = x^e$, and this is $1$ only for $e = 0$. If $r \ge 1$ divides $m$, then $(x^r)^k = 1$ exactly if $m$ divides $rk$, that is, if $\frac mr$ divides $k$. So $x^r$ has the order $\frac mr$.

(b) $(xy)^{mn} = 1$. Let $(xy)^k = 1$. The $m$th power gives $y^{km} = 1$, so $n$ divides $km$. As $\gcd(m, n) = 1$, $n$ divides $k$. In the same way $m$ divides $k$. So $mn$ divides $k$, again because $\gcd(m, n) = 1$.
:::

:::try visitall
Let $m$ be the largest order that occurs in a field with $q$ elements. Show first that every order divides $m$, and then that $m = q - 1$.
+++ A hint
Suppose that the order $n$ of $y$ does not divide $m$. Then some prime $\ell$ occurs in $n$ more often than in $m$. Build an element of larger order.
+++ Another hint
If all orders divide $m$, every number except $0$ is a root of one polynomial.
+++ Ours
Let $x$ have the order $m$ and $y$ the order $n$, and let the prime $\ell$ occur in $m$ exactly $i$ times and in $n$ exactly $j$ times, with $j > i$. By (a) $x^{\ell^i}$ has the order $\frac m{\ell^i}$, which is not divisible by $\ell$, and $y^{n/\ell^j}$ has the order $\ell^j$. By (b) their product has the order $\frac m{\ell^i} \cdot \ell^j > m$. This contradicts the choice of $m$. So every order divides $m$.

So $x^m = 1$ for all $q - 1$ numbers other than $0$. The polynomial $x^m - 1$ has at most $m$ roots in a field. So $q - 1 \le m$. And $x$ has no more than $q - 1$ different powers, so $m \le q - 1$.
:::

:::law The walk
In every field with $q$ elements there is a number $g \ne 0$ whose powers $1, g, g^2, \dots, g^{q-2}$ are all numbers other than $0$, each once.
:::

[Such a $g$](A:grp.abelian.finite-subgroup-of-field-cyclic) is called a primitive element. The law does not say which number it is. One has to try. But if $g$ is one, then all of them, $g$ included, are the $g^k$ with $\gcd(k, q - 1) = 1$. For $(g^k)^s = 1$ says that $q - 1$ divides $ks$, and the smallest such $s \ge 1$ is $\frac{q-1}{\gcd(k,\,q-1)}$. Modulo $13$ the walkers are $2$, $2^5 = 6$, $2^7 = 11$ and $2^{11} = 7$.

So the products of a world with $q$ numbers are no secret. They are the turns of a circle with $q - 1$ places. But this circle has forgotten the sums. Where on the circle is the sum of $g^i$ and $g^j$?

Nothing seems to be left of the order in addition. The numbers modulo $13$ stand round the circle as if they had been shuffled. Yet one needs very little to restore it.

:::try onemore
Suppose that for each place $k$ on the circle, except one, somebody tells you the place $Z(k)$ of the number that is one more: $1 + g^k = g^{Z(k)}$.
(a) For which $k$ can they not name a place?
(b) Show how one adds *any* two numbers with this list.
+++ A hint
$g^i + g^j = g^i\,(1 + \dots)$.
+++ Ours
(a) For the $k$ with $g^k = -1$, since there is no place for $0$. If $q$ is odd, this is the place opposite to $1$: let $h = g^{(q-1)/2}$, then $h^2 = 1$ and $h \ne 1$, so $h = -1$. If $q$ is a power of $2$, then $-1 = 1$, and it is the place $0$.

(b) If one of the two numbers is $0$, the sum is the other one. For all others $g^i + g^j = g^i(1 + g^{j-i})$. One goes from $i$ to $j$ and looks up the distance $j - i$ in the list. If the list is silent there, then $1 + g^{j-i} = 0$, and the sum is $0$. Otherwise the sum is $g^{\,i + Z(j-i)}$: one turns $i$ by the number that stands there.
:::

*So a whole world is a circle and one list.* For the world with $9$ numbers and a $g$ with $g^2 = g + 1$ this is all:

$$\begin{array}{c|cccccccc} k & 0 & 1 & 2 & 3 & 4 & 5 & 6 & 7 \\ \hline Z(k) & 4 & 2 & 7 & 6 & & 3 & 5 & 1 \end{array}$$

At $4$ the list is silent, for $1 + g^4 = 0$.

:::piece adder
:::

*Press two numbers on the circle. The piece adds them and shows the triangle that it uses.* Press other pairs with the same distance. What happens to the triangle?

It is turned, and nothing else. For each distance $k$ there is one triangle, that of $1$, $g^k$ and $1 + g^k$, and all sums of two numbers other than $0$ with this distance are this one in another place. (For $k = 0$, or where the list is silent, only a line or a single point is left of it.) The reason is $x(y + z) = xy + xz$: *turning is multiplying, and multiplying keeps sums.* Among the rules of the beginning this is the only one in which both operations occur.

:::try shortlist
The list has much less in it than it seems. Show for all $k$ for which it is not silent
$$Z(-k) = Z(k) - k \quad\text{and}\quad Z(pk) = p\,Z(k) ,$$
where places are counted modulo $q - 1$ and $p$ is the prime with $q = p^n$. Then write the list for the world with $8$ numbers and a $g$ with $g^3 = g + 1$. You know only $Z(1) = 3$.
+++ A hint
For the second rule compare $(1 + x)^p$ with $1 + x^p$.
+++ Another hint
In $(1 + x)^p$ the numbers $\binom p1, \dots, \binom p{p-1}$ appear. What are they in a world where $p$ ones are $0$?
+++ Ours
$1 + g^{-k} = g^{-k}(g^k + 1) = g^{Z(k) - k}$. This is the first rule.

For $0 < i < p$ the number $\binom pi = \frac{p!}{i!\,(p-i)!}$ is divisible by $p$, since $p$ occurs above and not below. So $(1 + x)^p = 1 + x^p$ in our world. For $x = g^k$ it says $g^{pZ(k)} = 1 + g^{pk} = g^{Z(pk)}$.

Now let $q = 8$ and $p = 2$, places modulo $7$. From $Z(1) = 3$ the second rule gives $Z(2) = 6$ and $Z(4) = 12 = 5$. The first gives $Z(6) = Z(-1) = 3 - 1 = 2$. The second again: $Z(5) = Z(12) = 4$ and $Z(3) = Z(10) = 8 = 1$. At $0$ the list is silent, since $1 + 1 = 0$. So a single entry has given all six.
:::

# A ruler for a round table
@ Which marks measure every distance once?

Seven people sit round a table. You may put three lamps in front of three of them. For every number $s$ from $1$ to $6$ there shall be *exactly one* pair of lamps, a first and a second one, such that the second stands $s$ places after the first, counted clockwise.

:::piece ruler
:::

*Press seats to put lamps there.* The bar below shows which distances have been measured, and which of them more than once. Seven seats are easy. Then come thirteen seats with four lamps.

:::try seats
Suppose that $k \ge 2$ lamps on $N$ seats measure each distance from $1$ to $N - 1$ exactly once. How large is $N$?
+++ A hint
Count the pairs of a first and a second lamp.
+++ Ours
There are $k(k - 1)$ pairs of a first and a different second lamp. Each has one distance from $1$ to $N - 1$. So $N - 1 = k(k-1)$, that is, $N = k^2 - k + 1$. For $k = 3, 4, 5, 6$ these are $7, 13, 21, 31$.
:::

Finding $5$ lamps on $21$ seats by trying takes a while, and $6$ on $31$ is a test of patience. With a world the solution is written down at once, also for $10$ lamps on $91$ seats. What has a table to do with a field? A table is a circle, and a circle is a walk.

But why should something in the walk happen *exactly once*? Two different planes through $0$ in a space of dimension $3$ have exactly one line in common.

Let $F$ be a world with $q$ numbers. Take an irreducible polynomial of degree $3$ over $F$, and let $K$ be the field with $q^3$ elements that it makes. It is a space of dimension $3$ over $F$. Let $g$ be a number that visits all of $K$ except $0$.

:::try rays
The numbers of $F$ other than $0$ are among the powers of $g$. Which powers? Conclude that $g^i$ and $g^j$ lie on the same line through $0$ exactly if $i$ and $j$ leave the same remainder modulo $N = q^2 + q + 1$.
+++ A hint
There are $q - 1$ of them, and each satisfies $x^{q-1} = 1$.
+++ Ours
Let $x = g^k$. Then $x^{q-1} = 1$ exactly if $q^3 - 1$ divides $k(q - 1)$, that is, if $N$ divides $k$, since $q^3 - 1 = N(q - 1)$. These are the $q - 1$ powers $1, g^N, g^{2N}, \dots$. The numbers of $F$ other than $0$ all satisfy $x^{q-1} = 1$, and there are $q - 1$ of them. So they are exactly the powers $g^k$ with $N \mid k$.

Two numbers $g^i$ and $g^j$ lie on one line through $0$ exactly if their quotient $g^{i-j}$ is in $F$.
:::

So the $N$ lines through $0$ sit round a table with $N$ seats, and multiplying by $g$ moves each to the next seat. Now choose a plane $E$ through $0$. *Put a lamp at each line that lies in $E$.*

:::try lamps
Show that these are $q + 1$ lamps, and that they measure every distance from $1$ to $N - 1$ exactly once.
+++ A hint
Lamps at the seats $j$ and $j + s$: then $g^j$ and $g^{j+s}$ are in $E$. In which two planes does $g^j$ lie?
+++ Another hint
You need that $E$ and $g^{-s}E$ are different planes. If they were equal, multiplication by $h = g^s$ would map $E$ to itself. For which fields would $E$ then be a space?
+++ Ours
$E$ has $q^2 - 1$ elements other than $0$, and each line through $0$ has $q - 1$. So there are $q + 1$ lines in $E$.

Let $0 < s < N$. The pairs of lamps with the distance $s$ correspond to the lines of the $g^j$ with $g^j \in E$ and $g^{j+s} \in E$, that is, to the lines in the intersection of $E$ and $g^{-s}E$. Both are planes, since multiplication by $g^{-s}$ is a linear map that can be undone. If they are different, they meet in exactly one line, and there is exactly one pair.

Suppose that they are equal, and let $h = g^s$. Then $hE = E$. So with each $v$ also $hv, h^2v, \dots$ are in $E$. Let $v \ne 0$ be in $E$. The products of $v$ with all $c_0 + c_1h + c_2h^2 + \dots$, $c_i$ in $F$, are in $E$. These sums form a field $M$: products are again such sums, and $\frac1y$ is a power of $y$. $M$ contains $F$ and $h$, and $h$ is not in $F$ because $N$ does not divide $s$. So $K$ is a space over $M$, and $M$ one over $F$. If $M$ has the dimension $d$ over $F$, then $d$ divides $3$. As $d > 1$, $d = 3$ and $M = K$. But then $E$ contains $vK = K$. That is impossible for a plane.
:::

:::law A round ruler
Let $q$ be a power of a prime. On a round table with $q^2 + q + 1$ seats one can put $q + 1$ lamps such that each distance from $1$ to $q^2 + q$ occurs exactly once.
:::

James Singer published this in 1938. The library has it among the [difference sets](A:comb.designs.difference-sets). For $q = 2$, with $t^3 = t + 1$ and $g = t$, the plane of $1$ and $t$ contains $1 = g^0$, $t = g^1$ and $t + 1 = g^3$. So the lamps stand at $0$, $1$, $3$. One does not even have to know the world. We may choose the plane where the last coordinate is $0$, and for this coordinate a simple rule is enough.

:::try rule
Let $F$ be the remainders modulo $3$ and $g^3 = g + 2$. Show first that $x^3 - x - 2$ is irreducible and that $g$ visits all $26$ numbers other than $0$. Each number of $K$ is $c_0 + c_1g + c_2g^2$. Let $u_k$ be the coefficient $c_2$ of $g^k$. Find a rule that gives $u_{k+3}$ from the numbers before it. Then write down $u_0, \dots, u_{12}$ and put the lamps.
+++ A hint
For the first part calculate $g^9$ and then $g^{13}$. For the rule multiply $g^3 = g + 2$ by $g^k$ and look at the coefficient $c_2$.
+++ Ours
For $x = 0, 1, 2$ the value of $x^3 - x - 2$ is $-2 \ne 0$. So this polynomial of degree $3$ has no factor of degree $1$ and is irreducible. We have $g^9 = (g + 2)^3 = g^3 + 8 = g + 1$, so $g^{13} = g^9 g^3 g = (g + 1)(g + 2)g = g^3 - g = 2$. The order of $g$ divides $26$. It does not divide $13$, and it is not $2$, since $g$ is neither $1$ nor $-1$. So it is $26$.

$g^{k+3} = g^{k+1} + 2g^k$, and the coefficient $c_2$ of a sum is the sum of the coefficients. So $u_{k+3} = u_{k+1} + 2u_k$. The beginning is $0, 0, 1$, for the numbers $1$, $g$, $g^2$. So modulo $3$
$$0,\ 0,\ 1,\ 0,\ 1,\ 2,\ 1,\ 1,\ 2,\ 0,\ 1,\ 1,\ 1 .$$
The plane of $1$ and $g$ contains $g^k$ exactly if $u_k = 0$. So the lamps stand at $0$, $1$, $3$, $9$.
:::

Four lamps on thirteen seats, and all one needs is to add and to double. Because this $g$ visits all $26$ numbers, the sequence runs through every pattern of three remainders except $0, 0, 0$ before it repeats. For if $g^k = c_0 + c_1g + c_2g^2$, then $u_k, u_{k+1}, u_{k+2}$ are $c_2$, $c_1$, $c_0 + c_2$, and these determine $g^k$. [With such a sequence one can perform a card trick](R:dev.fld.power.longest-sequence.five-cards).

:::try shifts
Turn the lamps together by $1, 2, \dots, N - 1$ places. Call each of the $N$ positions a *line* and each seat a *point*. Show that two different points lie on exactly one line, and that two different lines have exactly one point in common.
+++ A hint
Two seats have a distance. Which pair of lamps has it?
+++ Ours
Let $D$ be the set of lamps, and let $x$ and $x + s$ be two seats, $0 < s < N$. They both lie on $D + a$ exactly if $x - a$ and $x - a + s$ are in $D$. There is exactly one pair of lamps $y, y + s$ with this distance. So $x - a = y$, and $a$ is determined.

A seat $x$ lies on $D + a$ and on $D + b$ exactly if $x - a$ and $x - b$ are lamps. Their distance is $a - b \ne 0$. There is exactly one pair of lamps with this distance, and so exactly one $x$.
:::

So a round ruler with at least three lamps is a plane geometry with finitely many points in which all lines meet, and it is so regular that one turn of the table shows all its lines. (It is a *projective plane*. For this one also needs four points of which no three are on a line: take two different lines, and on each of them two points that are not their common point.) For seven lamps one would need $43$ seats and a geometry with seven points on each line. [There is none](A:geo.projective.bruck-ryser). The proof uses that $6$ is no sum of two squares. It says nothing about eleven lamps, since $10 = 1 + 9$. *Must the number of lamps be one more than a power of a prime, as soon as there are three of them?* Nobody knows.

# Echoes
@ How does one hear two things at once?

The lamps measure one shift, round a circle. What if two things are shifted at the same time?

A ship sends twelve short tones into the water, one after the other, each of another height. The echo of a submarine comes back later, and the delay tells how far away it is. If the submarine comes nearer or goes away, all heights are shifted a little, by nearly the same amount if they are close together. This tells how fast the distance changes. The ship wants *both*. So it compares what it hears with copies of its own signal, shifted in time and in height, and asks which copy fits.

Draw the signal as twelve dots on a board, one in each column (time) and one in each row (height). The trouble comes from false copies. If the tones simply climb, one after the other, there is a shifted copy that nearly covers the original: shift all dots by one column and one row, and eleven of the twelve lie on dots of the original. If there is much noise in the sea, it can be hard to tell the two apart.

:::piece echo
:::

*Shift the copy.* How many dots can lie on dots, if the copy does not lie exactly on the original? Compare the ladder, the disorder and the third signal.

A good signal has *at most one* common dot with each shifted copy of itself. (One cannot ask for none: whatever two dots one takes, some shift brings the first onto the second.) The third signal on the board is of this kind. It is the walk modulo $13$: in column $i$ the dot stands at the height $2^i$.

:::try walkers
Let $p$ be a prime, and let $g$ be a number that visits all the others modulo $p$. For $i = 1, \dots, p - 1$ put a dot in column $i$ at the height $g^i$, a number from $1$ to $p - 1$. Show that a copy that is shifted by $a$ columns and $b$ rows, not both $0$, has at most one dot in common with the original.
+++ A hint
A common dot is a column $i$ for which the dot of column $i$, moved by $a$ and $b$, is the dot of column $i + a$. Write this as an equation modulo $p$.
+++ Ours
The dot of column $i$ goes to column $i + a$ and to the height $g^i + b$. If there is a dot there, then modulo $p$
$$g^{i+a} = g^i + b , \quad\text{so}\quad g^i\,(g^a - 1) = b .$$
Let first $a \ne 0$. The columns $i$ and $i + a$ lie between $1$ and $p - 1$. So $|a| < p - 1$, and $g^a \ne 1$. So $g^i$ is determined, and with it $i$, since the powers $g^1, \dots, g^{p-1}$ are different. If $a = 0$, then $b = 0$ modulo $p$. The heights also lie between $1$ and $p - 1$, so $|b| < p - 1$ and $b = 0$. This is not a shift.
:::

What was needed? A shift in time multiplies the heights by $g^a$, a shift in height adds $b$. Together they ask for a number with $g^i(g^a - 1) = b$, and for $0 < |a| < p - 1$ at most one column $i$ satisfies this. (For larger shifts no column is left on the board.) The ladder uses addition for both shifts. There the equation says $a = b$ and does not contain $i$ at all. So either no column fits, or every one that is still on the board after the shift.

Such patterns are called Costas arrays. John Costas wrote about them in 1965 for sonar, and in the same year Edgar Gilbert published patterns of this kind. The construction with one walker gives boards with $p - 1$ columns. With two walkers one gets other sizes.

:::try twowalkers
Let $g$ and $h$ be two numbers of a world with $q > 3$ numbers that both visit all the others. They may be equal. Put a dot in column $i$ and row $j$, both from $1$ to $q - 2$, if $g^i + h^j = 1$. Show that there is one dot in each column and in each row, and that the board and a copy shifted by $a$ columns and $b$ rows, not both $0$, have at most one common dot.
+++ A hint
Let a dot and its shifted copy be on the board. With $X = g^i$ and $Y = h^j$ you have two linear equations.
+++ Ours
For $i$ from $1$ to $q - 2$ the number $g^i$ is neither $0$ nor $1$. So $1 - g^i$ is neither $1$ nor $0$, and it is $h^j$ for exactly one $j$ from $1$ to $q - 2$. The same is true for the rows.

Let the shift be $a$ columns and $b$ rows, and $A = g^a$, $B = h^b$. A common dot gives
$$X + Y = 1 , \qquad AX + BY = 1 .$$
Subtract $A$ times the first equation from the second: $(B - A)Y = 1 - A$. If $A \ne B$, there is only one $Y$, and only one $X = 1 - Y$. So there is at most one common dot. If $A = B$, then $1 = A$. So $g^a = h^b = 1$. As $|a|$ and $|b|$ are smaller than $q - 1$, both are $0$, and nothing has been shifted.
:::

With $q = 9$ this gives a board with $7$ columns, with $q = 32$ one with $30$. Here also the worlds that are no clocks are put to work.

So one can now draw such a world. It is a circle on which a single number walks. Multiplication turns the circle, and addition is a list that says for each place except one where the number stands that is one more. On the circle the sums look like chance. But one rule ties them to the products, and one can divide. So an equation $ax = b$ with $a \ne 0$ has exactly one solution. *That is why two different lines of our plane meet exactly once, and why a signal made by one walker or by two meets a copy of itself that is really shifted at most once.*

:::found
- A circle and one list, and in them a whole world
- Four lamps on thirteen seats, from a rule that a child can follow
- A signal that agrees with each shifted copy in at most one tone
:::

:::answer 2
**What does a world with finitely many numbers look like?** Try to describe the world with $16$ numbers to somebody on the telephone, as shortly as you can.
:::

# Worlds in worlds
@ How do small worlds lie in a large one?

The numbers of Fibonacci are $0, 1, 1, 2, 3, 5, 8, 13, \dots$, each the sum of the two before it. Look at them modulo $7$:
$$0, 1, 1, 2, 3, 5, 1, 6, 0, 6, 6, 5, 4, 2, 6, 1, \text{ and again } 0, 1, \dots$$
They come back after $16$ steps. Modulo $11$ it takes only $10$ steps, although there are more pairs of remainders.

:::piece fib
:::

*Go through the primes.* The piece notes how long each way is. Compare it with the prime. Leave out $2$ and $5$, which are cases of their own. Of the others there are two kinds. What tells them apart?

With $7$, $13$, $17$ and $23$ the length is $16$, $28$, $36$, $48$. This is $2(p + 1)$. With $11$, $19$, $31$ and $41$ it is $10$, $18$, $30$, $40$, that is $p - 1$. For $29$ it is only $14$, half of $p - 1$, and for $47$ only $32$, a third of $2(p + 1)$. The two kinds are not so easy to read off from the numbers of Fibonacci themselves. But there is a formula for these with the golden ratio, that is, with $\sqrt5$. *Is there a $\sqrt5$ modulo $p$?*

If there is none, one makes one. Then one is in the world with $p^2$ numbers and has to know how the small world lies in it.

In a world where $p$ ones are $0$ we have seen that $(1 + x)^p = 1 + x^p$. In the same way
$$(x + y)^p = x^p + y^p , \qquad (xy)^p = x^py^p .$$
So taking the $p$th power is a map $\varphi$ of the world to itself that keeps sums and products. It is a **symmetry**. No number gets lost, for $x^p = 0$ only for $x = 0$, so different numbers have different images. The numbers with $\varphi(x) = x$ are the roots of $x^p - x$. There are at most $p$ of them, and the sums of ones are $p$ of them. *The symmetry leaves exactly the smallest world in its place.*

:::try golden
Let $p$ be a prime other than $2$ and $5$. Show that the numbers of Fibonacci modulo $p$ are back at $0, 1$ (perhaps not for the first time) after $p - 1$ steps if $5$ is a square modulo $p$, and after $2(p + 1)$ steps if not.
+++ A hint
Let $a$ and $b$ be the roots of $x^2 - x - 1$, in $\mathbb{F}_p$ or in the world with $p^2$ numbers. Show that $F_n = \frac{a^n - b^n}{a - b}$.
+++ Another hint
In the second case $\varphi$ maps roots of $x^2 - x - 1$ to roots. Where does $a$ go?
+++ Ours
As $(a - b)^2 = (a + b)^2 - 4ab = 1 + 4 = 5 \ne 0$, the roots are different. The sequence $\frac{a^n - b^n}{a - b}$ begins with $0, 1$, and each term is the sum of the two before it, since $a^{n+2} = a^{n+1} + a^n$ and the same is true for $b$. So it is the sequence of Fibonacci. It is back at $0, 1$ after $m$ steps if $a^m = b^m = 1$.

If $5$ is a square modulo $p$, then $a$ and $b = 1 - a$ are in $\mathbb{F}_p$, because $a = \frac{1 \pm \sqrt5}2$. They are not $0$. So $a^{p-1} = b^{p-1} = 1$.

If not, then $a$ is not in $\mathbb{F}_p$, for otherwise $a - b = 2a - 1$ would be a root of $5$ there. So $\varphi(a) \ne a$. But $\varphi$ keeps the equation $a^2 = a + 1$. So $\varphi(a)$ is the other root: $a^p = b$. So $a^{p+1} = ab = -1$, and $a^{2(p+1)} = 1$. The same holds for $b$.
:::

For which primes other than $2$ and $5$ is there a square root of $5$? By [the law of reciprocity](A:nt.reciprocity.reciprocity), $5$ is a square modulo $p$ exactly if $p$ is a square modulo $5$. So one sees it at the last digit: these are the primes that end in $1$ or $9$.

The numbers of Fibonacci do not know that they are walking in a world with $p^2$ numbers. But they feel its symmetry. How does this symmetry act on the circle of a larger world?

:::piece jumps
:::

*The circle shows the places: $k$ stands for $g^k$. Press one. Its number jumps to its $p$th power, from $g^k$ to $g^{pk}$, again and again, until it is back.* Which numbers are back after one jump, which after two? Change the world and watch which lengths occur.

Let the world have $p^n$ numbers. After $n$ jumps every number is back, for $x^{p^n} = x$. If $n > 1$, some are back sooner.

:::try gcd
Show: if a number is back after $n$ jumps and also after $d$ jumps, then it is back after $\gcd(n, d)$ jumps. Conclude that each number of the world with $p^n$ numbers returns for the first time after a divisor of $n$.
+++ A hint
Jumps can also be taken back.
+++ Ours
One can write $\gcd(n, d) = un + vd$ with whole numbers $u$ and $v$. Jumping $un + vd$ times, with jumps backwards for a negative number, leaves $x$ in its place. If $d$ is the first number of jumps after which $x$ is back, then $\gcd(n, d)$ is not smaller than $d$. So $d$ divides $n$.
:::

:::try inside
Let $d \ge 1$ divide $n$. Take all numbers that stand in their own place again after $d$ jumps, also $0$, and also those that have been back before, if they are back at the $d$th jump too. Show that they form a world with $p^d$ numbers, and that there is no other world with $p^d$ numbers in the large one.
+++ A hint
They satisfy $x^{p^d} = x$. Why is the set closed under addition?
+++ Another hint
To count them, use the walk. How many powers of $g$ satisfy $x^{p^d - 1} = 1$, if $p^d - 1$ divides $p^n - 1$?
+++ Ours
The $d$-fold jump keeps sums, products, negatives and inverses. So the numbers that it leaves in place can be added, subtracted, multiplied and divided without leaving the set.

Let $n = de$ and $Q = p^d$. Then $Q - 1$ divides $Q^e - 1 = p^n - 1$. Let $c$ be the quotient. The power $g^k$ satisfies $x^{Q-1} = 1$ exactly if $p^n - 1$ divides $k(Q - 1)$, that is, if $c$ divides $k$. These are $Q - 1$ numbers, and with $0$ they are $Q$.

In any world with $Q$ numbers $x^Q = x$ holds. So it consists of numbers that are back after $d$ jumps, and there are only $Q$ of these.
:::

:::law Worlds in worlds
The field with $p^n$ elements contains a field with $p^d$ elements exactly if $d$ divides $n$, and then exactly one.
:::

If $M$ is a world inside, the large one is a space over it, so $p^n$ is a power of its number of elements $p^d$. So the condition is necessary. $4 < 8$, but there is no world with four numbers in the one with eight. A world with $64$ numbers contains worlds with $2$, $4$ and $8$. The numbers of these three together are only $10$. The other $54$ need six jumps, and they form nine rings. Nine rings, and nine is also the number of irreducible polynomials of degree $6$ that the account has promised. *That is no accident.*

:::try rings
Let $x$ be back after $d$ jumps for the first time, $d \ge 1$. Show that $(z - x)(z - x^p) \cdots (z - x^{p^{d-1}})$ has its coefficients in $\mathbb{F}_p$ and is irreducible there.
+++ A hint
Let $\varphi$ act on the coefficients.
+++ Ours
The numbers $x, x^p, \dots, x^{p^{d-1}}$ are different. For if two of them were equal, one could take back jumps, and $x$ would be back after fewer than $d$.

Applied to all coefficients, $\varphi$ turns the product into the one with $x^p, x^{p^2}, \dots, x^{p^d} = x$. These are the same factors in another order. So $\varphi$ leaves each coefficient in its place, and the coefficients are in $\mathbb{F}_p$.

Let $f$ be a factor with coefficients in $\mathbb{F}_p$ that is not constant. It has one of the numbers of the ring as a root. If $f(y) = 0$, then $f(y^p) = \varphi(f(y)) = 0$. So all numbers of the ring are roots of $f$, and $f$ has the degree $d$.
:::

Conversely, let $f$ be irreducible over $\mathbb{F}_p$ with leading coefficient $1$ and of a degree $d$ that divides $n$. As for the worlds with the same number of numbers, $f$ divides $x^{p^d} - x$. All roots of this are in our world. So $f$ has a root there, and its ring gives a polynomial that divides $f$, that is, $f$ itself. So the rings correspond to the irreducible polynomials over $\mathbb{F}_p$ with leading coefficient $1$ whose degree divides $n$. The polynomial $x$ belongs to the number $0$, which is a ring by itself. *The sieve and the circle count the same things.* [The same rings are necklaces](R:dev.fld.power.digits.beads-on-a-ring): write the place $k$ with $n$ digits in base $p$, but $p^n - 1$ for the place $0$, and write $n$ zeros for the number $0$. Then the jump moves the digits round by one.

# What a finite world cannot do
@ Which habits of the ordinary numbers does one lose?

*There is no "larger" that goes together with addition.* Among the fractions a sum of squares is $0$ only if all of them are $0$. That is why one can speak of positive numbers. In a finite world there is nothing of the kind. Suppose that one could add the same number on both sides of $x < y$. If $0 < 1$, then $0 < 1 < 1 + 1 < \dots$, and after $p$ steps the sum is $0$ again. If $1 < 0$, one falls instead of climbing. Sums of squares already show it.

:::try twosquares
Let a world have an odd number $q$ of numbers. Show that there are $a$ and $b$ in it with $a^2 + b^2 = -1$.
+++ A hint
How many squares are there? How many numbers have the form $-1 - b^2$?
+++ Ours
Only $x$ and $-x$ have the same square, and they are different for $x \ne 0$. So there are $\frac{q-1}2$ squares other than $0$, and with $0$ there are $\frac{q+1}2$. There are just as many numbers $-1 - b^2$. Together these are $q + 1$ numbers, more than there are. So the two sets have a number in common: $a^2 = -1 - b^2$.
:::

*The order of the factors cannot be made to matter.* Beyond the complex numbers come the quaternions $x + yi + zj + wk$ with real $x, y, z, w$ and $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$. One can divide by each of them except $0$, for the product with $x - yi - zj - wk$ is $x^2 + y^2 + z^2 + w^2 > 0$. But $ij \ne ji$. Can one take $x, y, z, w$ from a finite world?

:::try quaternions
Show that there are quaternions over a world with an odd number of numbers that are not $0$ and by which one cannot divide.
+++ A hint
Multiply $1 + ai + bj$ by $1 - ai - bj$.
+++ Ours
In the product the terms with $i$ and with $j$ cancel. The terms with $ij$ and $ji$ are $-ab\,ij - ab\,ji = 0$. What is left is $1 - a^2i^2 - b^2j^2 = 1 + a^2 + b^2$. For the $a$ and $b$ that we have just found this is $0$. So $1 + ai + bj$ times a number other than $0$ is $0$, and one cannot divide by it.
:::

With a power of $2$ it is no better. Then $-1 = 1$, so $ij = ji$, and $(1 + i)^2 = 1 + i^2 = 0$.

This is no special misfortune of the quaternions. Joseph Wedderburn published the general theorem in 1905: *if a finite set of numbers has all the rules except perhaps $xy = yx$, and also $(y + z)x = yx + zx$, then it has $xy = yx$ too* ([with a proof](A:ring.witt.wedderburn)). So as long as all the other rules hold, $(xy)z = x(yz)$ and both rules for $y + z$ among them, a finite system cannot make the order of the factors matter.

*A formula is more than its values.* Over the real numbers two polynomials with the same values are the same polynomial. Here $x^q - x$ has the value $0$ everywhere and is not the polynomial $0$. In return every function has a formula.

:::try everyfunction
Show that every map from a field with $q$ elements to itself is given by a polynomial of degree at most $q - 1$, and by only one.
+++ A hint
What are the values of $1 - (x - c)^{q-1}$?
+++ Ours
The polynomial $e_c = 1 - (x - c)^{q-1}$ has the value $1$ at $c$ and $0$ at all other places, since $y^{q-1} = 1$ for $y \ne 0$. For any map $u$ the sum of all $u(c)\,e_c$ has the values of $u$, and its degree is at most $q - 1$.

If two such polynomials have the same values, their difference has $q$ roots and a degree below $q$. So it is the polynomial $0$.
:::

In an infinite field this is false: a polynomial that is $0$ everywhere except at one place would have infinitely many roots. *A map that no polynomial describes needs infinitely many numbers.*

*No finite world is complete.* Take the product of all $x - c$ and add $1$. This polynomial has the value $1$ everywhere. So in each finite world there is an equation without a solution. One can always go on to a larger one, and the largest does not exist.

*Nearly the same is not the same.* What if one also gives up the rule $(y + z)x = yx + zx$? There are [finite systems](A:grp.permutation-groups.near-field) in which one can add, subtract, multiply and divide, but $x(y + z) = xy + xz$ holds only in this order, and $(y + z)x = yx + zx$ does not. One of them has $9$ numbers. And with $9$ points on each line there are [planes that no field describes](R:dev.geo.affine.coordinates.nine-players).

## Your own worlds

Here nobody says which world to use.

:::try straight
**A straight ruler.** A ruler of length $L$ shall have $k$ marks at whole numbers from $0$ to $L$, two of them at the ends, such that all distances between two marks are different. Not every distance has to occur. Get from the round tables such rulers with $4$, $5$ and $6$ marks and lengths of at most $7$, $11$ and $18$. The lamps can stand at $0, 1, 3, 9$ (of $13$), at $0, 1, 4, 14, 16$ (of $21$) and at $5, 6, 8, 13, 17, 23$ (of $31$).
+++ A hint
Cut the table open somewhere.
+++ Another hint
Where would you cut to lose as much as possible?
+++ Ours
Cut the round ruler in the largest gap between two neighbouring lamps, and throw the gap away. The distances on the straight piece are distances of the table as well, all of them clockwise. So they are different.

For $13$ the gaps are $1, 2, 6, 4$. Without the $6$ the length is $7$: the marks are $0, 4, 5, 7$. For $21$ the gaps are $1, 3, 10, 2, 5$. Without the $10$ the length is $11$: the marks are $0, 2, 7, 8, 11$. For $31$ the gaps are $1, 2, 5, 4, 6, 13$. Without the $13$ the length is $18$: the marks are $0, 1, 3, 8, 12, 18$.

With four marks one can do it in length $6$, with $0, 1, 4, 6$. With five marks $11$ is the best possible, and with six it is $17$. These are results of a search.
:::

:::try seventh
**Seven equal parts.** The polynomial $1 + x + x^2 + \dots + x^6$ is irreducible over $\mathbb{Q}$. Into how many factors does it fall modulo $2$, modulo $3$, modulo $13$ and modulo $29$, and of which degrees? For which primes $p \ne 7$ does it stay irreducible modulo $p$?
+++ A hint
Its roots are the $x \ne 1$ with $x^7 = 1$. In which worlds are there such numbers?
+++ Another hint
Such an $x$ goes to $x^p$ in a jump. When is it back?
+++ Ours
Modulo $p \ne 7$ the number $1$ is no root, since $7 \ne 0$. So the roots are the numbers $x$ of order $7$ in some world with $p^n$ numbers. There are six of them as soon as $7$ divides $p^n - 1$, namely the powers of one of them other than $1$.

The jump takes $x$ to $x^p$. It is back after $d$ jumps if $p^d$ leaves the remainder $1$ modulo $7$. So all six numbers lie in rings of the same length $d$, where $d$ is the smallest number $\ge 1$ with $7 \mid p^d - 1$. Each ring gives an irreducible factor of degree $d$. So there are $\frac6d$ factors of degree $d$.

Modulo $2$: $2^3 = 8$, so $d = 3$, and there are two factors of degree $3$: $x^3 + x + 1$ and $x^3 + x^2 + 1$. Modulo $3$: the powers of $3$ modulo $7$ are $3, 2, 6, 4, 5, 1$, so $d = 6$, and it stays irreducible. (This also shows that it is irreducible over $\mathbb{Q}$. By [a lemma of Gauss](A:ring.content.criterion) a factorisation over $\mathbb{Q}$ would give one with integer coefficients and leading coefficients $1$, and modulo $3$ the factors would keep their degrees.) Modulo $13$: $13 = -1$ modulo $7$, so $d = 2$, and there are three factors of degree $2$. Modulo $29$: $29 = 1$ modulo $7$, so $d = 1$, and there are six factors of degree $1$.

It stays irreducible exactly if $d = 6$, that is, if $p$ visits all of $1, \dots, 6$ modulo $7$. These are the primes with the remainders $3$ and $5$ modulo $7$.
:::

:::try halves
**The equation that school forgot.** In a world with $q = 2^n$ numbers one cannot complete the square, since $2 = 0$. Show that $x^2 + x = c$ has a solution exactly if
$$c + c^2 + c^4 + \dots + c^{2^{n-1}} = 0 ,$$
and that this is the case for exactly half of all $c$.
+++ A hint
Call the sum on the left $T(c)$. What is $T(x^2 + x)$?
+++ Another hint
Count twice: how many values has $x^2 + x$, and how many roots can $T$ have?
+++ Ours
Squaring keeps sums, so $T(c + c') = T(c) + T(c')$. We have $T(x^2) = x^2 + x^4 + \dots + x^{2^n}$, and $x^{2^n} = x$. So $T(x^2) = T(x)$ and $T(x^2 + x) = T(x) + T(x) = 0$.

The numbers $x$ and $x + 1$ have the same value $x^2 + x$, and no third number has it, for the equation has degree $2$. So $x^2 + x$ takes exactly $\frac q2$ values. All of them are roots of $T$. But $T$ is a polynomial of degree $2^{n-1} = \frac q2$, so it has no more roots. So the roots of $T$ are exactly the values of $x^2 + x$, and they are half of all numbers.
:::

:::try allproduct
**All at once.** What is the product of all numbers other than $0$ in a world with $q$ numbers? And for which $k \ge 1$ is the sum of all $k$th powers not $0$?
+++ A hint
For the product: which numbers are their own partners? For the sum: multiply all numbers by the same $g$.
+++ Ours
Pair each number with its inverse. Alone remain only the numbers with $x^2 = 1$, that is, $1$ and $-1$. So the product is $1 \cdot (-1) = -1$ if $q$ is odd. If $q$ is a power of $2$, only $1$ remains, and the product is $1$, which is the same as $-1$. So it is always $-1$.

Let $S_k$ be the sum of all $x^k$, and let $g$ visit all numbers other than $0$. If $x$ runs through all numbers, so does $gx$. So $S_k = g^kS_k$, that is, $(g^k - 1)S_k = 0$. If $q - 1$ does not divide $k$, then $g^k \ne 1$, and $S_k = 0$. If $q - 1$ divides $k$, then $x^k = 1$ for all $x \ne 0$. So $S_k$ is the sum of $q - 1$ ones, and this is $-1$, since $q$ ones are $0$.
:::

## Still open

For which $k \ge 3$ can $k$ lamps measure every distance on a round table with $k^2 - k + 1$ seats exactly once? All known tables have $k - 1$ equal to a power of a prime. No others exist for $k - 1$ up to twenty thousand million, as [Daniel Gordon found out](https://arxiv.org/abs/2007.07292) with a computer in 2020. In general nobody has a proof.

Is there a signal with $32$ tones whose shifted copies have at most one dot in common with it? The walks give boards of many sizes, but none of $32$ or $33$. Whether there is one at all [is not known](https://arxiv.org/abs/1102.5727).

:::answer 3
**What does a world with finitely many numbers look like?** Say how many there are, how one can draw one, what turns it in itself, and what it cannot do.
:::

:::ours
**Our answer.** The number of its numbers is a power $q = p^n$ of a prime, and each power occurs once. All worlds with $q$ numbers are the same. In each of them the numbers are all the solutions of the single equation $x^q = x$, so the polynomial from which one of them is made has a root in every other.

Without $0$ it is a circle. One number walks round it and visits all the others, and multiplying is turning. Addition cannot be seen on this circle. One needs a list that says for each place except one where the number stands that is one more. Then each sum of two numbers other than $0$ is a triangle from this list, turned. Because one can divide, $ax = b$ with $a \ne 0$ has exactly one solution. This makes rulers that measure each distance once, and signals that agree with a shifted copy in at most one tone.

The numbers on the circle can also change places without disturbing any calculation: $x \mapsto x^p$ keeps sums and products. After $n$ jumps everything is back. For each positive divisor $d$ of $n$ the numbers that are back after $d$ jumps, with $0$ among them, are the only world with $p^d$ numbers inside. It is smaller if $d < n$. The rings are the irreducible polynomials over the remainders modulo $p$ with leading coefficient $1$ whose degree divides $n$.

There is no larger and smaller in such a world that goes together with addition, there is always an equation without a solution, and one cannot make the order of the factors matter. But each map is a polynomial. And still nobody knows whether round tables have to obey the primes as well.
:::
