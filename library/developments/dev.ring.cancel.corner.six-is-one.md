---
id: dev.ring.cancel.corner.six-is-one
title: Can a part of a ring have a one of its own?
status: draft
commission: the reading "how-subring-identity-recognised" of the inquiry "first-rings" in docs/proposals/levels/designs/first-rings.yaml (issue 1597)
mathematics: dev.ring.cancel.corner.six-is-one/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Multiply an even number by $6$ and look at the last digit.

$$\begin{aligned} 6 \cdot 2 &= 12 , & 6 \cdot 4 &= 24 , \\ 6 \cdot 6 &= 36 , & 6 \cdot 8 &= 48 . \end{aligned}$$

The last digit is the one we started with, and $6 \cdot 0 = 0$. Also $6 \cdot 138 = 828$ ends in $8$, since the last digit of a product depends only on the last digits of the factors. So among the last digits $0, 2, 4, 6, 8$ the $6$ does what the $1$ does among all numbers.

Now write numbers [in base eight][^eight], with the digits $0$ to $7$, and look again at even numbers. Is there an even number such that multiplying by it changes no last digit of an even number? Try $0$, $2$, $4$ and $6$, and compute with remainders on division by $8$.

[^eight]: For the numbers $0, 1, 2, \dots$ the last digit is then the remainder on division by $8$, just as our last digit is the remainder on division by $10$.

:::write guess line
What do you find in base eight? And what may be the difference between $8$ and $10$? One line.
:::

## Six is not one

The last digits form a [ring][^ring], the clock $\mathbb{Z}/10$ with ten hours: one adds and multiplies and keeps the remainder on division by $10$. The even ones are a part of it.

[^ring]: One can add and subtract with the usual laws and multiply, with $(xy)z = x(yz)$, $x(y + z) = xy + xz$ and $(x + y)z = xz + yz$. There is a $1$ with $1x = x = x1$. The product need not be commutative. [What a ring is](/read/dev.mod.first.action.what-a-ring-does).

On this page a *part* of a ring $R$ means a subset that contains $0$ and with $x$ and $y$ also $x + y$, $-x$ and $xy$. A part need not contain the $1$ of $R$. If it does, it is called a [*subring*][^books].

[^books]: Books do not agree here. For some of them every part in our sense is a subring.

:::atom ring.maps.subring-test | How to recognise a subring
Let $S$ be a subset of a ring $R$. Then $S$ is a subring with the same $1$ if and only if $1$ is in $S$, and with $x$ and $y$ also $x - y$ and $xy$ are in $S$.
:::

Differences are enough, since $0 = 1 - 1$ and $-y = 0 - y$ and $x + y = x - (-y)$. Conversely $x - y = x + (-y)$.

An element $e$ of a part $S$ is called *the one* of $S$ if $es = s = se$ for all $s$ in $S$. There is at most one, since two of them satisfy $e = ef = f$. The even digits are not a subring. Still they have a one of their own, namely $6$: for even $x$ the number $6x - x = 5x$ is divisible by $10$. But here is a proof that this is impossible. If $e$ is the one of a part, then $e \cdot e = e$, and also $e \cdot 1 = e$. So $e \cdot e = e \cdot 1$, and hence $e = 1$.

:::pause
What is wrong with the proof? Look at $e = 6$ on the clock with ten hours.
+++
The last step cancels $e$. One may do so for all elements of the ring if $ex = 0$ only for $x = 0$. But $6 \cdot 5 = 30$ is $0$ on this clock. So from $6 \cdot 6 = 6 \cdot 1$ it does not follow that $6 = 1$.
:::

The first half of the proof is right. The one of a part satisfies $e^2 = e$. Such an element is called [*idempotent*][^idem].

[^idem]: If $2$ has an inverse in the ring, the idempotents are the elements $\tfrac12(1 + x)$ with $x^2 = 1$: [How many numbers have the square one?](/read/dev.ring.cancel.square-roots.more-than-two)

## The largest part

Let us go the other way. Let $e^2 = e$ in a ring $R$, commutative or not. Is $e$ the one of some part?

For which elements does it work as a one? For the $s$ with $es = s = se$. For example, for every element of the form $s = ere$, because $e(ere) = ere = (ere)e$. And there are no others: if $es = s = se$, then $s = ese$. So this set can be written as $eRe$. It contains $0 = e0e$ and $e = eee$. It is closed under sums, negatives and products, for example $(ere)(ese) = e(rese)e$. And the laws of a ring hold in it, because they hold in $R$.

:::atom ring.cancel.corner | The parts that have a one of their own
Let $R$ be a ring, commutative or not.

(a) If $e^2 = e$, then $eRe = \{ere : r \in R\} = \{s \in R : es = s = se\}$ is closed under sums, negatives and products, and it is a ring with the one $e$.

(b) Let $S$ be a part of $R$ that contains an element $e$ such that $es = s = se$ for all $s$ in $S$. Then $e^2 = e$, and $S$ lies in $eRe$.

(c) If $R$ is an integral domain (commutative, with $1 \ne 0$ and without zero divisors), then in (b) either $S = \{0\}$ or $e = 1$.
:::

The last claim is the wrong proof from above, repaired. If there are no zero divisors, $e(e - 1) = 0$ gives $e = 0$ or $e = 1$. If $e = 0$, then every $s = es$ in $S$ is $0$.

Where does the name come from that some give to $eRe$? They call it a *corner*. Take the real matrices with four rows and columns, and let $e$ have the entries $1, 1, 0, 0$ on the diagonal and $0$ elsewhere. Then $er$ keeps the first two rows of $r$ and replaces the others by zeros, and $re$ does the same with the columns. [What is left of $r$ in $ere$ is a corner][^corner]. These matrices are multiplied as if there were only the corner, because the zeros outside contribute nothing to a product of two of them. They form a copy of the ring of matrices with two rows and columns.

[^corner]: ![corner]
  In a matrix of the corner any numbers may stand at the coloured places. The picture shows the one of the corner.

Another example is the ring of all functions from a set $X$ to the real numbers. Here $e^2 = e$ means that $e(x)$ is $0$ or $1$ for each $x$. So $e$ marks the subset $Y$ on which it is $1$. Multiplying by $e$ keeps the values on $Y$ and replaces the others by $0$. So $eRe$ consists of all functions that are $0$ outside $Y$.

And if [$ab = 1$ and $ba \ne 1$][^shift], then $e = 1 - ba$ is an idempotent. For $(ba)(ba) = b(ab)a = ba$, so $e^2 = 1 - 2ba + ba = e$. Also $ae = a - (ab)a = 0$ and $eb = b - b(ab) = 0$. So $as = 0$ and $sb = 0$ for all $s$ in $eRe$.

[^shift]: Take the linear maps from the polynomials with real coefficients to themselves, where $ab$ means first $b$ and then $a$. Let $a$ differentiate and let $b$ integrate from $0$. Then $e$ sends $f$ to the constant $f(0)$. [More about such pairs](/read/dev.ring.cancel.one-shift.the-lost-constant).

### Back to the digits

On the clock with $n$ hours let $S$ be the multiples of a positive divisor $d$ of $n$. As $d$ divides $n$, taking remainders does not lead out of the multiples of $d$, and so $S$ is a part. When does it have a one?

:::pause
Let $e = dk$ be a multiple of $d$. Write $n = dc$. For which $k$ is $e \cdot d = d$ on the clock? Why is this enough?
+++
$dk \cdot d - d = d(dk - 1)$ is divisible by $n = dc$ if and only if $dk - 1$ is divisible by $c$. If $e \cdot d = d$, then $e \cdot dl = dl$ for every other multiple of $d$, and the order of the factors does not matter here.
:::

So we need a $k$ with $dk = 1$ on the clock with $c$ hours. [There is one if and only if $d$ and $c$ have no common divisor greater than $1$][^inv].

[^inv]: [What can one still do when only remainders are kept?](/read/dev.nt.division.linear-congruence.what-remainders-keep)

:::atom ring.cancel.multiples | When do the multiples of a number have a one?
Let $n \ge 1$ and let $d \ge 1$ be a divisor of $n$. The multiples of $d$ on the clock $\mathbb{Z}/n$ have a one $e$ if and only if $\gcd(d, \tfrac nd) = 1$. In this case $e$ is the only hour such that $e$ is divisible by $d$ and $e - 1$ is divisible by $\tfrac nd$.
:::

For ten and two, $\gcd(2, 5) = 1$, and $6$ is even and leaves $1$ on division by $5$. For eight and two, $\gcd(2, 4) = 2$. There is no such number, since an even number does not leave $1$ on division by $4$.

:::recall guess
You wrote what may be the difference between $8$ and $10$. Compare.
:::

::drills ones

::live ring-cancel/own-one

## Testing a candidate

Some parts have no one at all. For the even remainders modulo $8$ this could be seen by trying. Here is a part where there is another reason.

Take the real sequences $x_1, x_2, x_3, \dots$, added and multiplied place by place, and among them those with limit $0$. The sequence $0, 0, 0, \dots$ is one of them, and sums, negatives and products of such sequences have the limit $0$ again. So this is a part. The sequence $1, 1, 1, \dots$ is not among them. But perhaps another sequence does its work, as $6$ did?

:::pause
Let $s$ be a sequence with $sx = x$ for all sequences $x$ with limit $0$. Which sequences $x$ would you try, in order to find out what $s$ is?
+++
Take the sequence that is $1$ at the place $n$ and $0$ everywhere else. It has the limit $0$. At the place $n$ the equation $sx = x$ says $s_n = 1$. This works for each $n$. So $s$ is $1, 1, 1, \dots$, and this does not have the limit $0$.
:::

:::atom ring.seq.fades-identity | Null sequences have no one
The real sequences with limit $0$, with sums and products place by place, do not contain the sequence $1, 1, 1, \dots$, and they have no one of their own.
:::

It is not that ones are lacking altogether. [The sequence $1, 0, 0, \dots$ is a one for all sequences that are $0$ from the second place on, and $1, 1, 0, 0, \dots$ for more of them, and so on][^stairs]. Each of these is a one for a larger part than the previous sequence. Now take finitely many sequences that are $0$ from some place on. If we go far enough, one of the sequences $1, \dots, 1, 0, 0, \dots$ leaves all of them as they are. But no sequence that is $0$ from some place on does this for all such sequences. By the test above it would have to be $1, 1, 1, \dots$ Among all sequences with limit $0$ it is worse. Even the single sequence $1, \tfrac12, \tfrac13, \dots$ is left as it is only by $1, 1, 1, \dots$, since none of its terms is $0$.

[^stairs]: ![stairs]
  Each row is a sequence. Filled is $1$, and empty is $0$.

The sequences with limit $0$ have no one, but we can take $1, 1, 1, \dots$ from outside and add it, together with its real multiples. What we get are the sums of a constant sequence and a sequence with limit $0$. These are the convergent sequences. The first problem below does something similar with the whole multiples of a new $1$, also if no larger ring is given from which one could take it.

::drills without

:::write whole-proof proof | A one of its own, with nothing in front of you
Let $e$ be an element of a ring $R$, not necessarily commutative, with $e^2 = e$. Prove that $S = \{s \in R : es = s = se\}$ is a ring with the one $e$, that $S = eRe$, and that $S$ contains every part of $R$ of which $e$ is the one. For $R = \mathbb{Z}/10$ and $e = 5$, which hours are in $S$?
+++ hint
For $S = eRe$ show that each set lies in the other.
+++
Let $es = s = se$ and $et = t = te$. Then $e(s - t) = s - t = (s - t)e$, and $e(st) = (es)t = st = s(te) = (st)e$. So $S$ contains differences and products. It contains $e$, because $ee = e$, and so it contains $0$ and is closed under negatives and sums. The laws for sums, the associative law of the product and the distributive laws hold in $S$, because they hold in $R$. By definition of $S$ the element $e$ is a one for $S$.

If $s$ is in $S$, then $s = es = ese$ is in $eRe$. Conversely $e(ere) = e^2re = ere$ and in the same way $(ere)e = ere$. So $eRe$ lies in $S$.

If $e$ is the one of a part $T$, then $et = t = te$ for all $t$ in $T$. This says that $T$ lies in $S$.

For $e = 5$ on the clock with ten hours $5r5 = 25r = 5r$. This is $0$ for even $r$ and $5$ for odd $r$. So $S$ consists of $0$ and $5$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A part of a ring may have a one that is not the one of the ring. In an integral domain this happens only for the part $\{0\}$.
- For each $e$ with $e^2 = e$ there is a largest part of which $e$ is the one, $eRe$. Every other part with this one $e$ lies in it.
- Suppose that something works for all elements. Then test it on the simplest ones. They may determine it completely.
- For any finite number of elements of a part there may be an element of the part that leaves all of them as they are, and still none that does so for the whole part.
:::

## Problems

::problem x.ring.cancel.adjoin-one

:::write only-on-the-right proof | Ones on the right only
Take the real $2 \times 2$ matrices whose two columns are equal. Show that they are a part of the ring of all real $2 \times 2$ matrices. Find all matrices $E$ in this part with $XE = X$ for all $X$ in the part. Is there a matrix $E$ in this part with $EX = X$ for all $X$ in it?
+++ hint
Write $D(a, b)$ for the matrix with the rows $a, a$ and $b, b$, and find a formula for the product of two of them.
+++
Let $D(a, b)$ be the matrix with the rows $a, a$ and $b, b$. So the matrices of the part are the $D(a, b)$. Then $D(a, b) + D(c, d) = D(a + c, b + d)$, and multiplying gives $D(a, b)D(x, y) = D(a(x + y), b(x + y))$. So sums, negatives and products stay in the part, and it contains $0$.

We have $D(a, b)D(x, y) = D(a, b)$ for all $a$ and $b$ if and only if $x + y = 1$, as one sees with $a = 1$. So the ones on the right are the matrices $D(t, 1 - t)$, one for each real number $t$, for example $D(1, 0)$ and $D(0, 1)$.

If $E$ were a one on the left, and $F$ is any one on the right, then $EF = F$ and $EF = E$, so $E = F$. This would hold for every one on the right. But there is more than one. So there is no one on the left.
:::

:::write cut-an-interval proof | What a one says about a space
Let $C(X)$ be the ring of all continuous functions from $X$ to the real numbers, where $X$ is a set of real numbers. Sums and products are taken value by value. Which parts of $C(X)$ have a one, if $X$ is the interval from $0$ to $1$ with both ends? What changes if $X$ consists of the numbers from $0$ to $1$ and those from $2$ to $3$, again with all ends?
+++ hint
Which values can $e$ have if $e^2 = e$? And a continuous function on an interval takes every value between two of its values.
+++
If $e^2 = e$, then each value of $e$ is $0$ or $1$. If $X$ is the interval from $0$ to $1$, then a continuous function that has the values $0$ and $1$ has also the value $\tfrac12$. So $e$ is constant, and $e = 0$ or $e = 1$. A part with the one $e = 0$ is $\{0\}$. So the parts with a one are $\{0\}$ and those that contain the constant function $1$. This is so although the ring has many zero divisors. For $0 < t < 1$ neither of the functions $\max(0, t - x)$ and $\max(0, x - t)$ is the zero function, but their product is.

If $X$ consists of the two intervals, let $e$ be $1$ on the first and $0$ on the second. This function is continuous on $X$, because there is a gap between the intervals, and $e^2 = e$. It is the one of the part of all functions in $C(X)$ that are $0$ on the second interval. As before, an idempotent is constant on each of the two intervals, with the value $0$ or $1$. All four choices occur, and they give $0$, $1$, $e$ and $1 - e$. A part has a one if and only if one of these four, say $u$, lies in it and every function of the part is $0$ wherever $u$ is $0$. Then $u$ is its one. So in these two examples the idempotents of the ring show whether $X$ is in one piece.
:::
