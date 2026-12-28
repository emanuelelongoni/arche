---
title: Cutting squares
question: What does a rectangle know about its two sides?
subject: Numbers
treatise: first-numbers
needs: >-
  You need nothing but whole numbers and fractions, except in two places. In "No other way" there are [independent lengths](R:dev.lin.bases.basis.one-name), and in "Thirteen" somebody must find $n$, for which [one uses Wilson's theorem](R:dev.nt.whole.gaussian-table.when-i-is-admitted).
---

Take a rectangle. Cut off a square at one end, as large as possible. From what is left cut off a square again, as large as possible, and go on until nothing is left.

A sheet of A4 paper is $297$ millimetres by $210$. It gives one large square, then two, two, two, two, and at last two very small ones.

*Drag the corner of the sheet.* Some rectangles are finished after two cuts, and others next to them take very long.

[[sheet|The sheet again]] [[any|Any rectangle]]

Nothing is chosen here but the end, and that makes no difference to what is left. And yet this one act finds common divisors, protects the prime numbers, gives a name to every ratio, tells why $\frac{355}{113}$ is so close to $\pi$, and writes $97$ as a sum of two squares. How can it know so much?

## The last square
@ What have two numbers in common?

Now the sides are $1071$ and $462$. There are $2$ squares, then $3$, then $7$, and the last ones have the side $21$.

If the sides are whole numbers, so is everything that is cut off and everything that is left. It becomes smaller with every cut, so the cutting ends.

[[#grid]]Go back from the end. The smallest squares have the side $21$. The next larger ones are as long as $7$ of them. The next are as long as $3$ of these and one of the smallest. In this way every square, and in the end the whole rectangle, *is covered by a grid of the last square*. So $21$ divides both sides.

No larger number does. If $t$ divides both sides, it divides what is left after a cut, for that is a difference of multiples of $t$. So it divides everything down to the last square, and it divides $21$.

**The side of the last square is the greatest common divisor.** Nobody had to look for divisors of $1071$.

And there is a second gain. What is left is always one length minus some times another. So each length on the way is a combination of the two sides:
$$\begin{aligned}147&=1071-2\cdot462,\\21&=462-3\cdot147=7\cdot462-3\cdot1071 .\end{aligned}$$
So whatever the whole numbers $a,b\geq1$ are, there are whole numbers $x,y$, perhaps negative, with
$$ax+by=\gcd(a,b).$$ {gcd}
That is all we need for the next question.

## The same blocks
@ Why can a number not be factored in two ways?

Imagine that somebody knows only the numbers $1,5,9,13,\dots$, which leave $1$ on division by $4$. They can multiply, and they stay among their numbers. For them $9$, $21$ and $49$ cannot be split. And so they find
$$21\cdot21=441=9\cdot49 ,$$
one number and two ways to split it.

[[#blocks]]We see what they do not see. The square of $21$ by $21$ consists of blocks of $7$ by $3$, and *the same blocks* make the rectangle of $49$ by $9$. The numbers $3$ and $7$ are missing in their world.

How do we know that nothing is missing in ours? Because we can cut squares.

*If a prime number $p$ divides a product $ab$, it divides $a$ or $b$.*

[[#one]]*Proof.* Suppose it does not divide $a$. We may take $a$ and $b$ positive. Cut squares from the rectangle of $p$ by $a$. The last square divides $p$, so its side is $1$ or $p$. It divides $a$ too, so it is not $p$. So it is $1$, and there are whole numbers with $px+ay=1$. Multiply by $b$:
$$p\,(xb)+(ab)\,y=b .$$
Both terms on the left are multiples of $p$, and so $b$ is one.

In the small world $9$ divides $21\cdot21$ and does not divide $21$. In ours, let a number be written as a product of primes in two ways. The first prime of one side divides the other side, so it divides one of the primes there, and so it is that prime. Cancel both and go on. In the end nothing is left on either side. **There is only one way**, up to the order. {one}

## A name for a shape
@ What if it never ends?

Forget how long the sides are, and keep only how many squares there were: $2,3,7$. Can one find the rectangle again?

Its size is lost, but not its shape. $7$ squares in a row have the ratio $7$. Put $3$ larger squares beside them, and it is $3+\frac17=\frac{22}7$. Put $2$ still larger ones beside that, and it is
$$2+\cfrac1{3+\cfrac17}=\frac{51}{22}=\frac{1071}{462}.$$
We call the list $2,3,7$ the *name* of the shape and its members *digits*. A fraction above $1$ has only one other name. In it the last square is counted separately: $2,3,6,1$. [Why there are no more](R:dev.nt.digits.euclid.what-euclid-writes-down) is quickly seen.

[[#endless]]Now take a side of $\sqrt2$ and one of $1$. Cut off one square. What is left has the sides $1$ and $\sqrt2-1$, so its ratio is
$$\frac1{\sqrt2-1}=\sqrt2+1 .$$
Cut off two squares. The sides of the rest are $\sqrt2-1$ and $1-2(\sqrt2-1)=(\sqrt2-1)^2$, and their ratio is $\sqrt2+1$ again. *It is the same strip, only smaller.* From it two squares are cut, and so on for ever.

**So $\sqrt2$ is not a fraction.** For a fraction, the cutting ends. The proof needs no prime numbers, and one can watch it.

Its name is $1,2,2,2,\dots$ without end, and the sheet of paper, $1,2,2,2,2,2$, begins like it. With a short side of $210$ millimetres, $297$ is the whole number that comes nearest to $210\sqrt2$. Every ratio that is not a fraction has such an endless name, and only one. And [every endless list of positive whole numbers is a name](R:dev.nt.approx.convergents.name-for-every-number).

## Throwing away the rest
@ Why is 355/113 so close to π?

A rectangle of $\pi$ by $1$. There are $3$ squares, and a strip remains. It holds $7$ squares, and a narrower strip remains. We go after it.

[[#seven]]This strip would hold $15$ squares, so it is very narrow beside the last ones. Forget it, and write no more digits. The name $3,7$ belongs to a rectangle too, a little different from ours, and we can build it as we did with $2,3,7$:
$$3+\frac17=\frac{22}7 .$$

[[#thousand]]Or go on: $15$ squares, then $1$. And now what remains is so narrow that it holds $292$. In the picture it is the line at the edge of the square. Forget it, and the name is $3,7,15,1$. This is $\frac{355}{113}$, and it differs from $\pi$ by less than $0.0000003$. {pi}

*The rule is: stop just before a large digit.* How much it helps can be said exactly. To put $a$ squares beside a rectangle with the sides $u,v$ makes $u,v$ into $au+v,\,u$. This is what the table
$$\begin{pmatrix}a&1\\1&0\end{pmatrix}$$
does. So several digits are a product of such tables, and
$$\begin{pmatrix}3&1\\1&0\end{pmatrix}\begin{pmatrix}7&1\\1&0\end{pmatrix}=\begin{pmatrix}22&3\\7&1\end{pmatrix}.$$
In the first column stands the fraction, and in the second the one with a digit less. Write $p,q$ and $p',q'$ for the two columns. Each factor has the determinant $-1$, and so
$$pq'-p'q=\pm1 .$$
Let $x$ be the exact ratio of the strip that remains. With nothing thrown away, the number is $\alpha=\frac{xp+p'}{xq+q'}$, and so
$$\left|\alpha-\frac pq\right|=\frac{|p'q-pq'|}{q\,(xq+q')}\le\frac1{x\,q^2}.$$ {error}
And $x$ is at least the next digit. For $\frac{355}{113}$ it is more than $292$. An arbitrary denominator $q$ promises an error of no more than $\frac1{2q}$, and here it is less than $\frac1{292\,q^2}$.

That the next digit is $292$ one sees by calculating. Nobody knows whether the digits in the name of $\pi$ stay below some bound.

## Thirteen
@ Which primes are sums of two squares?

A square leaves $0$ or $1$ on division by $4$. So a sum of two squares never leaves $3$, and the primes $3,7,11,19,\dots$ are out. What about $5,13,17,29,\dots$? The rectangle knows.

For $13$ look for a number $n$ below its half, such that $13$ divides $n^2+1$. It is $5$, for $26=2\cdot13$. Cut the rectangle of $13$ by $5$. There are $2$, $1$, $1$, $2$ squares. Read it backwards: *it is the same list*.

[[#middle]]Stop in the middle, after half of the digits. What is still there has the sides $3$ and $2$. And
$$3^2+2^2=13 .$$

[[prime|Another prime]]

It always works. *Let $p>2$ be a prime that leaves $1$ on division by $4$. Then there is an $n<\frac p2$ such that $p$ divides $n^2+1$. The name of $\frac pn$ that cutting gives is the same backwards, and the rectangle that is left at the middle has sides $x,y$ with $x^2+y^2=p$.* {middle}

*Proof.* That $p$ divides some $n^2+1$ [is an older theorem](R:dev.nt.whole.gaussian-table.when-i-is-admitted). For $n$ one may take its remainder on division by $p$, and if this is more than half of $p$, take $p-n$. So $0<n<\frac p2$.

A fraction has two names, and their lengths differ by one, for the last digit $a\ge2$ can also be written as $a-1,1$. Take the one with an even number of digits, and multiply its tables. In the first column stand $p$ and $n$, for they have no common divisor. Let $p',n'$ be the second column. There is an even number of factors with the determinant $-1$, so
$$pn'-p'n=1 .$$
So $p$ divides $p'n+1$. It also divides $n\cdot n+1$, and so it divides the difference $n(p'-n)$. But $n$ and $p'$ both lie between $0$ and $p$. So $p'=n$, and *the table is the same when it is turned over its diagonal*.

To turn over a product of tables means to turn over each factor and to reverse their order. Each factor stays the same. So the digits in reverse order have the same product, and they are a name of $\frac pn$ with equally many digits. There is only one, so **the name is the same backwards**.

Now cut the list in the middle. If $N$ is the product of the first half, the second half is $N$ turned over. Let $x,y$ be the first row of $N$. Then the first number of the whole product is
$$p=x\cdot x+y\cdot y .$$
And why are $x,y$ the sides of what remains? Because $N$ makes the sides of the rest into $p$ and $n$, and the product says that it makes $x,y$ into $p$ and $n$. Finally, since $n<\frac p2$, the first digit is at least $2$. So the last one is too, and this is the name that the cutting itself finds.

Henry Smith found this proof in 1855. Fermat had stated the theorem two hundred years before.

## No other way
@ Could one cut √2 more cleverly?

Perhaps we have been too greedy. Nobody forces us to take the largest square. [[#moron]]Here is a rectangle of $33$ by $32$ that is cut into nine squares, *all of different sizes*. Whoever always takes the largest square will not find it.

So could a clever person cut a rectangle of $\sqrt2$ by $1$ into finitely many squares, large and small, in any order?

*If a rectangle can be cut into finitely many squares, the ratio of its sides is a fraction.* {dehn}

*Proof.* Suppose that the sides are $1$ and $\alpha$, that $\alpha$ is not a fraction, and that somebody has cut it. All squares stand straight. For those at the border do, two squares that share a piece of a side stand alike, and in this way one comes from each square to each other one. So draw every line of the cut right through the rectangle. This gives finitely many lengths.

[[#second]]Now we measure lengths in a second way. The second measure $f$ may be as strange as we like, and a length may be negative in it. We ask only that lengths may be added, $f(u+v)=f(u)+f(v)$, and that
$$f(1)=1,\qquad f(\alpha)=-1 .$$
Is there one? If $1$ and $\alpha$ were the only lengths, put $f(r+s\alpha)=r-s$ for fractions $r,s$. This makes sense since $\alpha$ is not a fraction, for then $r$ and $s$ are determined. The other lengths are finitely many. Take from them, one after the other, those that are not yet combinations of the earlier ones with fractions as coefficients, and give these the measure $0$. Then $f$ is decided for all.

Let the second area of a rectangle be $f(\text{width})\cdot f(\text{height})$. If a rectangle is cut along lines that go right through, its second area is the sum of those of the pieces, because $f$ adds. So we can cut the large rectangle and every square into the small pieces between the lines, and see: the second area of the whole is the sum of the second areas of the squares.

But a square with the side $s$ has the second area $f(s)^2$, which is not negative. And the whole has
$$f(1)\cdot f(\alpha)=-1 .$$
**A sum of squares is never $-1$.** So nobody has cut it.

Max Dehn proved this in 1903. So the greedy way was not a bad one. If it does not come to an end, no other does.

## Shapes that come back
@ Which numbers behave like whole numbers?

The strip of $\sqrt2+1$ came back, smaller. There are other shapes that do. If one square is cut from the *golden* rectangle, the rest is golden again.

[[golden|One, one, one]] [[silver|Two, two, two]] [[mixed|One, two, one, two]]

Let a shape with the sides $x$ and $1$, where $x>1$, come back when the squares of one or more digits have been cut off, and let it be $\varepsilon$ times smaller then. For the golden one, $\varepsilon=x$ and $x-1=\frac1x$, so $\varepsilon=\frac{1+\sqrt5}2=1.618\dots$ Take its powers.

$$\varepsilon^{10}=122.991\dots,\qquad\varepsilon^{20}=15126.99993\dots$$

[[#powers]]They come closer and closer to whole numbers. Why? The digits give a product of our tables, say with the rows $a,b$ and $c,d$. It makes the small sides into the large ones, so
$$ax+b=\varepsilon x,\qquad cx+d=\varepsilon .$$
From the first, $(\varepsilon-a)\,x=b$. Multiply the second, $\varepsilon-d=cx$, by $\varepsilon-a$, and $x$ is gone:
$$\begin{aligned}(\varepsilon-a)(\varepsilon-d)&=bc,\\\varepsilon^2-(a+d)\,\varepsilon\pm1&=0 ,\end{aligned}$$
for $ad-bc=\pm1$. Let $\varepsilon'$ be the other root. Then $\varepsilon+\varepsilon'$ is the whole number $a+d$, and $\varepsilon\varepsilon'=\pm1$. So $\varepsilon'$ is smaller than $1$ in size, and its powers die out. And the sums $s_k=\varepsilon^k+\varepsilon'^k$ are whole numbers, all of them, because
$$s_{k+1}=(a+d)\,s_k\mp s_{k-1},$$
and the first two are $s_0=2$ and $s_1=a+d$. {powers}
So $\varepsilon^k$ is a whole number, up to something that dies out.

A number that satisfies an equation with whole coefficients and with $1$ in front deserves [to be called whole](R:dev.nt.whole.powers.which-numbers-are-whole) itself. Here even more is true. The inverse of $\varepsilon$ is $\varepsilon'$ or $-\varepsilon'$, so it is whole as well. Among the ordinary whole numbers only $1$ and $-1$ have a whole inverse. *A shape that comes back brings a new one.*

And which shapes come back? From $cx+d=\varepsilon$ and $ax+b=\varepsilon x$ we get $cx^2+(d-a)x-b=0$. So $x$ solves an equation of degree two with whole coefficients. Conversely, [the name of every irrational number that solves such an equation repeats itself from some place on](/atom/nt.units.periodic). {lagrange} Lagrange proved it in 1770. So from every such shape one comes, sooner or later, to one that comes back. With $\sqrt[3]2$ that never happens. For no fraction solves $X^3=2$. So $X^3-2$ has no factor with fractions as coefficients, and its root solves no equation of a lower degree. Its name begins $1,3,1,5,1,1,4,1,1,8$, and nobody knows whether its digits stay below some bound.

## What one act knows
@ Why does cutting squares know so much?

Take any rectangle once more, and look at a single digit. If $q$ squares are cut off, the sides $u,v$ become $v$ and $u-qv$, and one gets them back with $u=q\cdot v+(u-qv)$. Forwards and backwards there are only whole numbers, and nothing has to be divided.

*That is all.* Because each digit can be undone in whole numbers, a common divisor cannot get lost, and the last square is still a combination of the sides. Because its table has the determinant $-1$, neighbouring fractions $\frac pq$ and $\frac{p'}{q'}$ differ by $\frac1{qq'}$, and two different fractions with these denominators cannot be closer. Because the table is its own mirror image, a symmetrical rectangle has a middle. And because products of such tables have whole entries and the determinant $1$ or $-1$, a shape that comes back brings a number whose inverse is whole.

There are other worlds in which one can divide with a smaller remainder, among them [the numbers $a+bi$](R:dev.nt.whole.gaussian-table.when-i-is-admitted). There too each number that is not $0$ has only one factorisation into primes, if one does not count the order and factors $1,-1,i,-i$. And there are worlds in which it fails, and then [what one splits is no longer a number](R:dev.nt.whole.splitting.no-number-to-divide).

::inquiries
