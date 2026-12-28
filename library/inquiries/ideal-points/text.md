title: Somebody thinks of a place
question: What is a point?
design: ideal-points
needs: continuous functions, calculating with polynomials and with remainders; in the seventh chapter complex numbers and partial derivatives
colour: #4a6b1e
form: chapters

# Three witnesses
@ Can answers know a place?

Somebody thinks of a place on the line of the real numbers. You want to know which. You may not ask "Where is it?". But you may name any function you like, and you are told its value at this place.

That is too easy. You name the function $x$, whose value at each place is the place itself. The answer is the place.

So let us make it harder. There are three witnesses. Each of them says that they think of a place. Perhaps they do, and perhaps they only make up their answers. You may ask each of them about any of the functions below.

:::piece oracle
:::

*Which of the three really thinks of a place?* Find a question that catches the others.

The answers of an honest witness fit together. If $x$ has the value $2$, then $x^2$ must have the value $4$. More generally, for all functions $f$ and $g$ the answers must satisfy
$$\varphi(f + g) = \varphi(f) + \varphi(g), \quad \varphi(f \cdot g) = \varphi(f) \cdot \varphi(g), \quad \varphi(1) = 1,$$
where $\varphi(f)$ is the answer to the question about $f$. For at a place one adds and multiplies functions by adding and multiplying the values.

:::try average
A witness always gives the average of the values at the places $1$ and $3$. Which of the three rules hold? How many questions do you need to catch this witness?
+++ Ours
Sums are respected, and $1$ gets the value $1$. Products are not: $x$ gets the value $2$, and $x^2$ gets $\frac{1 + 9}2 = 5$, and not $4$. Two questions are enough.
:::

Now imagine a liar who is much more careful. All the answers fit together, for all continuous functions, of which there are more than anybody could ever name. The liar has made a table of them, and it respects sums and products. But there is no place behind it. Is that possible?

:::try constants
Such a table $\varphi$ is given for all continuous functions on the line. Show that it is honest about constants: a constant function $r$ gets the value $r$. Show first that a function that is nowhere negative does not get a negative value.
+++ A hint
A function that is nowhere negative is a square of a continuous function.
+++ Another hint
For fractions use only the rules. Then put a real number between two fractions.
+++ Ours
If $f$ is nowhere negative, $g = \sqrt f$ is continuous, and $\varphi(f) = \varphi(g)^2 \ge 0$. So if $f \le h$ everywhere, then $\varphi(f) \le \varphi(h)$.

By the rules $\varphi(0) = 0$, since $\varphi(0) = \varphi(0) + \varphi(0)$, and so $\varphi(-f) = -\varphi(f)$. So $\varphi(n) = n$ for whole numbers, and $n \cdot \varphi\left(\frac mn\right) = m$ for fractions. If $r$ is a real number and $a \le r \le b$ with fractions $a$ and $b$, then $a \le \varphi(r) \le b$. One can choose $a$ and $b$ as near to each other as one likes. So $\varphi(r) = r$.
:::

:::try found
Now ask the careful liar about $x$, and let the answer be $c$. Show that then each answer $\varphi(f)$ is the value $f(c)$. So the liar has thought of a place without knowing it.
+++ A hint
Look at the function $g = (x - c)^2 + (f - \varphi(f))^2$. What is the liar's answer to it?
+++ Another hint
Could $g$ be positive everywhere? Then $\frac1g$ would be a continuous function too.
+++ Ours
By the rules $\varphi(g) = (c - c)^2 + (\varphi(f) - \varphi(f))^2 = 0$, because $c$ and $\varphi(f)$ are constants. If $g$ were nowhere $0$, then $\frac1g$ would be continuous, and $1 = \varphi\left(g \cdot \frac1g\right) = 0 \cdot \varphi\left(\frac1g\right) = 0$. So $g(d) = 0$ for some place $d$. A sum of two squares is $0$ only if both are. So $d = c$ and $f(d) = \varphi(f)$, that is, $f(c) = \varphi(f)$.
:::

:::law Whoever respects sums and products is somewhere
Let $\varphi$ give a real number to every continuous function $f \colon \mathbb R \to \mathbb R$, with $\varphi(f + g) = \varphi(f) + \varphi(g)$, $\varphi(fg) = \varphi(f)\varphi(g)$ and $\varphi(1) = 1$. Then there is exactly one place $c$ with $\varphi(f) = f(c)$ for all $f$.
:::

So one can turn the matter round. We wanted to describe places by numbers. Now a place is *a way to answer*. Somebody who has only the ring of the continuous functions, with its sums and products, and who has never seen a line, can find the points again: they are the maps $\varphi$ to the real numbers.

:::try maps
Even more can be found. Let $T$ make from each continuous function on the line another one, with $T(f + g) = T(f) + T(g)$, $T(fg) = T(f)T(g)$ and $T(1) = 1$. Show that there is a continuous map $h$ of the line to itself such that $T(f)$ is always the function $f(h(t))$.
+++ A hint
Choose a place $t$, and look at the value of $T(f)$ there, for all $f$.
+++ Ours
For a fixed $t$ the map $f \mapsto T(f)(t)$ respects sums and products and sends $1$ to $1$. So it is the value at some place, which we call $h(t)$: $T(f)(t) = f(h(t))$ for all $f$. Take for $f$ the function $x$. Then $T(x)(t) = h(t)$. So $h$ is the function $T(x)$, and this is continuous.
:::

A map between the *functions* that respects calculation is a map between the *places*, in the other direction. Nothing about nearness was put in, and it came out.

:::read R:dev.ring.points.functions.a-space-from-its-ring | Can a space be found again in its ring of functions?
On an interval with both its ends one can do without the numbers: there the points are found among the ideals. And for all functions on an infinite set there are points that nobody has put there.
:::

:::answer 0
A first answer. **What is a point?**
:::

# Fewer questions
@ What happens to a place if one may ask less?

The careful liar had to answer very many questions. Now we allow only a few functions. Fewer questions mean less control. So there may be more ways to answer, or one may no longer be able to tell two places apart. Both happen.

From now on we take polynomials with real coefficients, in a letter $t$. We take a collection $R$ of them that contains the constants, and with two polynomials also their sum and product. A *point of* $R$ is a map $\varphi$ from $R$ to the real numbers that respects sums and products and leaves the constants as they are.

:::try all
Let $R$ consist of all polynomials. What are its points?
+++ Ours
Let $c = \varphi(t)$. Then $\varphi(t^2) = c^2$, and so on, and by sums and constants $\varphi(f) = f(c)$ for each polynomial $f$. So the points are the real numbers. This was easy, because each polynomial is calculated from $t$ and constants. For continuous functions that is not so, and we needed the trick with $\frac1g$.
:::

## Two places that nobody can tell apart

Only those polynomials may be asked for which $f(1) = f(-1)$. Such polynomials do not distinguish the places $1$ and $-1$. For whoever may use only them, the two are *one* place. One has taken the line and glued two of its points together, without glue, by not asking.

:::try node
Show that all these polynomials can be calculated from constants and the two polynomials $u = t^2 - 1$ and $v = t^3 - t$. Which equation holds between $u$ and $v$?
+++ A hint
If $f(1) = f(-1) = c$, then $f - c$ is divisible by $t^2 - 1$.
+++ Another hint
Split the quotient into its even and its odd powers of $t$.
+++ Ours
$f - c$ has the zeros $1$ and $-1$, so $f = c + (t^2 - 1)\,g$. Write $g = p(t^2) + t\,q(t^2)$ with the even and the odd powers. As $t^2 = u + 1$ and $t(t^2 - 1) = v$, we get $f = c + u\,p(u + 1) + v\,q(u + 1)$.

And $v^2 = t^2(t^2 - 1)^2 = (u + 1)\,u^2$.
:::

So a point of this ring is a pair of numbers $(u, v)$ with $v^2 = u^2(u + 1)$. The equation describes a curve in the plane, and the curve is the glued line.

:::piece fewer
:::

*Move $t$ along the line and see where the two allowed functions put it.* For each of the three rings: can two different places give the same point? Is there a point on the curve that comes from no $t$?

:::try cusp
Allow only the polynomials without a term in $t$, that is, with $f'(0) = 0$. Show that they are calculated from $u = t^2$ and $v = t^3$, that $v^2 = u^3$, and that the points of this ring correspond exactly to the places $t$. So nothing has been glued. What has changed all the same?
+++ A hint
If $u \neq 0$, how can one find $t$ from $u$ and $v$?
+++ Ours
Each power $t^k$ with $k \ge 2$ is a product of factors $t^2$ and $t^3$. A point is a pair with $v^2 = u^3$. If $u \neq 0$, let $t = \frac vu$. Then $t^2 = \frac{v^2}{u^2} = u$ and $t^3 = tu = v$. If $u = 0$, then $v = 0$, and $t = 0$. So each point comes from exactly one $t$.

But the curve has a sharp corner at the origin. One may no longer ask *how fast* something changes at the place $0$: all allowed functions stand still there. The place is the same, and what one can see near it is not.
:::

## A ghost

Now allow only the even polynomials, those with $f(t) = f(-t)$. Then $t$ and $-t$ cannot be told apart. One has folded the line at $0$, and one expects half a line.

:::try ghosts
What are the points of the ring of even polynomials? Which of them come from a real place $t$?
+++ A hint
All even polynomials are calculated from one of them.
+++ Ours
They are the polynomials in $u = t^2$. So a point is just a number $u = \varphi(t^2)$, and it may be *any* real number. If $u \ge 0$, it comes from $t = \sqrt u$ and from $-\sqrt u$. If $u < 0$, it comes from no real place. There is somebody who answers all questions about even polynomials without any contradiction and is nowhere on our line.
:::

With continuous functions this liar would be caught, with the question $|t|$, for $|t| = u$ would have to be a square there. The polynomials are not enough to catch him.

But is he a liar? The answer $t^2 = -1$ is what somebody would say who thinks of the place $i$. *There are places of which one hears only by the answers.* The complex numbers can be seen as such places: the real polynomials cannot tell $i$ from $-i$, just as the even ones cannot tell $t$ from $-t$.

:::law What gluing does
A point of a ring $R$ of real polynomials is a ring map from $R$ to $\mathbb R$ that leaves the constants fixed.
1. If $R$ consists of all $f$ with $f(1) = f(-1)$, the points are the pairs $(u, v)$ with $v^2 = u^2(u + 1)$. Each comes from a real $t$, and only $1$ and $-1$ give the same one.
2. If $R$ consists of all $f$ with $f'(0) = 0$, the points are the pairs with $v^2 = u^3$. Each comes from exactly one real $t$.
3. If $R$ consists of all $f$ with $f(t) = f(-t)$, the points are the real numbers $u$, and those with $u < 0$ come from no real $t$.
:::

*Proof.* The second and the third part are done. For the first, a point gives a pair $(u, v)$ with this equation. Conversely let such a pair be given. If $u \neq 0$, let $t = \frac vu$. Then $t^2 = u + 1$, so $u = t^2 - 1$ and $v = tu = t^3 - t$. The value at $t$ is a point of the ring that gives this pair, and it is the only one, since $u$ and $v$ determine all answers. If $u = 0$, then $v = 0$, and this pair comes from $t = 1$ and from $t = -1$ and from no other $t$. $\square$

# A number is a function
@ Where has the number 60 the value 0?

So a place is a map to numbers that respects sums and products. This says nothing about lines or curves. So we can ask for the places of *any* ring in which the order of the factors does not matter. Take the oldest one, the whole numbers.

A place would be a map $\varphi$ from the whole numbers to a field in which one can calculate, with $\varphi(1) = 1$. But then nothing is left to choose: $\varphi(2) = 1 + 1$, $\varphi(3) = 1 + 1 + 1$. The only freedom is the field. In the clock with $7$ hours one can add, multiply and divide by everything but $0$, since $7$ is a prime. So there is a place at which each whole number has its *remainder on division by* $7$ as its value.

So $60$ is a function. At the place $7$ it has the value $4$, at the place $11$ the value $5$. It is $0$ at the places $2$, $3$ and $5$, and nowhere else.

:::read R:dev.ring.points.first.what-is-a-value | What is the value of a ring element at a point?
Values in different fields, one for each place, and why the polynomials cannot tell $i$ from $-i$.
:::

## A trick with three questions

"Think of a number from $0$ to $1000$. Tell me its remainders for $7$, $11$ and $13$." And the magician names the number. In our language: *a number is a function, and three of its values are enough to know it.*

:::piece remainders
:::

*Find the numbers that have the value $1$ at one of the three places and $0$ at the two others.* With them you can do the trick in your head.

:::try magic
What does the magician calculate? Why is the answer always right, and why must the number be at most $1000$?
+++ A hint
You have found $715$, $364$ and $924$. With which multiples of them can one make a number that has any three given values?
+++ Ours
From the remainders $a$, $b$, $c$ the magician calculates $715a + 364b + 924c$. At the place $7$ this has the value $1 \cdot a + 0 + 0$, and so on. So it has the same three values as the secret number. If two numbers have the same values at the three places, their difference is $0$ at all of them. So it is divisible by $7$, $11$ and $13$, and therefore by $1001$. So the magician takes the remainder on division by $1001$. Among the numbers from $0$ to $1000$ there is only one with these values.
:::

It is the same as with polynomials. A polynomial of degree at most two is known when one knows three of its values, and one finds it by adding three polynomials that are $1$ at one of the places and $0$ at the two others. What is the degree for a polynomial is the size for a number.

:::try infinite
Show: a whole number that is $0$ at infinitely many places is $0$. So is there a fraction that has the value $1$ at every prime that leaves the remainder $1$ on division by $4$, and the value $-1$ at every other odd prime? (There are infinitely many of the first kind.)
+++ A hint
A fraction $\frac ab$ has a value at each prime that does not divide $b$.
+++ Ours
A number other than $0$ is divisible by only finitely many primes.

Suppose that $\frac ab$ has these values where it has any. Then $\frac ab - 1 = \frac{a - b}b$ is $0$ at infinitely many primes, so $a - b$ is, and $a = b$. But then the value is $1$ everywhere, also at $3$, where $1$ and $-1$ are different. So there is no such fraction.
:::

At how many places must one look to know something about a number? Sometimes all together tell more than one expects. If a whole number has a square as its value at *every* prime, [it is a square itself](A:nt.reciprocity.local-global-square).

## One lie is allowed

Now the trick is made harder. The number is again at most $1000$, and you ask for its remainders for *five* primes, $7$, $11$, $13$, $17$ and $19$. But one of the five answers may be a lie. You are not told whether there is a lie, nor which answer it is.

:::try lie
Show that one can still find the number. How many lies would be allowed with seven primes, if the next two are $23$ and $29$?
+++ A hint
Suppose that two different numbers could both explain the five answers, each with at most one lie. At how many places would these two numbers agree?
+++ Ours
Each of the two agrees with the answers at four places at least. So the two numbers agree with each other at three places at least. Their difference is divisible by three of the five primes, so by a number that is at least $7 \cdot 11 \cdot 13 = 1001$. But it is smaller than $1001$, so it is $0$. So only one number explains the answers.

One finds it by leaving out one answer after the other. If the four that are left belong to a number up to $1000$, it is the right one.

With seven primes and two lies each candidate agrees with the answers at five places or more, and two candidates agree with each other at three places at least. So two lies are allowed. Three are too many for this argument, since then only one place would be sure.
:::

Two different functions of small size cannot agree at many places. So a few wrong values cannot hide the right function. With polynomials in the place of numbers this is how a scratched disc is still read without a mistake.

## What is forgotten there

At the place $7$ the number $60$ is $4$. But for many questions it does not matter how one names the values. It is enough to know what becomes $0$. At the place $7$ these are the multiples of $7$.

:::try prime
Let $\varphi$ be a map from a commutative ring $R$ to a field that respects sums and products, with $\varphi(1) = 1$. Let $P$ be the set of all elements that become $0$. Which properties has $P$? Find one that is special, and that would not hold if the target were just any ring.
+++ A hint
When is a product $0$ in a field?
+++ Ours
Sums of elements of $P$ are in $P$, and multiples too, with any factor from $R$. $1$ is not in $P$. And here is the special one: if $rs$ is in $P$, then $r$ is or $s$ is. For $\varphi(r)\varphi(s) = 0$, and in a field a product is $0$ only if a factor is.
:::

A set with these properties is called a *prime ideal*. Conversely each prime ideal $P$ belongs to a place. One declares its elements to be $0$ and gets a ring in which a product is $0$ only if a factor is. For such a ring one can form fractions, and they form a field.

:::law Places are prime ideals
Let $R$ be a commutative ring. For each map $\varphi$ from $R$ to a field that respects sums, products and $1$ the elements with $\varphi(r) = 0$ form a prime ideal. Each prime ideal of $R$ arises in this way.
:::

In the whole numbers one has forgotten a place. The multiples of $7$ form a prime ideal, and those of $2$, $3$, $5$. But $0$ alone is a prime ideal too! It belongs to the map to the fractions, where every number keeps its value. What kind of place is this, where nothing but $0$ is $0$?

# The map of the polynomials
@ Which places have both a prime and a letter?

Let us draw a map. We take the polynomials in one letter $x$ with whole coefficients. A place is a map to a field, and now there is something to choose: the field, and in it a value for $x$. So for example "calculate on the clock with $5$ hours, and let $x = 2$" is a place. We call it $(5, 2)$. At this place $x^2 + 1$ is $0$.

In the picture there is a column over each prime $p$, and in it the places $(p, 0), (p, 1), \dots, (p, p-1)$.

:::piece map
:::

*Choose a polynomial. It is a function on this map, and the dark places are its zeros.* In which columns has it none? How many can there be in one column?

:::try circle
Follow $x^2 + 1$ through the columns. It has two zeros over $5$ and over $13$, none over $3$, $7$ and $11$, and one over $2$. What happens over $2$? Where do $x^2 + 1$ and $x - 7$ meet, that is, at which places are both $0$?
+++ A hint
At a place where $x = 7$, what is $x^2 + 1$?
+++ Ours
Over $2$ we have $x^2 + 1 = (x + 1)^2$, since $2x = 0$ there. So the two zeros have come together. The "curve" $x^2 + 1 = 0$ touches the column over $2$.

At a place where both are $0$ we have $x = 7$ and so $7^2 + 1 = 50$ is $0$ there. So $p$ is $2$ or $5$, and the places are $(2, 1)$ and $(5, 2)$. The two curves meet twice, and because $50 = 2 \cdot 5^2$, one would like to say that they touch at $(5, 2)$: $x^2 + 1$ and $x - 7$ agree there even when one calculates with remainders for $25$.
:::

:::try half
The polynomial $2x - 1$ has exactly one zero in each column, with one exception. Where is it missing, and where could it have gone?
+++ Ours
Over $p \neq 2$ the number $2$ has an inverse, and $x = \frac12$ is the zero. It is $2$ over $3$, $3$ over $5$ and $4$ over $7$, in general $\frac{p + 1}2$. Over $2$ the polynomial is $-1$, which is never $0$. The curve is the fraction $\frac12$, drawn as a function of $p$. Over $2$ it has the value "one divided by nothing". It has gone to infinity, and our map does not show infinity.
:::

:::try columns
Show: each polynomial with whole coefficients that is not constant has zeros over infinitely many primes.
+++ A hint
Suppose there were only finitely many, $p_1, \dots, p_k$. Euclid multiplied them. Let $c$ be the value at $0$.
+++ Ours
Let $f$ be the polynomial and $c = f(0)$. If $c = 0$, then $(p, 0)$ is a zero for every $p$. Otherwise let $N = p_1p_2 \cdots p_k$ and look at $f(cNm)$ for $m = 1, 2, 3, \dots$ Every term of $f$ except the constant one contains $x$, so $f(cNm) = c \cdot (1 + Nm \cdot r)$ with a whole number $r$. The second factor leaves the remainder $1$ for each $p_i$. And it is not always $1$ or $-1$, since $f$ takes each value only finitely often. So for some $m$ it has a prime factor $p$, different from all $p_i$. This $p$ divides $f(cNm)$, so $f$ has a zero over $p$, against the assumption.
:::

Compare this with two polynomials. If $f$ and $g$ have no common factor that is not constant, they [meet over only finitely many primes](A:ring.poly.bezout). For then $uf + vg = N$ for some polynomials $u, v$ with whole coefficients and a whole number $N \neq 0$: with fractions as coefficients one can reach $1$, and then one multiplies by the denominators. Where both $f$ and $g$ are $0$, $N$ is $0$.

:::law Curves on the map
Let $f$ and $g$ be polynomials in $x$ with whole coefficients.
1. If $f$ is not constant, it has a zero $(p, a)$ for infinitely many primes $p$.
2. If $f$ and $g$ have no common factor of positive degree with rational coefficients, there are only finitely many primes $p$ for which some $(p, a)$ is a zero of both.
:::

## The place that is everywhere

And now the strange place at which nothing is $0$ but $0$. For our polynomials it is the map to the fractions $\frac fg$ of polynomials. There $x$ has the value $x$, and it satisfies no equation at all.

One can see what it is good for by going back to the whole numbers. Take a statement in which only equations and unequal signs occur, for instance "$10 \neq 0$", or "$\frac{12}{5}$ exists and is not $1$". It is true for the fractions. Is it true at the places $p$?

:::try generic
Show: finitely many statements of the form "this whole number is $0$" and "this whole number is not $0$", which are true in the rational numbers, are true at all primes with finitely many exceptions. And conversely, if they hold at infinitely many primes, they hold in the rational numbers.
+++ Ours
If a number is $0$, it is $0$ at every prime. If a number is not $0$, it is divisible by only finitely many primes, and only there it becomes $0$. As there are finitely many statements, there are finitely many exceptions in all.

Conversely let a statement hold at infinitely many primes. If it says "$a$ is $0$", then $a$ is divisible by infinitely many primes, so $a = 0$. If it says "$a$ is not $0$", then $a$ is not the number $0$, which is $0$ everywhere.
:::

So this place knows what is true at *almost all* places. It lies nowhere in particular. It is like the average citizen, but better, since it answers exactly. It is called the *generic* point.

:::answer 1
Lines, curves, primes, and one place that is everywhere. **What is a point?** Answer again. What would you now draw, and what not?
:::

# Holes
@ Can one take a place away?

A place answers questions. If one allows *more* questions, some places cannot answer them. Allow $\frac1x$. Then the place $0$ must be silent.

:::try hyperbola
Take all real polynomials in $x$ and in one more function $y$ for which $xy = 1$. What are the points of this ring?
+++ Ours
A point is a pair of real numbers $(x, y)$ with $xy = 1$. So $x \neq 0$, and $y$ is determined. So the points are the real numbers without $0$. In the plane they form a hyperbola. The hole in the line has been moved to infinity, where it does not disturb.
:::

So one takes out the zeros of $f$ by allowing $\frac1f$. This works for each ring and each element.

:::read R:dev.ring.points.fractions.in-a-denominator | What may stand in a denominator?
One half on the clock with six hours. The question has an answer, but one has to pay for it.
:::

## A hole that nobody sees

Now take a point out of the *plane*. We calculate with complex numbers, so that polynomials have all their zeros. Which fractions $\frac{f(x, y)}{g(x, y)}$ have a value everywhere in the plane except perhaps at $(0, 0)$?

:::try zeros
Show that a polynomial $g(x, y)$ with complex coefficients that is not constant has infinitely many zeros. Is this so with real coefficients and real zeros?
+++ A hint
Suppose that $y$ occurs. Put in a number for $x$.
+++ Ours
Let $y$ occur in $g$, and write $g = g_0(x) + g_1(x)y + \dots + g_n(x)y^n$ with $n \ge 1$ and $g_n \neq 0$. For all numbers $a$ except the finitely many zeros of $g_n$ the polynomial $g(a, y)$ has the degree $n$ in $y$. So it [has a zero](A:ana.complex.fundamental-algebra). This gives a zero of $g$ for each such $a$. If only $x$ occurs, exchange the letters.

With real numbers it is false. $x^2 + y^2$ has the only zero $(0, 0)$.
:::

:::law The hole in the plane
Let a fraction $h = \frac fg$ of polynomials in $x$ and $y$ with complex coefficients have a value at each point of the plane $\mathbb C^2$ other than $(0, 0)$. That is, for each such point one can write $h$ as a fraction whose denominator is not $0$ there. Then $h$ is a polynomial.
:::

*Proof.* Write $h = \frac fg$ in lowest terms, which is possible since [polynomials have unique factorisations](A:ring.content.inheritance). If also $h = \frac{f_1}{g_1}$, then $f g_1 = f_1 g$, so $g$ divides $fg_1$, and so it divides $g_1$. So where $g$ is $0$, every denominator of $h$ is $0$. Therefore $g$ has no zero except perhaps $(0, 0)$. By the last task $g$ is constant. $\square$

In the line one can make a hole, and the functions notice it at once: there is $\frac1x$. *In the plane nobody notices.* All functions that are left can be continued into the hole. So the plane without a point cannot be found again from its functions. They would give the whole plane.

## A place with too few functions

It can be worse. Add to the line a point at infinity. Near it one measures with $z = \frac1x$, and the new point is $z = 0$. A function on the whole of it should be a polynomial in $x$ where $x$ is a number, and a polynomial in $z$ where $z$ is one.

:::try closed
Which functions are there on the line with the point at infinity?
+++ A hint
$p(x) = q\left(\frac1x\right)$ for all $x \neq 0$. Multiply by a power of $x$.
+++ Ours
Let $q$ have the degree $n$. Then $x^nq\left(\frac1x\right)$ is a polynomial of degree at most $n$. It equals $x^np(x)$, which has the degree $n + \deg p$ if $p \neq 0$. So $\deg p = 0$. Only the constants are left.
:::

All questions that are allowed on this line have the same answer at all its places. *Its functions know nothing of its points.* So for a while one has to give up the thought that a space is the same as its ring of functions. What helps is not to ask about the whole. Each of the two parts, the one with $x$ and the one with $z$, is a line and has many functions, and one says how the parts are glued. All spaces of algebraic geometry are made in this way: from pieces that their functions know completely.

:::read R:dev.ring.spec.glue.three-ways | Three ways to glue
From two lines one can glue different spaces, and one of them has a point that is there twice.
:::

:::answer 2
Some holes are seen and some are not. **What is a point?** And how do places depend on the questions that one may ask?
:::

# Arguing at the places
@ What can one prove by looking at each place?

What are all these places good for? One can prove something at each place, where one has a field and where everything is easy, and then say: so it holds in the ring. Is that allowed?

Not quite. An element may be $0$ at every place without being $0$. On the clock with $4$ hours there is only one place, the map to the clock with $2$ hours, and there the number $2$ is $0$. What is $0$ at every place has [some power that is $0$](R:dev.ring.spec.radical.zero-everywhere), and it need not be more than that. If one knows this, one can work with it.

:::try unit
On the clock with $4$ hours the polynomial $1 + 2x$ has an inverse. Find it. In a field a polynomial has an inverse only if it is a constant other than $0$. What does this say about a polynomial $a_0 + a_1x + \dots + a_nx^n$ that has an inverse, if the coefficients are from any commutative ring?
+++ A hint
Go to a place, and look at the polynomial and its inverse there.
+++ Ours
$(1 + 2x)^2 = 1 + 4x + 4x^2 = 1$. So it is its own inverse.

Let $f$ have the inverse $g$, with coefficients in $R$, and let $\varphi$ be a map from $R$ to a field. Apply $\varphi$ to all coefficients. Then $f$ becomes a polynomial with an inverse, so it is a constant. So $\varphi(a_1) = \dots = \varphi(a_n) = 0$. This holds at every place. So some power of each of $a_1, \dots, a_n$ is $0$. And $a_0$ has the inverse $g(0)$.
:::

:::law Polynomials with an inverse
Let $R$ be a commutative ring. A polynomial $a_0 + a_1x + \dots + a_nx^n$ with coefficients in $R$ has an inverse among the polynomials if and only if $a_0$ has an inverse in $R$ and each of $a_1, \dots, a_n$ has a power that is $0$.
:::

*Proof.* One direction is the task. For the other let $a_0$ have an inverse, and divide by it. So we have $1 + N$ with $N = a_1x + \dots + a_nx^n$, where the new coefficients also have powers that are $0$. If $a_i^m = 0$ for all $i$, every term of $N^{nm}$ contains some $a_i$ at least $m$ times. So $N^{nm} = 0$, and $1 - N + N^2 - \cdots$ stops and is the inverse. $\square$

Try to prove the first direction by comparing coefficients, without any places. One can do it, but it is a labour.

There is one more trap, the word "or".

:::try or
On the clock with $6$ hours look at the statement "if $rs = 0$, then $r = 0$ or $s = 0$". Is it true at each place of this clock? Is it true on the clock?
+++ Ours
The places are the maps to the clocks with $2$ and with $3$ hours. These are fields, so there the statement is true. On the clock itself it is false, since $2 \cdot 3 = 0$. At one place $2$ is $0$, at the other $3$ is. *Each place chooses, but the places do not agree.*
:::

So equations pass from the places to the ring, up to powers that are $0$, and a choice does not.

## Enough places

With polynomials in several letters with whole coefficients one is in a better position. If such a polynomial is $0$ for *all whole numbers*, it is the polynomial $0$.

:::try many
Prove this for two letters. Why does it have to be infinitely many numbers? And why does it mean that a formula which holds for all whole numbers holds in every commutative ring?
+++ A hint
A polynomial in one letter that is not $0$ has only finitely many zeros.
+++ Ours
Write $f(x, y) = f_0(x) + f_1(x)y + \dots + f_n(x)y^n$. For each whole $a$ the polynomial $f(a, y)$ in $y$ has infinitely many zeros. So all its coefficients $f_i(a)$ are $0$. This holds for every $a$, so each $f_i$ has infinitely many zeros and is $0$.

On the clock with $p$ hours $x^p - x$ is $0$ for every number, but it is not the polynomial $0$. There are too few places.

If two expressions in letters, made with sums, differences and products, agree for all whole numbers, their difference is the polynomial $0$. So when one multiplies out, everything cancels. This multiplying out can be done in every commutative ring.
:::

So a formula with letters needs to be proved only at the best places that one can find. For example, for square tables one may assume that they have an inverse.

:::try adjugate
For a table $A$ of $n \times n$ numbers, $n \ge 2$, the [adjugate](A:lin.exterior.adjugate) $A^*$ is a table whose entries are calculated from those of $A$ by sums and products, with $A \cdot A^* = \det A \cdot 1$. Show that $(A^*)^* = (\det A)^{n-2} \cdot A$ for all tables over every commutative ring.
+++ A hint
Suppose first that $\det A \neq 0$ and that the entries are rational numbers. What is $\det A^*$?
+++ Another hint
For the others: an equation between polynomials that holds wherever $\det A \neq 0$. Multiply by $\det A$.
+++ Ours
Let $d = \det A \neq 0$, with rational entries. From $AA^* = d \cdot 1$ follows $d \cdot \det A^* = d^n$, so $\det A^* = d^{n-1}$. Now $A^* \cdot (A^*)^* = d^{n-1} \cdot 1$. Multiply from the left by $A$: this gives $d \cdot (A^*)^* = d^{n-1}A$, so $(A^*)^* = d^{n-2}A$.

Take the $n^2$ entries as letters. The difference $D$ of any two corresponding entries of $(A^*)^*$ and $d^{n-2}A$ is a polynomial with whole coefficients. We know that $d \cdot D$ is $0$ for all whole numbers: where $d$ is not $0$, $D$ is. So $d \cdot D$ is the polynomial $0$. But $d$ is not the polynomial $0$, and a product of polynomials with whole coefficients is $0$ only if a factor is. So $D = 0$, and the formula holds in every commutative ring.
:::

At the places where $\det A = 0$ our calculation said nothing. But they are too few to matter. This way of proving is one of the best gifts of the places. *One proves a formula where it is easy, and it cannot help being true where it is hard.*

# Through finite places
@ What does a clock know about complex numbers?

Here is a theorem about complex numbers. A map $F$ takes each point $(x_1, \dots, x_n)$ of $\mathbb C^n$ to a point whose coordinates are calculated by polynomials. *If $F$ never sends two points to the same point, it reaches every point.*

For $n = 1$ one sees it at once, since then the polynomial has degree one. For $n = 2$ there are maps such as $(x + y^2, y)$, and compositions of many such maps, and one can no longer see it. The theorem says: what does not meet itself cannot leave out anything. For a finite set this is clear, by counting. $\mathbb C^n$ is infinite, and there it is false for most maps that are not made with polynomials.

:::piece finite
:::

*Here the numbers are the hours of a clock with $p$ hours, and the plane has $p^2$ points.* Try to find a map that has no point reached twice, but some point not reached.

There is none, by counting. And now it turns out that the complex numbers can be *replaced* by such a clock, or nearly.

:::try written
Suppose that $F$ on $\mathbb C^n$ never sends two points to one, but misses the point $b$. Write both facts as equations that hold among polynomials. You may use: if polynomials $f_1, \dots, f_k$ in several letters have no common zero in complex numbers, there are polynomials with $g_1f_1 + \dots + g_kf_k = 1$. ([This is a theorem of David Hilbert](A:ring.comm.weak-nullstellensatz).)
+++ A hint
"$F(x) = b$ has no solution" is easy. For the other fact use two groups of letters $x$ and $y$, and one more letter that says that $x_1 \neq y_1$.
+++ Another hint
$x_1 \neq y_1$ means that there is a $t$ with $t(x_1 - y_1) = 1$.
+++ Ours
$F = (F_1, \dots, F_n)$ misses $b$: the polynomials $F_1 - b_1, \dots, F_n - b_n$ have no common zero. So
$$1 = \sum_j g_j \cdot (F_j - b_j)$$
for some polynomials $g_j$ in $x_1, \dots, x_n$.

$F$ sends no two points to one: for each $i$ the polynomials $F_j(x) - F_j(y)$ for $j = 1, \dots, n$, together with $t(x_i - y_i) - 1$, have no common zero. So
$$1 = \sum_j h_{ij} \cdot (F_j(x) - F_j(y)) + k_i \cdot (t(x_i - y_i) - 1)$$
for some polynomials $h_{ij}$, $k_i$ in the letters $x$, $y$ and $t$.
:::

These are $n + 1$ equations, written with finitely many complex numbers as coefficients. Let $A$ be the set of all numbers that one gets from these coefficients and from $1$ by adding, subtracting and multiplying. $A$ is a ring. *For it the equations are true, and nothing else about the complex numbers matters any more.*

So let us leave the complex numbers. We look for a place of $A$, a map to a field $K$. At this place the $n + 1$ equations still hold. They say that the map $F$, calculated in $K$, sends no two points of $K^n$ to one and misses the point $b$. If $K$ is *finite*, this is a contradiction.

:::try residue
So one needs a place of $A$ with a finite field. There is a field $K$ and a map from $A$ *onto* $K$, since [in a commutative ring with $1 \neq 0$ one can impose equations until a field is left](A:ring.maximal.above). And $K$ is calculated from finitely many elements by sums and products. Show that $K$ is finite. You may use: if a field $L$ is calculated in this way from a smaller field and finitely many elements, then [$L$ has finite dimension over the smaller field](A:ring.comm.zariski).
+++ A hint
Either $p = 0$ in $K$ for some prime $p$, or $K$ contains the rational numbers. The first case is easy.
+++ Another hint
In the second case take a basis $1 = e_1, e_2, \dots, e_m$ of $K$ over the rational numbers. Write the finitely many elements and all products $e_ie_j$ in this basis. Which denominators occur?
+++ Ours
If $p = 0$ in $K$, then $K$ contains the clock with $p$ hours, and it has finite dimension $m$ over it. So it has $p^m$ elements.

Suppose that $K$ contains the rational numbers. Let $1 = e_1, \dots, e_m$ be a basis over them. Write the finitely many elements that generate $K$, and all products $e_ie_j$, as combinations of the basis. Finitely many denominators occur. Let $N$ be their product. Then everything that one gets by sums and products has coordinates whose denominators divide a power of $N$. But this is all of $K$. Take a prime $q$ that does not divide $N$. The number $\frac1q$ is in $K$, and its coordinates are $\frac1q, 0, \dots, 0$. This is a contradiction.
:::

:::law No gap without a meeting
Let $F \colon \mathbb C^n \to \mathbb C^n$ be given by polynomials, $n \ge 1$. If $F$ sends no two points to the same point, every point is reached.
:::

James Ax and Alexander Grothendieck found this independently in the 1960s. There is [another proof by logic](A:logic.models.ax), and the thought behind it is the same: a finite list of equations does not know where it lives.

Let us use the same way once more, since it goes so well.

:::piece swap
:::

*Each of these maps, done twice, leads back to where one began.* Count the points that stay where they are. For which clocks is there always one?

:::try involution
Let $F \colon \mathbb C^n \to \mathbb C^n$ be given by polynomials, and let $F(F(x)) = x$ for all $x$. Show that some point stays fixed: $F(x) = x$.
+++ A hint
In a finite set with an odd number of elements such a map must have a fixed point. Why? And which clocks have an odd number of hours?
+++ Another hint
You must make sure that $2 \neq 0$ in the finite field. Put one more number into the ring $A$.
+++ Ours
In a finite set the points that are moved come in pairs $x, F(x)$. So if the number of all points is odd, one is left over.

Suppose that $F$ has no fixed point. Then the polynomials $F_j(x) - x_j$ have no common zero, so $1 = \sum_j g_j \cdot (F_j(x) - x_j)$ with polynomials $g_j$. Let $A$ be calculated from the coefficients of $F$ and of the $g_j$ and from the number $\frac12$. There is a map from $A$ onto a finite field $K$. In $K$ the number $2$ has an inverse, so $2 \neq 0$, and $K$ has an odd number of elements. So $K^n$ has one too. The equation $F(F(x)) = x$ holds for the coefficients of the polynomials, so it holds in $K^n$. So $F$ has a fixed point there. But in $K$ also $1 = \sum_j g_j \cdot (F_j(x) - x_j)$ holds, and at the fixed point it says $1 = 0$.
:::

## Near is not enough

"No two points are sent to one" is much to ask. What if one asks it only of points that are near each other? With the derivatives one can say this with an equation. For $n = 2$ and $F = (f, g)$ one looks at
$$\det F' = \frac{\partial f}{\partial x} \cdot \frac{\partial g}{\partial y} - \frac{\partial f}{\partial y} \cdot \frac{\partial g}{\partial x},$$
and for larger $n$ at the determinant of all $n^2$ partial derivatives. Where it is not $0$, no two points near that place are sent to the same point. If it is $0$ nowhere, it is a constant, because a polynomial without zeros in complex numbers is constant. Must such an $F$ be one to one, and so by our theorem reach everything? [Ott-Heinrich Keller asked this in 1939](https://en.wikipedia.org/wiki/Jacobian_conjecture), and for two letters Ludwig Kraus had already asked it in 1884. It became famous as the *Jacobian conjecture*.

:::try clockwise
What do the finite places say? Find a polynomial $f(x)$ on the clock with $p$ hours whose derivative is $1$ everywhere, but which sends all hours to $0$.
+++ Ours
$f = x - x^p$. The derivative is $1 - p\,x^{p-1} = 1$. And $x^p = x$ holds for all hours $x$, by the little theorem of Fermat. So on a clock the question has the answer no, for every prime. Our way through finite places is blocked here.
:::

For more than eighty years nobody knew the answer. In July 2026 [Levent Alpöge announced a counterexample](https://terrytao.wordpress.com/2026/07/21/a-digestion-of-the-jacobian-conjecture-counterexample/) with three letters, found with the help of a language model. Everybody can check it. With $u = 1 + xy$ and $w = 4 + 3xy$ it is
$$F_1 = u^3z + y^2uw, \quad F_2 = y + 3xu^2z + 3xy^2w,$$
$$F_3 = 2x - 3x^2y - x^3z .$$

:::try three
Calculate where $F$ sends the three points $\left(0, 0, -\frac14\right)$, $\left(1, -\frac32, \frac{13}2\right)$ and $\left(-1, \frac32, \frac{13}2\right)$.
+++ Ours
For the first, $u = 1$ and $w = 4$, and the image is $\left(-\frac14, 0, 0\right)$. For the second, $xy = -\frac32$, so $u = -\frac12$ and $w = -\frac12$. The first coordinate is $-\frac18 \cdot \frac{13}2 + \frac94 \cdot \frac14 = -\frac{13}{16} + \frac9{16} = -\frac14$. The second is $-\frac32 + 3 \cdot \frac14 \cdot \frac{13}2 - 3 \cdot \frac94 \cdot \frac12 = -\frac32 + \frac{39}8 - \frac{27}8 = 0$. The third is $2 + \frac92 - \frac{13}2 = 0$. For the third point the signs of $x$ and $y$ are changed, and in the last two coordinates everything changes its sign, in the first nothing. So it gives $\left(-\frac14, 0, 0\right)$ too. *Three points are sent to one.*
:::

The determinant of the nine derivatives is $-2$, everywhere. It takes patience, but it is only a calculation. So near each place this map is without fault, and still it meets itself.

There is a reason, and it is an old acquaintance. Take a polynomial of degree three with three different zeros. It is a product of one factor of degree one and one of degree two, *in three ways*. If one changes the polynomial a little, one can follow each of the three factorisations, and no two of them come near to each other. The map "multiply the two factors" is hidden in $F$.

# Your turn
@ Who answers, and in which field?

In each problem there is a ring. Ask for its places. Open the hints late.

## Four problems

:::try pairs
**Two at once.** Somebody answers questions about *pairs* $(f, g)$ of real polynomials, with sums and products taken in each of the two. The answers are real numbers, respect sums and products, and are honest about the pairs $(r, r)$ of constants, which get the value $r$. What can there be behind it?
+++ A hint
What does this witness say to $(1, 0)$?
+++ Ours
Let $e = (1, 0)$. As $e \cdot e = e$, the answer $a$ satisfies $a^2 = a$. So it is $0$ or $1$. If it is $1$, then $(0, 1) = (1, 1) - e$ gets the answer $0$, and so $(0, g) = (0, 1) \cdot (0, g)$ gets $0$ too. So the answer to $(f, g)$ depends only on $f$, and it is $f(c)$ for some place $c$. If $a = 0$, it is $g(c)$. So the points are those of two separate lines. An element that is its own square is a wall between two parts of a space.
:::

:::try circlepoints
**A circle and its ghosts.** Take the real polynomials in $x$ and $y$, with $x^2 + y^2 = 1$. What are the points with real answers? Now let the answers be hours of the clock with $p$ hours, for a prime $p \neq 2$, and the coefficients whole numbers. How many points are there?
+++ A hint
Draw a line through the point $(-1, 0)$ with the slope $s$. Where does it meet the circle again?
+++ Another hint
When does $1 + s^2 = 0$ happen?
+++ Ours
With real answers they are the points of the circle.

On the clock put $y = s(x + 1)$. Then $x^2 + s^2(x + 1)^2 = 1$, and one can divide by $x + 1$ if $x \neq -1$: $x - 1 + s^2(x + 1) = 0$. So $x = \frac{1 - s^2}{1 + s^2}$ and $y = \frac{2s}{1 + s^2}$, if $1 + s^2 \neq 0$. If $1 + s^2 = 0$, the equation says $-2 = 0$, and there is no point. So each slope $s$ with $s^2 \neq -1$ gives exactly one point other than $(-1, 0)$, and $(-1, 0)$ comes in addition (for $x = -1$ the equation gives only $y = 0$).

So there are $p + 1$ points if $-1$ is not a square on this clock, and $p - 1$ if it is, since then two slopes are lost. For $p = 3$ there are $4$, and for $p = 5$ also $4$.
:::

:::try order
**Back after three.** Let $F \colon \mathbb C^n \to \mathbb C^n$ be given by polynomials, and let $F(F(F(x))) = x$ for all $x$. Must there be a fixed point? What if one comes back only after $q$ times, for a prime $q$? Where does your proof break down for six?
+++ A hint
Into which groups are the points of a finite set divided?
+++ Ours
In a finite set the points that are not fixed are divided into rounds of three. So if the number of points is not divisible by $3$, there is a fixed point. Put $\frac13$ into the ring $A$. Then $3 \neq 0$ in the finite field $K$, and the number of elements of $K^n$ is a power of a prime other than $3$. The rest is as before. For every prime $q$ it goes in the same way with rounds of $q$ and the number $\frac1q$.

If one comes back after six times, there may be rounds of two, of three and of six. Such rounds can fill a set of any number of points except one, for example $5 = 2 + 3$. So counting says nothing. That does not mean that there is an example without a fixed point.
:::

:::try square
**A function that is a square.** On the map of the polynomials with whole coefficients, let $f$ be a polynomial whose value at every place $(p, a)$ is a square on the clock with $p$ hours. Show that $f(n)$ is a square of a whole number for every whole number $n$.
+++ A hint
Fix $n$, and go through all the columns.
+++ Ours
Let $n$ be a whole number. At the place $(p, a)$, where $a$ is the remainder of $n$, the value of $f$ is the remainder of $f(n)$. So the whole number $f(n)$ has a square as its value at every prime. So [it is a square](A:nt.reciprocity.local-global-square).
:::

:::answer 3
**What is a point?** Answer for the last time. You may use the word "question".
:::

:::ours
**Our answer.** A point is a way to answer. To each element of a commutative ring it gives a value in a field, and it respects sums, products and $1$. What is remembered of it, if one forgets the names of the values, is the set of elements with the value $0$, a prime ideal.

For the continuous functions on the line these are, if the values are to be real numbers, exactly the places that we know. With fewer functions places are glued together, or new ones appear that nobody has seen. The whole numbers have a place for each prime and one more that knows what holds at almost all of them.

Places are good for proofs. What is $0$ at all of them has a power that is $0$. A formula in letters is true everywhere if it is true at enough places. And because each finite list of equations between complex numbers also holds at some finite place, one can prove by counting something about maps of the complex numbers.

But some things are not seen from the places alone. The functions on a plane do not notice that a point is missing, and on the line with its point at infinity they notice nothing at all.
:::

## Still open

In three letters the question of Keller is decided, and [in more than three as well](https://arxiv.org/abs/2608.00222), by examples of the same kind. In two letters nobody knows. If $f$ and $g$ are polynomials in $x$ and $y$ with complex coefficients and $\frac{\partial f}{\partial x}\frac{\partial g}{\partial y} - \frac{\partial f}{\partial y}\frac{\partial g}{\partial x} = 1$, is the map $(f, g)$ one to one? By our theorem it would then reach every point too. For all pairs in which both degrees are at most $100$ the answer is yes. That was shown by Tzuong-Tsieng Moh.
