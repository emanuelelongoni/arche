title: Two tracks in the snow
question: What does the derivative know about the function?
design: derivative-first
needs: slopes of powers and of the exponential function, how to follow a proof; complex numbers in the seventh chapter
colour: #4c2a85
form: chapters

# Two tracks in the snow
@ Which way did the bicycle go?

It has snowed a little, and somebody has gone by on a bicycle. There are two curved tracks, one from each wheel. There are no footprints, and nobody is in sight. Which way did they go?

:::piece tracks
:::

*Move along one of the tracks. At each point the direction of the track is drawn as a line, and the places where it meets the other track are marked. Watch the lengths on both sides. Then try the other track.* With one of the tracks, and in one of the two directions, something strange happens. There is a length that never changes.

:::try which
Explain it. Which is the track of the rear wheel, and which way did the bicycle go?
+++ A hint
What can the rear wheel not do? And how far is it from the front wheel?
+++ Ours
The rear wheel is held in the frame, and it cannot be steered. At each moment it rolls in the direction of the frame, so towards the point at which the front wheel stands. The distance between the points at which the two wheels touch the ground is always the same. So if one goes from a point of the rear track in the direction of this track, forwards, one meets the front track after exactly this distance. There may be other places where the line meets the front track, but this length always occurs. In the other direction, and from the other track, there is no reason why one length should occur every time, and usually none does. So the track with the constant length belongs to the rear wheel, and the constant length lies ahead.
:::

So a track knows more than where the wheel was. At each of its points it has a direction, and this direction is a message about another curve. The whole front track can be read off from the rear track and the length of the bicycle.

What does it mean that a curve has a direction at a point? If one looks at a small piece near the point, it can hardly be told from a straight line.

:::law The slope
A function $f$ has the *slope* $m$ at the place $x$, also written $f'(x) = m$, if for each $\varepsilon > 0$ there is a distance $\delta > 0$, so that
$$|f(y) - f(x) - m(y - x)| \le \varepsilon\,|y - x|$$
for all places $y$ of its domain that are nearer to $x$ than $\delta$.
:::

So the error that one makes with the straight line is small even in comparison with the small step. The line through the point with this slope is the *tangent*. A function that has a slope at $x$ is continuous there.

:::try round
A bicycle goes round in a circle, so that its rear wheel makes a circle with the radius $r$. The distance between the wheels is $\ell$. What does the front wheel do? How large is the area between the two tracks?
+++ Ours
The direction of a circle is at a right angle to the radius. So the front wheel is at the end of a segment of the length $\ell$ at right angles to the radius $r$. By the theorem of Pythagoras its distance from the centre is always $\sqrt{r^2 + \ell^2}$. It makes a larger circle around the same centre. The area between them is $\pi(r^2 + \ell^2) - \pi r^2 = \pi\ell^2$. It does not depend on $r$.
:::

:::try blind
Holmes stands before two tracks for which this method fails. Both directions fit. Find two examples.
+++ Ours
If somebody rides straight ahead, both tracks lie on one line, and nothing can be read off. The circles of the last question are another example. From a point of the inner circle the way along the tangent to the outer circle is equally long on both sides.
:::

:::try longer
On a long ride with many curves, which of the two wheels has come farther?
+++ A hint
Split the velocity of the front wheel into a part along the frame and a part at a right angle to it. What does each part do to the bicycle?
+++ Ours
The front wheel, unless the ride goes straight ahead all the time. The distance between the wheels does not change. So the part of the velocity of the front wheel that lies along the frame is just the velocity with which the rear wheel is pulled. The other part only turns the frame around the rear wheel. If the front wheel rolls at the angle $\alpha$ to the frame, and its speed is $v$, then the rear wheel has the speed $v\cos\alpha$. This is at most $v$, and less than $v$ whenever one steers to the side. In the circles above it is the same: $r$ is less than $\sqrt{r^2 + \ell^2}$.
:::

That one track may give away the whole ride is an extreme case. In general a slope is a piece of information about a very small neighbourhood. A function has one at each place. And now we want to know what follows for the whole function.

:::answer 0
A first answer, however rough. **What does the derivative know about the function?**
:::

:::read R:dev.ana.deriv.mean-value.two-cameras | How does one calculate with slopes, and what do they force?
:::

# Counting with slopes
@ How often can $2^x + 5^x$ be equal to $3^x + 4^x$?

For $x = 0$ both sides are $2$, and for $x = 1$ both are $7$. For $x = 2$ one has $29$ and $25$. Is there another place, perhaps one with a minus sign, or a large one? One can look for a long time, and one can calculate as many values as one likes. The slope decides it in a few lines.

:::law Somewhere the slope is the average
Let $f$ be continuous from $a$ to $b$, where $a < b$, with a slope at each place between them. Then at some place strictly between $a$ and $b$ the slope is
$$\frac{f(b) - f(a)}{b - a}.$$
:::

*Why.* First let $f(a) = f(b)$. The function has [a greatest and a least value](Q:continuity) from $a$ to $b$. If both are equal to $f(a)$, it is constant, and the slope is $0$ everywhere. Otherwise one of the two is reached at a place $c$ between $a$ and $b$. There the slope is $0$. For with a slope $m > 0$ the values just to the right of $c$ would be greater than $f(c)$ and those just to the left would be less, and with $m < 0$ it would be the other way round. In general, subtract from $f$ the straight line that connects the two ends. Then the values at the ends are equal, and one has subtracted the average from the slope.

The case with equal values is Rolle's theorem. In a journey it is the turning point: who comes back to the same place must have stopped somewhere. We shall need it again and again in this form: *between two zeros of a function there is a zero of its slope*.

:::try four
Show that $2^x + 5^x = 3^x + 4^x$ holds only for $x = 0$ and for $x = 1$.
+++ A hint
Write the equation as $5^x - 4^x = 3^x - 2^x$, hold $x$, and look at the function $t^x$ of $t$.
+++ Ours
Hold $x$. The function $t^x$ of $t > 0$ has the slope $x\,t^{x-1}$. So there is a number $u$ between $4$ and $5$ with $5^x - 4^x = x\,u^{x-1}$, and a number $v$ between $2$ and $3$ with $3^x - 2^x = x\,v^{x-1}$. If the two differences are equal, then $x = 0$ or $u^{x-1} = v^{x-1}$. As $u > v > 0$, the latter is possible only for $x - 1 = 0$.
:::

Here one had to have an idea. But there is also a method that needs none, and it works for every sum of this kind.

:::piece terms
:::

*Choose the four numbers in front, and try to get as many zeros as possible.* With two terms one gets one zero at most, with three terms two, and with four terms three.

:::try terms-why
Let $c_1, \dots, c_n$ be numbers that are not zero, and $a_1 < a_2 < \dots < a_n$ positive numbers, with $n \ge 1$. Show that
$$c_1a_1^x + c_2a_2^x + \cdots + c_na_n^x = 0$$
for at most $n - 1$ numbers $x$.
+++ A hint
You may divide by something that is never zero. Then one of the terms is a constant.
+++ Another hint
If a function has $k$ zeros, its slope has at least $k - 1$.
+++ Ours
For $n = 1$ there is no zero, since $a_1^x$ is never $0$. Let the claim hold for $n - 1$ terms. Divide the sum by $a_1^x$. The zeros stay the same, and the function becomes
$$c_1 + c_2\Big(\frac{a_2}{a_1}\Big)^x + \cdots + c_n\Big(\frac{a_n}{a_1}\Big)^x .$$
In its slope the first term is gone. The others are multiplied by the numbers $\ln\frac{a_i}{a_1}$, which are positive. So the slope is a sum of $n - 1$ terms of the same kind, and it has at most $n - 2$ zeros. Between two neighbouring zeros of the function there is always one of the slope. So the function has at most $n - 1$ zeros.
:::

With $x = \ln t$ and $a_i = e^{\alpha_i}$ this becomes a theorem on powers. A sum of $n$ terms $c_it^{\alpha_i}$ with different exponents, not necessarily whole ones, is zero for at most $n - 1$ positive numbers $t$. So the equation $t^{1000} - 7t^{613} + 2 = 0$ has at most two positive solutions, whatever its degree says. If one also looks at the signs, one gets [the rule of Descartes](A:ring.roots.descartes).

:::try reach
Can this bound be improved? Show that for given $a_1 < \dots < a_n$ and any $n - 1$ different numbers $x_1, \dots, x_{n-1}$ there are numbers $c_1, \dots, c_n$, not all zero, so that the sum is zero exactly at $x_1, \dots, x_{n-1}$.
+++ A hint
How many conditions are there, and how many unknown numbers?
+++ Ours
The conditions "the sum is zero at $x_j$" are $n - 1$ linear equations for the $n$ unknown numbers $c_1, \dots, c_n$, all with $0$ on the right side. With fewer equations than unknowns there is always a solution in which not all unknowns are zero. Leave out the terms with $c_i = 0$. The others are at most $n$, so there are at most $n - 1$ zeros. So $x_1, \dots, x_{n-1}$ are all of them.
:::

This is remarkable. Nobody has calculated the numbers $c_i$, but one knows that there are no other zeros.

## Two curves that cannot meet often

The same thought helps if two quite different functions are compared. The graph of $e^x$ and a parabola: how often can they meet? One can draw a parabola through any three points of the graph that one likes. Can one hope for a fourth?

:::try meets
Let $p$ be a polynomial of the degree $d$. Show that $e^x = p(x)$ holds for at most $d + 1$ numbers $x$. Show also that for any $d + 1$ different numbers there is a polynomial of a degree of at most $d$ for which the equation holds just there.
+++ A hint
Take the slope of $e^x - p(x)$ so many times that nothing is left of $p$.
+++ Ours
If the function $g(x) = e^x - p(x)$ had $d + 2$ zeros, its slope would have at least $d + 1$, the slope of the slope at least $d$, and so on. After $d + 1$ steps there would be at least one zero left. But after $d + 1$ steps the polynomial is gone, and what remains is $e^x$, which has none.

For $d + 1$ different places there is a polynomial of a degree of at most $d$ that has given values there. Give it the values of $e^x$. Then the equation holds at these $d + 1$ places, and by the first part it holds nowhere else.
:::

Polynomials can follow a function closely on a short stretch and still leave it for ever afterwards.

# Whole for every whole number
@ For which $a$ are all powers $1^a, 2^a, 3^a, \dots$ whole numbers?

For $a = 0, 1, 2, \dots$ of course. Could there be others? The number $a$ need not be a fraction. For instance, there is a number $a$ between $1$ and $2$ with $2^a = 3$. But for this $a$, about $1.585$, one gets $3^a \approx 5.7$. Perhaps with some cleverly chosen $a$ all of them come out whole?

:::piece differences
:::

*Choose $a$, and look at the rows from top to bottom. Then go far out.* Below the row of the powers stand the differences of neighbours, then the differences of the differences, and so on. If $a$ is not a whole number, then in some row the numbers become smaller and smaller far out, but they do not become zero.

This is the whole idea. If all powers were whole, then all differences would be whole too. And a whole number that is very small is zero.

But why do the differences become small? One would have to know them all. The slope knows them. Write $\Delta f(x) = f(x+1) - f(x)$ for the first difference, $\Delta^2 f$ for the difference of the differences, and so on. And write $f^{(k)}$ for the function that one gets by taking the slope $k$ times.

:::try gap
Let $f$ have $k$ slopes one after the other for all $x > 0$, where $k \ge 1$. Show that for each $x > 0$ there is a number $u$ between $x$ and $x + k$ with
$$\Delta^k f(x) = f^{(k)}(u) .$$
+++ A hint
For $k = 1$ this is the theorem on the average. For larger $k$ apply what is known for $k - 1$ to the function $\Delta f$.
+++ Ours
For $k = 1$ there is a place $u$ between $x$ and $x + 1$ with $f(x+1) - f(x) = f'(u)$. Now let $k \ge 2$, and let the claim hold for $k - 1$. The function $g = \Delta f$ has $k - 1$ slopes one after the other, and $\Delta^k f(x) = \Delta^{k-1}g(x)$. So this is $g^{(k-1)}(w)$ for some $w$ between $x$ and $x + k - 1$. As $g(t) = f(t + 1) - f(t)$, it is
$$f^{(k-1)}(w + 1) - f^{(k-1)}(w) .$$
By the theorem on the average, this is $f^{(k)}(u)$ for some $u$ between $w$ and $w + 1$, so between $x$ and $x + k$.
:::

:::try whole
Let $a$ be a real number for which $n^a$ is a whole number for each $n = 1, 2, 3, \dots$ Show that $a$ is a whole number, and not negative.
+++ A hint
Take a whole number $k > a$. What is the slope of $x^a$, taken $k$ times? What does it do for large $x$?
+++ Ours
If $a$ were negative, $2^a$ would lie strictly between $0$ and $1$. So $a \ge 0$. Take a whole number $k > a$, and let $f(x) = x^a$. Then
$$f^{(k)}(x) = a(a-1)\cdots(a-k+1)\,x^{a-k} .$$
As $a - k < 0$, this comes as near to $0$ as one likes for large $x$. By the last question, $\Delta^k f(n)$ comes as near to $0$ as one likes too. But it is a whole number for each $n \ge 1$, since it is made of the whole numbers $n^a, (n+1)^a, \dots, (n+k)^a$ by adding and subtracting. So it is $0$ for all large $n$. For such an $n$ there is a place $u > n$ with $f^{(k)}(u) = 0$. As $u^{a-k}$ is not zero, one of the factors $a, a - 1, \dots, a - k + 1$ must be zero. So $a$ is one of the numbers $0, 1, \dots, k - 1$.
:::

We have used all whole numbers $n$ here, or at least all large ones. How few would be enough? If $2^a$, $3^a$ and $5^a$ are whole, then $a$ is whole. That is already a deep theorem, which Carl Ludwig Siegel knew, and which [belongs to the theorem of the six exponentials](https://en.wikipedia.org/wiki/Four_exponentials_conjecture). And if one knows it only of $2^a$ and $3^a$? Leonidas Alaoglu and Paul Erdős came across this question in 1944, and for a long time nobody could answer it. In December 2026 OpenAI published [a preprint written by a machine](https://github.com/openai/math/blob/main/CONTENTS.md) with a proof of a much more general conjecture. If it is right, two numbers are enough.

:::try slow
Let $f$ have a slope for all $x > 0$, and let this slope come as near to $0$ as one likes for large $x$. Suppose that $f(n)$ is a whole number for each $n = 1, 2, 3, \dots$ Show that $f(n)$ is the same for all large $n$. What does this say about $\sqrt n$?
+++ Ours
The difference $f(n+1) - f(n)$ is a whole number, and it is $f'(u)$ for some $u > n$. For all large $n$ it is less than $1$ in size, so it is $0$. So from some place on nothing changes any more. The slope $\frac1{2\sqrt x}$ of the square root becomes as small as one likes, but the root itself grows beyond every bound. So infinitely many of the numbers $\sqrt n$ are not whole. One knows this anyway. But in this way one sees it for $\ln n$, for $\sqrt[3]n$ and for $\sqrt n \cdot \ln n$ at the same time.
:::

## Whole polynomials

The rows of differences have another use. The polynomial $\frac{x(x+1)}2$ has fractions in front of its powers, and yet it is whole at each whole number. The same holds for $\frac{x^3 - x}6$. How does one find all polynomials of this kind?

Look at the numbers
$$\binom x0 = 1, \quad \binom x1 = x, \quad \binom x2 = \frac{x(x-1)}2, \quad \binom x3 = \frac{x(x-1)(x-2)}6, \quad \dots$$
For a whole number $x \ge 0$ they count something: in how many ways one can choose $k$ things out of $x$. So they are whole there.

:::try binomials
Let $p$ be a polynomial of the degree $d$ that has whole values at $0, 1, 2, \dots, d$. Show that
$$p(x) = c_0\binom x0 + c_1\binom x1 + \cdots + c_d\binom xd$$
with whole numbers $c_0, \dots, c_d$. So its values are whole at *every* whole number.
+++ A hint
What is the difference $\Delta$ of $\binom xk$? What are the values of all these functions at $x = 0$?
+++ Another hint
Take $c_k = \Delta^kp(0)$, and compare the two sides at $0, 1, \dots, d$.
+++ Ours
One has $\Delta\binom xk = \binom{x+1}k - \binom xk = \binom x{k-1}$ for $k \ge 1$, and $\Delta\binom x0 = 0$. At $x = 0$ all of them are $0$, except $\binom 00 = 1$. Put $c_k = \Delta^kp(0)$. This is made of $p(0), \dots, p(k)$ by adding and subtracting, so it is whole for $k \le d$.

Let $q(x)$ be the right side. Then $\Delta^kq(0) = c_k = \Delta^kp(0)$ for $k = 0, \dots, d$. From the numbers $\Delta^kp(0)$ one can calculate $p(0), p(1), \dots, p(d)$ back again, one after the other. So $p$ and $q$ agree at $d + 1$ places, and as both have at most the degree $d$, they are equal.

For whole numbers $x \ge 0$ the values $\binom xk$ are whole. For $x < 0$ they are whole too, since $\binom{x}{k} = (-1)^k\binom{k - x - 1}k$.
:::

:::answer 1
**What does the derivative know about the function?** So far it has said how often a function can be zero, and that small slopes leave no room for whole numbers. What did it need for this?
:::

# A curve made of lines
@ Can one know a curve only by its tangents?

Hammer nails into two edges of a board, from the corner on, one every centimetre, nine on each edge. Stretch a thread from the first nail on one edge to the last one on the other, from the second to the last but one, and so on. All threads are straight. Yet one sees a curve.

:::piece strings
:::

*Take more and more threads. Then look at the ladder.* The curve is not there. No thread runs along it. It appears because at each place some thread is the highest, and one sees where the threads end.

:::try street
Let the edges be the axes, and let a thread go from $a$ on the horizontal axis to $10 - a$ on the vertical one, for every number $a$ strictly between $0$ and $10$. Which height does the highest thread have above the place $x$, where $0 < x < 10$?
+++ A hint
The thread to $a$ has at the place $x \le a$ the height $(10 - a)\big(1 - \frac xa\big)$. For which $a$ is this greatest?
+++ Ours
The height is $10 - a - \frac{10x}a + x$. As a function of $a$ its slope is $-1 + \frac{10x}{a^2}$. This is positive for $a < \sqrt{10x}$ and negative for $a > \sqrt{10x}$. So the height is greatest for $a = \sqrt{10x}$, and this is a number between $x$ and $10$. The greatest height is
$$y = 10 + x - 2\sqrt{10x} = \big(\sqrt{10} - \sqrt x\big)^2 .$$
So the curve is $\sqrt x + \sqrt y = \sqrt{10}$. It is a part of a parabola that lies askew.
:::

At its highest place each thread touches the curve, and it is the tangent there. For the thread lies nowhere above the curve, and at one place it meets it.

:::try corner
A ladder of the length $\ell$ is carried round a right-angled corner, from a corridor with the width $p$ into one with the width $q$. It is held level, and we neglect its own width. How long can it be?
+++ A hint
Look at a line through the inner corner that ends at the two outer walls. How long is it, if it makes the angle $\theta$ with one of the corridors?
+++ Another hint
On the way round the corner, the ladder has to pass through every direction.
+++ Ours
A line through the inner corner at the angle $\theta$ to the second corridor has the length $\frac p{\cos\theta} + \frac q{\sin\theta}$ between the outer walls. On its way the ladder must take each direction between those of the two corridors. In the direction $\theta$ it has room only if it is not longer than this. So it can be at most as long as the shortest of these lines, and a ladder of this length can indeed slide round, with both ends at the outer walls.

The slope as a function of $\theta$ is $\frac{p\sin\theta}{\cos^2\theta} - \frac{q\cos\theta}{\sin^2\theta}$. It grows, and it is zero for $\tan^3\theta = \frac qp$. With $\tan\theta = \sqrt[3]{q/p}$ one gets
$$\ell = \big(p^{2/3} + q^{2/3}\big)^{3/2} .$$
For two corridors of one metre these are $2\sqrt2 \approx 2.83$ metres.
:::

The ladder of the length $1$ in the picture draws the curve $x^{2/3} + y^{2/3} = 1$ in the same way. If its ends slide along the two axes, it always stays below this curve and touches it.

## The list of tangents

Now start with a function $f$ on the whole line that is *convex* and has a slope everywhere. This means that the slope never falls. Then [the graph is nowhere below any of its tangents](A:ana.deriv.convex). For each slope $m$ that occurs, write down how deep below zero the tangent with this slope meets the vertical axis. If it touches at the place $x$, this depth is $mx - f(x)$, and since the graph is nowhere below the tangent, it is the greatest of all numbers $my - f(y)$. Write $f^*(m)$ for it.

So $f^*$ is a list. It says for each direction where the tangent lies, and no longer which point it touches. Has something been lost?

:::try back
Show that nothing has been lost: $f(x)$ is the greatest of all numbers $mx - f^*(m)$, where $m$ runs through the slopes that occur.
+++ Ours
By definition $f^*(m) \ge mx - f(x)$ for every $x$ and every $m$ that occurs, so $mx - f^*(m) \le f(x)$. For $m = f'(x)$ one has $f^*(m) = mx - f(x)$, so there it is equal. Hence $f(x)$ is the greatest of these numbers. And the way back is the same as the way there.
:::

This exchange is called the *Legendre transform*. It takes a curve made of points to a curve made of lines, and back. [For functions that need not have a slope](A:prob.deviations.legendre) one can do it as well.

:::try pairing
Which list belongs to $f(x) = \frac{x^2}2$? And which one to $f(x) = e^x$? In both cases, what does the inequality $mx \le f(x) + f^*(m)$ say?
+++ Ours
For $\frac{x^2}2$ the slope is $x$. So the tangent with the slope $m$ touches at $x = m$, and $f^*(m) = m^2 - \frac{m^2}2 = \frac{m^2}2$. The function is its own list. The inequality says $mx \le \frac{x^2}2 + \frac{m^2}2$, and this is $(x - m)^2 \ge 0$.

For $e^x$ the slopes are the positive numbers. The tangent with the slope $m$ touches at $x = \ln m$, and $f^*(m) = m\ln m - m$. The inequality says that $mx \le e^x + m\ln m - m$ for all $x$ and all $m > 0$. For $m = 1$ this is $1 + x \le e^x$.
:::

# How many places may one miss?
@ Can one climb a mountain although it is level almost everywhere?

If the slope of a function is $0$ at every place of a stretch, the function is constant there. This follows from the theorem on the average. Now suppose that somebody has not looked everywhere. At some places the slope is unknown, or there is none. Is the function constant all the same?

If it may jump, then one missed place is enough. So let it be continuous. If only finitely many places are missing, nothing can happen: between two neighbouring ones the function is constant, and it cannot jump at them. But what if infinitely many places are missing?

:::piece staircase
:::

*Go from stage to stage.* In each stage each rising piece is replaced by three: one that rises half as high, a level one, and another that rises by the other half. All three are equally long. The rising pieces become shorter and steeper. What remains in the end is a continuous function that rises from $0$ to $1$.

It is called the *devil's staircase*. It is constant on every level piece, so its slope is $0$ there. And the level pieces have the total length
$$\frac13 + \frac29 + \frac4{27} + \cdots = 1 .$$

So one can climb although the ground is level almost everywhere. One cannot conclude the growth of a function from its slope if one misses a set of places like this, even though its length is $0$. But which sets may one miss? Is it perhaps enough that they can be written in a list?

:::try exceptions
Let $f$ be continuous from $a$ to $b$, and let its slope be $0$ at all places in between, except perhaps at those of a list $x_1, x_2, x_3, \dots$ Show that $f(a) = f(b)$.
+++ A hint
Suppose that $f(a) < f(b)$. Subtract from $f$ a straight line that rises very slowly. Now the slope is negative outside the list, but the function still ends higher than it began.
+++ Another hint
Let $v$ be a height between the beginning and the end. Look at the *last* place at which this height is reached. What can the slope be there?
+++ Ours
Let $f(a) < f(b)$; otherwise take $-f$. Choose a number $c > 0$ so small that $g(x) = f(x) - c(x - a)$ still has $g(a) < g(b)$. Outside the list the slope of $g$ is $-c < 0$.

Let $v$ be a height strictly between $g(a)$ and $g(b)$. As $g$ skips no height, it reaches $v$, and by continuity there is a last place $z$ at which it does. After $z$ all values are greater than $v$, since $g(b) > v$. So the slope at $z$, if there is one, cannot be negative. Hence $z$ is in the list.

To different heights $v$ belong different places $z$. So the list would contain at least as many places as there are numbers between $g(a)$ and $g(b)$. But [these cannot be written in a list](Q:line-gaps).
:::

So a set of places that can be written in a list may be missed, as the set of all fractions, although the fractions are everywhere. The devil's staircase climbs on a set that is thinner in the sense of length, but larger in the sense of number.

:::try jumpless
Now let two continuous functions $f$ and $g$ be given, both with a slope at all places except those of a list. Outside the list $f' = g'$. What can one say about $f$ and $g$?
+++ Ours
The function $f - g$ is continuous, and its slope is $0$ outside the list. So on each piece from $a$ to $b$ it has the same value at both ends. Hence $f - g$ is constant. A continuous function is known up to a constant, if its slopes are known outside a list.
:::

## Everything at one place

One may also turn the question round. Suppose that one looks at one place only, but very exactly: at the slope, at the slope of the slope, and so on without end. Does one then know the function at least nearby?

:::try flat
Let $f(x) = e^{-1/x^2}$ for $x \ne 0$, and $f(0) = 0$. Show that all slopes $f'(0), f''(0), f'''(0), \dots$ exist and are $0$.
+++ A hint
Outside of $0$ each of the slopes is a polynomial in $\frac1x$, multiplied by $e^{-1/x^2}$.
+++ Another hint
For $u > 0$ and each $k$ one has $e^u > \frac{u^k}{k!}$.
+++ Ours
For $x \ne 0$ the slope is $\frac2{x^3}e^{-1/x^2}$. If one takes the slope of $P\big(\frac1x\big)e^{-1/x^2}$ with a polynomial $P$, one gets again an expression of this form. So this holds for all slopes outside of $0$.

Each such expression comes as near to $0$ as one likes if $x$ goes to $0$. For $e^{1/x^2} > \frac1{k!\,x^{2k}}$, so $\big|\frac1{x^j}e^{-1/x^2}\big| < k!\,|x|^{2k-j}$, and one may choose $k > j$.

Now go on step by step. Let $f^{(k)}(0) = 0$ be known; for $k = 0$ it is the definition. For $x \ne 0$ the quotient $\frac{f^{(k)}(x)}x$ is again such an expression. It comes as near to $0$ as one likes, and so $f^{(k+1)}(0) = 0$.
:::

So this function cannot be told from the constant $0$ at the place $0$, however exactly one looks. It is not $0$ at any other place. One place does not know what happens next to it, even if it knows all slopes. If one wants to conclude something, one needs slopes at many places.

A cyclist can use this. If the rear track is flat in this sense at the beginning and at the end of a piece as long as the bicycle, then the front track continues it without any seam, and the rear wheel can later run along the front track. Hence [a bicycle can leave a single track that is not straight](https://maa.org/programs/maa-awards/writing-awards/can-a-bicycle-create-a-unicycle-track), as if somebody had gone by on a unicycle.

# How fast must one go?
@ Somebody never goes far and never brakes hard. How fast can they be?

You sit in a carriage on a straight rail. The rail is $2$ metres long, one metre on each side of the middle. The motor and the brake are weak: in one second the speed can change by at most one metre per second. You ride to and fro for ever. How fast can you ever be?

:::piece ride
:::

*Press on the pieces of time to accelerate forwards, backwards, or not at all. Choose the start as well. Try to be as fast as possible in the middle of the ride, without leaving the rail.* If you are too fast, you cannot brake in time.

So a bound for the place and a bound for the change of the speed together give a bound for the speed. Is there one that cannot be improved?

:::law Between the place and the brake
Let $f$ have a slope everywhere on the line, let $|f(x)| \le 1$ for all $x$, and let $|f'(x) - f'(y)| \le |x - y|$ for all $x$ and $y$. Then $|f'(x)| \le \sqrt2$ for all $x$.
:::

:::try limit
Prove it.
+++ A hint
Let the speed at some moment be $v > 0$. Where are you at least after $h$ seconds, and where were you at most $h$ seconds before?
+++ Another hint
You get an inequality for each $h > 0$. Choose the best one.
+++ Ours
Let $f'(x) = v > 0$; for negative slopes take $-f$. For $s \ge 0$ one has $f'(x + s) \ge v - s$. So the function $f(x + s) - vs + \frac{s^2}2$ of $s$ has a slope that is never negative, and it does not fall. Hence
$$f(x + h) \ge f(x) + vh - \frac{h^2}2 .$$
In the same way $f(x - h) \le f(x) - vh + \frac{h^2}2$. The difference of the two places is at most $2$, so
$$2 \ge f(x+h) - f(x-h) \ge 2vh - h^2 ,$$
and $v \le \frac1h + \frac h2$ for each $h > 0$. For $h = \sqrt2$ this is $\sqrt2$.
:::

The bound is exact. Start at rest at one end, accelerate for $\sqrt2$ seconds, and you are in the middle with the speed $\sqrt2$. Then brake for $\sqrt2$ seconds, and you are at rest at the other end. Then ride back in the same way.

:::try halfline
The proof looks forwards and backwards in time. Now let the ride begin at the time $0$, and nobody knows what was before. Show that the speed can then be greater, but never greater than $2$.
+++ Ours
Let the speed at some moment be $v > 0$; otherwise exchange the two directions. Looking forwards only, one has $2 \ge f(x+h) - f(x) \ge vh - \frac{h^2}2$, so $v \le \frac2h + \frac h2$ for each $h > 0$. For $h = 2$ this is $2$.

The speed $2$ is possible. Begin at one end with the speed $2$ and brake at once. After $2$ seconds you have come $2 \cdot 2 - \frac{2^2}2 = 2$ metres far, and you are at rest at the other end. Stay there.
:::

Edmund Landau found both bounds. Andrey Kolmogorov answered the question for all higher slopes on the whole line. For a ride with a beginning [no such formula is known](https://en.wikipedia.org/wiki/Landau%E2%80%93Kolmogorov_inequality) for the general case.

:::try train
A train goes from one station to the next. The way is $1$ kilometre, it takes $1$ minute, and at both stations the train is at rest. Show that at some moment it gains or loses speed at a rate of at least $4$ kilometres per minute in a minute.
+++ A hint
Where is the train after half a minute, if it never accelerates so much?
+++ Ours
Let $f(t)$ be the place after $t$ minutes, and suppose that the slope of $f'$ is less than $4$ in size at every moment. Then $f'(t) < 4t$ for $t > 0$, and the function $2t^2 - f(t)$ grows. So $f\big(\frac12\big) < 2 \cdot \frac14 = \frac12$. Looking back from the second station, one finds in the same way that the train is less than $\frac12$ kilometre away from it after half a minute. Together this is less than $1$ kilometre.
:::

If one accelerates with $4$ for half a minute and then brakes with $4$, one just manages it.

:::answer 2
**What does the derivative know about the function?** What can one conclude from the slope at one place, at almost all places, at all places? And what from a bound for it?
:::

# The roots of the slope
@ Where does the slope of a polynomial vanish?

Between two zeros of a function on the line there is a zero of its slope. So much for the line. A polynomial has its zeros in the plane of the complex numbers. "Between" has no meaning there. Or has it?

:::piece roots
:::

*Pull the zeros of the polynomial, the full dots. The hollow ones are the zeros of its slope. Can you bring one of them out of the shaded figure?* The shaded figure is the smallest convex one that contains all zeros. The slope of a polynomial is calculated here with the same rules as on the line.

Begin on the line.

:::try between
A polynomial of the degree $n \ge 2$ has only real zeros, and exactly $n$ of them if one counts each as often as it occurs. Show that its slope has only real zeros too.
+++ A hint
Count: how many lie between different zeros, and how many at zeros that occur several times?
+++ Ours
Let the different zeros be $z_1 < \dots < z_r$, and let them occur $m_1, \dots, m_r$ times, with $m_1 + \dots + m_r = n$. At a zero that occurs $m$ times the polynomial is $(x - z)^mq(x)$, and its slope is $(x - z)^{m-1}\big(mq(x) + (x - z)q'(x)\big)$. So the slope has this zero at least $m - 1$ times. That makes $n - r$ zeros. And between two neighbouring ones of the $r$ zeros there is another, which makes $r - 1$. Together these are $n - 1$ real zeros. The slope has the degree $n - 1$, so there are no others.
:::

For the plane, Carl Friedrich Gauss had the right picture. Let each zero push with a force that becomes weaker in proportion to the distance. Then the zeros of the slope are the places where all forces balance. And such a place cannot lie outside, for there all forces push away to one side.

:::law The zeros of the slope lie inside
Let $p$ be a polynomial of the degree $n \ge 2$. Each zero of its slope $p'$ lies in the smallest convex figure that contains all zeros of $p$.
:::

:::try hull
Prove it.
+++ A hint
Let $p(z) = c(z - z_1)\cdots(z - z_n)$. What is $\frac{p'(z)}{p(z)}$?
+++ Another hint
One has $\frac1w = \frac{\bar w}{|w|^2}$.
+++ Ours
Let $p'(z) = 0$. If $z$ is one of the zeros of $p$, there is nothing to show. Otherwise divide by $p(z)$. The rule for products gives
$$0 = \frac{p'(z)}{p(z)} = \frac1{z - z_1} + \cdots + \frac1{z - z_n} .$$
Put $w_i = \frac1{|z - z_i|^2} > 0$. As $\frac1{z - z_i} = w_i\,\overline{(z - z_i)}$, one gets after taking conjugates
$$0 = w_1(z - z_1) + \cdots + w_n(z - z_n) .$$
So $z = \frac{w_1z_1 + \cdots + w_nz_n}{w_1 + \cdots + w_n}$. This is an average of the zeros with positive weights, and such an average lies in every convex figure that contains them.
:::

:::try centre
Show that the zeros of $p'$ have the same centre as those of $p$: the average of the $n$ zeros of $p$ is equal to the average of the $n - 1$ zeros of $p'$, where each is counted as often as it occurs.
+++ Ours
Let $p(z) = z^n + bz^{n-1} + \cdots$; a factor in front changes no zeros. If one multiplies out $(z - z_1)\cdots(z - z_n)$, one sees that $b = -(z_1 + \cdots + z_n)$. So the average of the zeros is $-\frac bn$. The slope is $nz^{n-1} + (n-1)bz^{n-2} + \cdots$. After dividing by $n$ the second number is $\frac{(n-1)b}n$. So the average of the $n - 1$ zeros is $-\frac1{n-1} \cdot \frac{(n-1)b}n = -\frac bn$.
:::

## The ellipse in the triangle

For a polynomial with three zeros that do not lie on a line there are two zeros of the slope inside the triangle. Where exactly? The answer is one of the most beautiful in this field. Draw the ellipse that touches each side of the triangle at its midpoint. There is exactly one. [Its two foci are the zeros of the slope](https://en.wikipedia.org/wiki/Marden%27s_theorem). This is known as Marden's theorem, though Jörg Siebeck had found it already in 1864.

If both foci fall together, the ellipse is a circle. This should happen for the triangle with three equal sides only. One can see this without ellipses.

:::try equal
Let $p$ have three different zeros. Show that $p'$ has only one zero, counted twice, exactly if the three zeros of $p$ are the corners of a triangle with equal sides.
+++ A hint
Let $w$ be the double zero of $p'$. What does $p'$ look like, and so what does $p$ look like?
+++ Ours
We may assume that $p(z) = z^3 + \cdots$. If $p'$ has only the zero $w$, then $p'(z) = 3(z - w)^2$, and so $p(z) = (z - w)^3 - d$ with some number $d$. As the zeros are different, $d \ne 0$. The three zeros are $w$ plus the three cube roots of $d$. These lie on a circle around $w$, at angles of $120°$. So they form a triangle with equal sides.

Conversely, let the three zeros form such a triangle with the centre $w$. Then $z - w$ takes on them three values that go into each other by turning through $120°$. So all three have the same cube $d$, and $p(z) = (z - w)^3 - d$. Its slope is $3(z - w)^2$.
:::

So the zeros of the slope are drawn towards the middle. How far can they stay away from a single zero of $p$? Blagovest Sendov asked this in 1959. Let all zeros lie in a disc of the radius $1$. Is there always, *near each zero*, at a distance of at most $1$, a zero of the slope? It was proved for small degrees, and Terence Tao proved it in 2020 for all degrees that are large enough. In August 2026 Lech Mazur published a proof for every degree that he had obtained with a machine. [Tao checked it, made it simpler and explained it](https://terrytao.wordpress.com/2026/08/12/a-digestion-of-the-proof-of-sendovs-conjecture/). The answer is yes.

# Your turn
@ What can one get from a slope that nobody has calculated?

You have the theorem on the average, the last place at which a height is reached, the subtraction of a line, the comparison of a function with another whose slope one knows, and the list of tangents. In each of the following problems you have to choose.

## Four problems

:::try cubic
**The third zero.** A polynomial of the degree three has three real zeros $a$, $b$ and $c$. Draw the tangent at the place in the middle between $a$ and $b$. Where does it meet the axis?
+++ A hint
Write the polynomial as $(x - a)(x - b)$ times something. What is the slope of the first factor in the middle?
+++ Ours
Exactly at $c$, whatever $a$ and $b$ are. Let $p(x) = k\,(x - a)(x - b)(x - c)$ with $k \ne 0$, and let $m = \frac{a+b}2$. The function $q(x) = k\,(x - a)(x - b)$ has the slope $0$ at $m$. So by the rule for products $p'(m) = q'(m)(m - c) + q(m) = q(m)$, while $p(m) = q(m)(m - c)$. The tangent has the height $q(m)(m - c) + q(m)(x - m) = q(m)(x - c)$ at the place $x$. For $x = c$ this is $0$. If $a \ne b$, then $q(m) \ne 0$, and it meets the axis nowhere else. For $a = b$ the tangent at $a$ is the axis itself.
:::

:::try signs
**Four numbers.** Let $f$ have three slopes one after the other at all places of the line, and let $f'''$ be continuous. Show that there is a place $x$ with $f(x) \cdot f'(x) \cdot f''(x) \cdot f'''(x) \ge 0$.
+++ A hint
Otherwise none of the four is ever zero, so each has always the same sign. You may replace $f(x)$ by $-f(x)$ and by $f(-x)$. What does this do to the signs?
+++ Another hint
Let $f''$ and $f'''$ be positive everywhere. What does $f'$ do far to the right?
+++ Ours
Suppose that the product is negative everywhere. Then none of the four functions is ever $0$, and as they are continuous, each has the same sign at all places. If $f$ is replaced by $-f$, all four signs change, and the product stays the same. If $f(x)$ is replaced by $f(-x)$, the signs of $f'$ and $f'''$ change, and the product stays negative too. So we may assume that $f'' > 0$ and then that $f''' > 0$.

Now $f''$ grows. So for $x \ge 0$ one has $f''(x) \ge f''(0) > 0$, and $f'$ grows at least as fast as a line that rises. So $f'$ becomes positive far to the right, and hence it is positive everywhere. As $f'$ grows too, $f$ grows at least as fast as a rising line, and $f$ is positive somewhere, so everywhere. Then the product is positive. This is a contradiction.
:::

:::try calm
**Calm in the end.** Let $f$ have a slope at all places of the line, and let $f(x) + f'(x)$ come as near to $0$ as one likes for large $x$. Show that $f(x)$ does so too.
+++ A hint
What is the slope of $e^xf(x)$?
+++ Ours
The slope of $e^xf(x)$ is $e^x\big(f(x) + f'(x)\big)$. Let $\varepsilon > 0$. For all $x$ from some $x_0$ on, $f(x) + f'(x)$ lies between $-\varepsilon$ and $\varepsilon$. So from there on $e^x\big(f(x) - \varepsilon\big)$ has a negative slope or the slope $0$ and does not grow, while $e^x\big(f(x) + \varepsilon\big)$ does not fall. Let $C$ be greater than the sizes of both at $x_0$. Then
$$-\varepsilon - Ce^{-x} \le f(x) \le \varepsilon + Ce^{-x}$$
for all $x \ge x_0$. For large $x$ the size of $f(x)$ is less than $2\varepsilon$.
:::

:::try itself
**Too fast.** Is there a function $f$ for the positive numbers, with positive values and a slope everywhere, that satisfies
$$f'(x) = f(f(x)) ?$$
+++ A hint
Suppose that there is one. Then its slope is positive, so $f$ grows. What does the slope do?
+++ Another hint
Show that $f(x) > x + 1$ for some $x$. Then compare $f(f(x))$ with $f(x + 1)$.
+++ Ours
No. Suppose that there is one. As $f(f(x)) > 0$, the slope is positive, and $f$ grows. So $f(f(x))$ grows too, and this is the slope. From $x = 1$ on the slope is at least $f'(1) > 0$, so $f(x)$ becomes as large as one likes. Then $f'(x) = f(f(x))$ also becomes as large as one likes. From some place on the slope is greater than $2$, and so $f(x) > x + 1$ for all large $x$.

For such an $x$ one has $f(f(x)) > f(x + 1)$, as $f$ grows. By the theorem on the average $f(x + 1) = f(x) + f'(u)$ with $u > x$, and $f'(u) \ge f'(x)$. Together
$$f'(x) = f(f(x)) > f(x + 1) \ge f(x) + f'(x) > f'(x) .$$
This is impossible.
:::

## Still open

**A shared zero with each slope.** Take a polynomial of the degree $n \ge 2$ that has a zero in common with $p'$, one with $p''$, and so on up to the slope number $n - 1$. For $(z - a)^n$ this holds, with the same zero $a$ each time. Are there any others? Eduardo Casas-Alvero asked this in 2001. It is known that there are none for infinitely many degrees, for example for all powers of primes. For the general case there have been several attempts, and [one of them says since November 2026 that it depends on a condition that is not proved](https://arxiv.org/abs/2501.09272). In December 2026 we found no proof that has been accepted.

**A product and one.** A sum of $t$ powers of $x$ has at most $t - 1$ positive zeros, however large the exponents are. Now take two such sums $f$ and $g$ with $t$ terms each, and look at $f \cdot g + 1$. If one multiplies out, one gets up to $t^2 + 1$ terms, so at most $t^2$ positive zeros. Is there really a function of this kind with so many? Or is a fixed multiple of $t$ enough? [The question is about ten years old](https://arxiv.org/abs/1205.1015), and it is simple to ask, and we found no answer to it. A good answer to a more general question of this kind would say something about how hard it is to calculate certain sums.

:::answer 3
**What does the derivative know about the function?** Answer for the last time. Say what one learns from the slope at one place, from the slopes at all places, and from a bound.
:::

:::ours
**Our answer.** The slope at one place says which straight line the function resembles nearby, and nothing about any other place. Even all higher slopes at one place do not decide what the function does next to it.

The slopes at all places of a stretch know the function up to a constant. One may even miss as many places as can be written in a list, if the function is continuous. But one may not miss every set of the length zero, as the devil's staircase shows.

The bridge between the two is one theorem: somewhere the slope is the average. It gives no place, and one does not need it. From it one gets how often a sum of powers can be zero, that $n^a$ is not always whole, and how fast one can be if one does not go far and cannot brake hard. Each time a question on values has become a question on slopes, and this one was simpler.

The slopes can also be taken as the thing itself. A convex curve is known by its tangents as well as by its points. And the zeros of a polynomial hold the zeros of its slope between them, also in the plane.
:::

:::found
- How to tell from two tracks which way a bicycle has gone, if both directions do not happen to fit
- That a sum of $n$ exponential functions has at most $n - 1$ zeros, and that this bound is reached
- That $e^x$ and a polynomial of the degree $d$ agree at most at $d + 1$ places
- That $n^a$ is a whole number for all $n = 1, 2, 3, \dots$ only if $a$ is a whole number that is not negative
- How a curve appears from its tangents, and that a convex function with a slope everywhere can be recovered from the list of its tangents
- That a continuous function whose slope is $0$ outside a list of places is constant, and that a set of the length zero can be too much to miss
- That all slopes at one place do not determine the function nearby
- That a bound for the place and one for the change of the speed give a bound for the speed, and which one is the best
- That the zeros of the slope of a polynomial lie in the smallest convex figure around its zeros
:::
