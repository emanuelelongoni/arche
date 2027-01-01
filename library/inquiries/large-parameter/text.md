title: The few that count
question: What is left when a number grows very large?
design: large-parameter
needs: powers, logarithm, sine and tangent, infinite series, derivative, integral, chance, vectors in the plane; complex numbers for the waves, Taylor's formula near the end
colour: #99264a
form: chapters

# The last one
@ How much of a long sum is in its last term?

Take the tenth powers of the numbers from $1$ to $10$ and add them up:
$$1^{10} + 2^{10} + 3^{10} + \dots + 10^{10} = 14\,914\,341\,925 .$$
The last term alone is $10\,000\,000\,000$. That is two thirds of the whole.

Now go on. Take $1^{100} + 2^{100} + \dots + 100^{100}$, a hundred numbers with the hundredth power. And then a thousand numbers with the thousandth power. The last term becomes monstrous. But there are also more and more others.

:::try guess
Which share of the sum has the last term if $n$ is very large? Nothing, one half, two thirds, everything? Write down a guess before you touch anything.
+++ Ours
It is a little less than two thirds, and it does not go to $0$ or to $1$. For $n = 100$ the share is $63.6$ per cent, for $n = 1000$ it is $63.25$ per cent. It comes to rest at $63.21\dots$ per cent. Which number is this?
:::

:::piece last
:::

*Change the numbers. How many of the last terms does one need for nine tenths of the sum?*

It is easier to see what happens if one divides everything by the last term. Count from the end: the last term becomes $1$, the one before it $\bigl(1 - \frac1n\bigr)^n$, the one before that $\bigl(1 - \frac2n\bigr)^n$.

:::try terms
What becomes of $\bigl(1 - \frac jn\bigr)^n$ for a fixed $j$ if $n$ grows? And what does this make you expect for the whole sum?
+++ A hint
Take the logarithm. For small $x$ the logarithm of $1 - x$ is nearly $-x$.
+++ Ours
$n\ln\bigl(1 - \frac jn\bigr)$ goes to $-j$, so the term goes to $e^{-j}$. One expects for the whole sum, divided by its last term,
$$1 + \frac1e + \frac1{e^2} + \frac1{e^3} + \dots = \frac1{1 - 1/e} = 1.58197\dots$$
The share of the last term is then $1 - \frac1e = 0.63212\dots$
:::

This is right, but it is not yet a proof. There are $n$ terms, and each of them is a little wrong. Many small errors can make a large one.

:::try whole
Show that $\frac{1^n + 2^n + \dots + n^n}{n^n}$ really goes to $\frac1{1 - 1/e}$.
+++ A hint
All the terms lie *below* their limits: $1 - x \le e^{-x}$ for every $x$.
+++ Another hint
Cut the sum after $J$ terms. The rest is at most $e^{-J} + e^{-J - 1} + \dots$, whatever $n$ is.
+++ Ours
From $1 - x \le e^{-x}$ we get $\bigl(1 - \frac jn\bigr)^n \le e^{-j}$ for $0 \le j < n$. So the sum is never larger than $\frac1{1 - 1/e}$.

Now choose a number $J$. The first $J$ terms, counted from the end, go to $1 + e^{-1} + \dots + e^{-(J - 1)}$, because they are finitely many. All the others together are between $0$ and $\frac{e^{-J}}{1 - 1/e}$, for every $n$. So for large $n$ the sum lies as near to $\frac1{1 - 1/e}$ as $\frac{2e^{-J}}{1 - 1/e}$, and we may choose $J$ as large as we like.
:::

Two things were needed: a few terms, each of which settles down, and a bound for the rest that does not care how large $n$ is. In the limit the last three terms have $1 - e^{-3} = 95$ per cent of the sum. With a thousand numbers these are three in a thousand.

:::try speeds
The number of terms and the power need not be equal. What is the share of the last term in $1^m + 2^m + \dots + n^m$ for large $n$ if

- the power $m$ stays the same,
- $m$ is $n^2$,
- $m$ is $cn$, with a fixed number $c > 0$?
+++ A hint
The term before the last one is $\bigl(1 - \frac1n\bigr)^m$ times the last.
+++ Ours
If $m$ stays the same, then for every fixed $j$ the term with $n - j$ is nearly as large as the last. So there are many of equal rights, and the share of the last one goes to $0$. The sum is about $\frac{n^{m + 1}}{m + 1}$, the area under $x^m$.

If $m = n^2$, the factor for $n - j$ is at most $e^{-jn}$. The last term has everything in the end.

If $m = cn$, the term with $n - j$ goes to $e^{-cj}$, and as before the share of the last one goes to $1 - e^{-c}$.
:::

So not the size of the last term decides, but *how fast the terms fall when one goes away from it*. If in one step the fall is by a fixed factor, a few terms carry the sum.

This is enough for a look at an old riddle. We know that $1 + 2 = 3$. Are there other whole numbers $k \ge 1$ and $m$ with
$$1^k + 2^k + \dots + (m - 1)^k = m^k \,?$$
Paul Erdős conjectured that there are none, and [this is not proved](https://mathworld.wolfram.com/Erdos-MoserEquation.html). But we can say at once where one would have to look.

:::try moser
Suppose that $1^k + 2^k + \dots + (m - 1)^k = m^k$. Show that $k < m\ln2$. Show also that for solutions with larger and larger $m$, if there were such, the quotient $\frac km$ would have to come nearer and nearer to $\ln2 = 0.693\dots$
+++ A hint
Divide by $m^k$, and write $c$ for $\frac km$. Compare the terms with $e^{-c}, e^{-2c}, e^{-3c}, \dots$
+++ Another hint
For which $c$ is $e^{-c} + e^{-2c} + e^{-3c} + \dots = 1$?
+++ Ours
Let $c = \frac km$. Dividing by $m^k$ we get $\bigl(1 - \frac1m\bigr)^k + \bigl(1 - \frac2m\bigr)^k + \dots = 1$. The terms are smaller than $e^{-c}, e^{-2c}, \dots$, so
$$1 < e^{-c} + e^{-2c} + \dots = \frac1{e^c - 1} .$$
Hence $e^c < 2$, and $k < m\ln2$.

Now fix a number $c' < \ln2$. For the power $c'm$ the sum divided by $m^{c'm}$ goes to $\frac1{e^{c'} - 1}$, as in the last task, and this is larger than $1$. For a smaller power it is larger still, since every fraction $1 - \frac jm$ lies between $0$ and $1$. So for large $m$ no power up to $c'm$ solves the equation, and $\frac km$ lies between $c'$ and $\ln2$.
:::

The two numbers $k$ and $m$ would thus have to give a very good fraction for $\ln2$. In 2009 this was pushed so far that a solution with $k \ge 2$ must have [more than a thousand million digits](https://arxiv.org/abs/0907.1356) in $m$.

:::answer 0
A first answer, however rough. **What is left when a number grows very large?**
:::

:::found
A sum with a large power hangs on its last few terms, if the terms fall by a fixed factor from one to the next. The rest must be small, by a bound that does not depend on $n$.
:::

# Friends with coins
@ And if the largest is in the middle?

Anna and Ben each throw a coin a hundred times and count the heads. Do they get the same number? The likeliest number is $50$, and everything near it happens too. Now let a third friend join, and a fourth.

:::try friends
Guess the chance that after $100$ throws each

- two friends have the same number of heads,
- three friends all have the same number,
- four friends all have the same number.
+++ Ours
For two it is $5.6$ per cent, once in $18$ tries. For three $0.37$ per cent, once in $273$. For four $0.025$ per cent, once in about $4000$. These numbers have a pattern, and we can find it without any formula for binomial numbers.
:::

Let $p_k$ be the chance that one person has $k$ heads in $n$ throws, for an even $n$. The largest is the one in the middle, $p_{n/2}$. Two friends have the same number with the chance $p_0^2 + p_1^2 + \dots + p_n^2$, three with the sum of the third powers. So once more we have a long sum. But now the largest term stands in the middle, and it falls to both sides.

:::try bell
How does $p_k$ fall as one goes away from the middle? Let $m = \frac n2$. Show that
$$\frac{p_{m + j}}{p_m} = \frac{m\,(m - 1)\cdots(m - j + 1)}{(m + 1)(m + 2)\cdots(m + j)}, \qquad \frac{p_{m + j}}{p_m} \le e^{-j^2/n} .$$
Then let $j$ grow with $n$, so that $\frac j{\sqrt n}$ goes to a number $x$. What does the quotient go to?
+++ A hint
$p_{k + 1}$ is $\frac{n - k}{k + 1}$ times $p_k$. Then compare the factors in pairs: $\frac{m - i + 1}{m + i} = 1 - \frac{2i - 1}{m + i}$.
+++ Another hint
The sum $1 + 3 + 5 + \dots + (2j - 1)$ is $j^2$.
+++ Ours
There are $\binom nk$ ways to get $k$ heads, so $p_{k + 1} = \frac{n - k}{k + 1}\,p_k$. Beginning in the middle and going $j$ steps we get the product.

Each factor is $1 - \frac{2i - 1}{m + i}$, and since $m + i \le 2m = n$, it is at most $1 - \frac{2i - 1}n \le e^{-(2i - 1)/n}$. The product is at most $e^{-(1 + 3 + \dots + (2j - 1))/n} = e^{-j^2/n}$.

If $\frac j{\sqrt n} \to x$, then all the numbers $\frac{2i - 1}{m + i}$ are small, of the size $\frac1{\sqrt n}$ at most, and $m + i$ is nearly $m$. So the logarithm of the product is $-\frac{j^2}m$ up to an error that goes to $0$, and $\frac{j^2}m = \frac{2j^2}n \to 2x^2$. The quotient goes to $e^{-2x^2}$.
:::

There is the bell. In the first sum one step made a difference. Here one step makes hardly any: one has to go about $\sqrt n$ steps before the chance has clearly fallen. So about $\sqrt n$ terms count. For a hundred throws this is ten, for a million throws a thousand.

How large is the highest chance $p_m$? It has to be such that the sum of all $p_k$ is $1$. Nothing more is needed!

:::try height
Show that $\sqrt n\,p_{n/2} \to \sqrt{\frac2\pi}$ for even $n \to \infty$. You may use that [the area under $e^{-x^2}$ is $\sqrt\pi$](A:ana.integral.gaussian).
+++ A hint
Draw the quotients $\frac{p_{m + j}}{p_m}$ as columns of the width $\frac1{\sqrt n}$ over the places $\frac j{\sqrt n}$. What is their whole area? What curve do they come near to?
+++ Ours
The columns have together the area $\frac1{\sqrt n}\cdot\frac1{p_m}$, because all $p_k$ together are $1$. Draw each column from its place towards the middle. The one in the middle stands apart, and its area $\frac1{\sqrt n}$ goes to $0$. All others lie below the curve $e^{-x^2}$, by the bound of the last task. So the far parts are small, whatever $n$ is. In the near part the heights go to $e^{-2x^2}$. On each side they only fall, and so does this continuous curve, so they come near to it everywhere at once, and the area goes to the area under it. Together
$$\frac1{\sqrt n\,p_m} \to \int_{-\infty}^\infty e^{-2x^2}\,dx = \sqrt{\frac\pi2} .$$
:::

This is the same proof as for the last term of the first sum. A few places settle down, and the rest has a bound that does not depend on $n$. Only the scale is new: a column for each number, but squeezed by $\sqrt n$.

:::try many
Now let $r$ friends throw $n$ times each. Show that for large even $n$ the chance that they all have the same number of heads is about
$$\Bigl(\frac2{\pi n}\Bigr)^{r/2}\sqrt{\frac{\pi n}{2r}} .$$
For two friends this is $\frac1{\sqrt{\pi n}}$, and for three it is $\frac2{\sqrt3\,\pi n}$.
+++ A hint
It is the sum of the $p_k^r$. What does the bell $e^{-2x^2}$ become if one takes its $r$th power?
+++ Ours
Divide by $p_m^r$. The quotients come near to $e^{-2rx^2}$, on the same scale $\sqrt n$, and with the same bound to the power $r$. So the sum of the $p_k^r$ is about $p_m^r\,\sqrt n\int e^{-2rx^2}\,dx = p_m^r\sqrt{\frac{\pi n}{2r}}$, and $p_m$ is about $\sqrt{\frac2{\pi n}}$. For $n = 100$ this gives $0.0564$, $0.00368$ and $0.000254$ for two, three and four friends. The exact values are $0.0563$, $0.00366$ and $0.000253$.
:::

A sum of this kind is the *height* of its top times its *width*. How wide the top is, one reads off from the fall. If the logarithm falls by $\lambda|t|$, the width is of the size $\frac1\lambda$. If it falls by $\lambda t^2$, it is of the size $\frac1{\sqrt\lambda}$. For integrals with a smooth function in the exponent this is [Laplace's method](A:ana.asymptotics.laplace).

:::read R:dev.ana.asymptotics.laplace.copy-of-a-copy | Which place wins?
There a wide lamp that is a little less bright competes with a narrow bright one, and one sees when it loses. The proof for integrals is there too.
:::

And now let the friends never stop. They throw together, again and again, and after each round they compare. From time to time they all have the same number of heads. Will this go on for ever?

:::piece friends
:::

*Each line is one group of friends. A mark is a round after which all in the group have the same number of heads. The scale at the bottom shrinks: each step is ten times as many rounds.*

:::try again
Let $f$ be the chance that a group, which begins with equal numbers, will at some time have equal numbers again. Show: the number of times at which this happens is on average $f + f^2 + f^3 + \dots$ And this average is also the sum of the chances for each single round. What follows for two, three and four friends?
+++ A hint
When they are equal, the past is forgotten. Only the differences matter, and all differences are $0$ again.
+++ Another hint
$1 + \frac12 + \frac13 + \dots$ grows without end. What about $1 + \frac1{2^{3/2}} + \frac1{3^{3/2}} + \dots$?
+++ Ours
After each meeting everything begins anew. So the chance that there are at least $j$ meetings is $f^j$, and the average number of meetings is $f + f^2 + f^3 + \dots$

The same average is the sum over all rounds $n$ of the chance to be equal after round $n$. For two friends these chances are about $\frac1{\sqrt{\pi n}}$ and for three about $0.37 \cdot \frac1n$, at least for even $n$. Both sums grow without end. But if $f$ were smaller than $1$, the sum $f + f^2 + \dots$ would be finite. So $f = 1$: *two friends, and three friends too, will certainly be equal again and again, for ever.*

For four friends the sum of the $p_k^4$ is at most the third power of the largest $p_k$, because all $p_k$ together are $1$. The largest is at most a constant times $\frac1{\sqrt n}$, and for odd $n$ it is not larger than for $n - 1$. So the chances are at most a constant times $n^{-3/2}$, and such numbers have a finite sum. So $f < 1$, and the chance for infinitely many meetings is smaller than every $f^j$, that is $0$. *With four friends it ends some day.*
:::

By calculation the average number of meetings of four friends is about $0.49$. So $\frac f{1 - f} \approx 0.49$, and $f$ is about one third. So two times out of three, four friends who begin to throw will not be equal after any round, not once in all eternity. The [same border](A:prob.finite.polya) lies between a walk in the plane, which always comes home, and a walk in space, which need not.

:::found
The sum is height times width, and the height comes from the whole being $1$. If the top is round, about $\sqrt n$ terms carry the sum. One factor $\sqrt n$ more or less decides whether something happens for ever.
:::

# The average that nobody has
@ Is the place that counts the place where most things happen?

You are offered a game. You begin with one coin of gold. In each round a fair coin is thrown. With heads your money is multiplied by $1.5$, with tails by $0.6$. On average it is multiplied by $\frac{1.5 + 0.6}2 = 1.05$. Five per cent in each round, how nice! After $100$ rounds this makes $1.05^{100}$, more than $131$ coins on average.

:::try typical
You play $100$ rounds and get exactly as many heads as tails. How much do you have? And what will happen to nearly everybody who plays long enough?
+++ A hint
One heads and one tails together: $1.5 \cdot 0.6 = 0.9$.
+++ Ours
You have $0.9^{50} = 0.005$ coins. Nearly everything is lost.

In a long game nearly everybody has nearly as many heads as tails: by the [law of large numbers](A:prob.finite.markov-chebyshev) the share of heads is, with a chance that goes to $1$, as near to one half as we like. With the share $s$ the money is $(1.5^s \cdot 0.6^{1 - s})^n$. For $s = \frac12$ the bracket is $\sqrt{0.9} = 0.9487$, and for $s$ near enough to $\frac12$ it stays below $0.95$. So with a chance that goes to $1$ you have less than $0.95^n$, and this goes to $0$.
:::

Both are true. The average grows by five per cent in each round, for ever, and nearly everybody is ruined. Who, then, has all the money?

:::piece money
:::

*Above: how many people get how many heads. Below: how much of the calculated average comes from them. Move the border.*

:::try holders
Take a crowd as large as you like. Which share of all the money is held by those with exactly $k$ heads in $n$ rounds, if everything happens as often as its chance says? Write it as the chance for something else.
+++ A hint
They are the share $\binom nk\frac1{2^n}$ of the people, and each of them has $1.5^k\,0.6^{n - k}$. Divide by the average $1.05^n$.
+++ Another hint
$\frac{0.75}{1.05} = \frac57$ and $\frac{0.3}{1.05} = \frac27$.
+++ Ours
Their share of the money is
$$\binom nk\frac{0.75^k\;0.3^{\,n - k}}{1.05^n} = \binom nk\Bigl(\frac57\Bigr)^k\Bigl(\frac27\Bigr)^{n - k} .$$
This is the chance that a *bent* coin, which shows heads five times out of seven, shows heads $k$ times in $n$ throws. So by the law of large numbers, in such a crowd nearly all the money is with those who had heads in about $\frac57$ of the rounds, that is in $71.4$ per cent.
:::

The question "what do most people have?" leads to the place $\frac12$, the question "how large is the average?" to the place $\frac57$. *The same throws, two questions, two tops.* The weight $1.5^k\,0.6^{n - k}$ has moved the top. After $100$ rounds, in a large enough crowd, the richest hundredth of the people, those with at least $62$ heads, hold $98$ per cent of everything.

:::try crowd
A computer lets everybody on Earth play $1000$ rounds, eight thousand million people, and takes the average. The calculated average is $1.05^{1000}$, about $1.5 \cdot 10^{21}$. By calculation the chance for more than $620$ heads is about $10^{-14}$. And of the average $1.05^{1000}$ less than the $10^{-10}$th part comes from people with at most $620$ heads. What will the computer probably find?
+++ Ours
The chance that anybody at all has more than $620$ heads is at most $8 \cdot 10^9 \cdot 10^{-14}$, less than one in ten thousand. So we may be nearly sure that the whole crowd consists of people with at most $620$ heads. What such people have is, on average over many such crowds, less than $1.05^{1000} \cdot 10^{-10}$ for each. The computer will thus find something that is too small, very probably by a factor of many millions.

To meet one player with $\frac57$ of $n$ heads one needs about $e^{0.095\,n}$ people, up to a factor that grows only like a power of $n$. For $n = 1000$ this is a number with $42$ digits.
:::

The average is a true statement about a crowd that is large enough. No crowd in the world is large enough here. An average that hangs on a few cannot be found by looking at many, unless the few are among them.

And a cautious player can do better. Nobody forces you to put everything into the game.

:::try quarter
In each round you put only the part $x$ of your money into the game and keep the rest. For which $x$ does the money of nearly everybody grow fastest? Does it grow at all?
+++ A hint
With heads your money is multiplied by $1 + \frac x2$, with tails by $1 - \frac{2x}5$. What counts for nearly everybody is the product of the two.
+++ Ours
The product is $\bigl(1 + \frac x2\bigr)\bigl(1 - \frac{2x}5\bigr) = 1 + \frac x{10} - \frac{x^2}5$. It is largest for $x = \frac14$, and there it is $1.0125$. So with one quarter in the game nearly everybody becomes rich in the long run, by about $0.6$ per cent in each round. With more than one half, the product is below $1$, and nearly everybody is ruined.

The average grows by $5$ per cent times $x$. It would advise you to put in everything.
:::

:::answer 1
Once more. **What is left when a number grows very large?**
:::

:::found
What is left depends on what is asked. A weight that also has a large power in it moves the top, away from where most things happen. Then a few rare cases carry the whole, and samples do not show them.
:::

# Light in the shadow
@ What is left if the parts can point in all directions?

In 1818 the French Academy held a competition about the nature of light. Augustin Fresnel sent in a theory of waves. Siméon Poisson, one of the judges, did not believe in waves. He calculated something absurd from Fresnel's theory: behind a small round disc, *exactly in the middle of its shadow*, there must be a bright point, as if the disc were not there. François Arago took a metal disc of two millimetres, fixed it with wax to a glass plate, and looked. [The point was there.](https://en.wikipedia.org/wiki/Arago_spot)

Where does it come from? A wave that arrives at a place has a strength and a phase. So draw it as an arrow: the length is the strength, the direction is the phase, that is, how far the wave has got in its swing. If a way is longer by one wavelength, the arrow is turned once round. If two waves come together, put the arrows one after the other. The brightness is the square of the length from the beginning to the end.

Let light come straight from far away and pass the plane of the disc. Every point of this plane which is free sends a small wave to the middle of the screen. A point at the distance $r$ from the axis has a longer way there, by about $\frac{r^2}{2z}$, where $z$ is the distance of the screen. So its arrow is turned, by an angle that is proportional to $r^2$. And a thin ring from $r$ to $r + dr$ has the area $2\pi r\,dr = \pi\,d(r^2)$. So in the variable $s = r^2$ all is even: *equal steps in $s$ give arrows of equal length, and each is turned by the same angle against the one before.*

:::try circle
What figure does such a chain of arrows draw? The arrows belong to $s$ from $R^2$ to infinity, where $R$ is the radius of the disc. In truth they also become slowly shorter, because the way gets longer and more slanted. What does the chain do then, and how far is its end from its beginning? How does this depend on $R$?
+++ A hint
If you walk with a constant speed and turn at a constant rate, you walk in a circle.
+++ Another hint
A complex number is an arrow, and $e^{ias}$ is an arrow of length $1$, turned by the angle $as$. Let it become shorter: with $e^{(ia - \epsilon)s}$ for a tiny $\epsilon > 0$ you can calculate the integral from $R^2$ to infinity.
+++ Ours
With arrows of equal length the chain runs round a circle for ever. If they become slowly shorter, it winds inwards and ends at the middle of the circle. So the end is about one radius away from the beginning. By calculation
$$\int_{R^2}^\infty e^{(ia - \epsilon)s}\,ds = \frac{e^{(ia - \epsilon)R^2}}{\epsilon - ia} .$$
For small $\epsilon$ the length is nearly $\frac1a$. It *does not depend on $R$*. A larger disc only turns the result, because the chain begins in another direction. And $R = 0$ is allowed: this is the case without a disc.
:::

:::piece spot
:::

*Make the disc larger. The chain begins later, but its end is always one radius of the circle away.*

So Poisson was right to calculate and wrong not to believe it. The middle of the shadow is as bright as if there were no disc, as long as the disc is small compared with its distance from the screen and its rim is round enough.

Look at which parts of the light have done this. The far rings cancel one another. Of the whole infinite plane only the *beginning* of the chain is left, the light that passes close to the rim of the disc. And without the disc? Then the chain begins at the axis, at $s = 0$. That is also an end: there are no rings with a radius smaller than nothing.

:::try hole
Turn it round. Take a large wall with a round hole and make the hole larger, beginning with nothing. How does the brightness in the middle of the screen change? How bright can it become, compared with no wall at all?
+++ Ours
The chain goes round the circle once, and again, and again, from $s = 0$ to $s = R^2$. After half a turn the end is opposite the beginning, at the distance of a whole diameter. That is twice as far as the middle of the circle, so the brightness is *four times* that of the free light. After a full turn the end is back at the beginning, and the middle is dark. So from the half turn on, a larger hole at first makes the middle darker!
:::

A hole of the right size is brighter than no wall. Half a turn is reached when the way of the rim is longer by half a wavelength $L$, that is $\frac{r^2}{2z} = \frac L2$. So the borders of the half turns are at the radii
$$r = \sqrt{Lz},\ \sqrt{2Lz},\ \sqrt{3Lz},\ \dots$$
For green light with $L = 0.0005$ millimetres and a screen at the distance of one metre these are $0.71$, $1$, $1.22$ millimetres.

:::try rings
Each second ring between these radii turns its half circle back. Cover these rings with black, and leave $N$ of the others open, beginning with the disc in the middle. Everything further out is covered too. How bright does the middle become?
+++ Ours
The open rings give half circles which all begin in the same direction. So the chain is a row of $N$ half circles one after the other, and each brings us one diameter further. The end is $2N$ radii away, and the brightness is $4N^2$ times that of the free light. For ten open rings it is $400$ times as bright, though we have only taken light away. A black and white picture of rings gathers the light like a lens.
:::

:::piece rings
:::

*Leave more and more regions open, and see what the chain does.*

Such a picture of rings is used for [X-rays](https://en.wikipedia.org/wiki/Zone_plate), which hardly any glass can bend. What we take away here is just what cancels.

In general a chain does not turn evenly. The angle is $\lambda\varphi(t)$ with a large number $\lambda$, and where the slope $\varphi'$ is not $0$, the arrows turn quickly and the chain winds itself up.

:::law Where nothing stands still
Let $\varphi$ be twice continuously differentiable on $[a, b]$, with $\varphi'(t) \ne 0$ everywhere, and let $g$ be continuously differentiable. Then there is a number $C$ with
$$\Bigl|\int_a^b g(t)\,e^{i\lambda\varphi(t)}\,dt\Bigr| \le \frac C\lambda \quad \text{for all } \lambda > 0 .$$
And up to an error that is small compared with $\frac1\lambda$, the integral is $\frac1{i\lambda}\Bigl(\frac{g(b)}{\varphi'(b)}\,e^{i\lambda\varphi(b)} - \frac{g(a)}{\varphi'(a)}\,e^{i\lambda\varphi(a)}\Bigr)$. Only the two ends are left.
:::

:::try parts
Prove it.
+++ A hint
$e^{i\lambda\varphi}$ is the derivative of itself, up to a factor: $\bigl(e^{i\lambda\varphi}\bigr)' = i\lambda\varphi'e^{i\lambda\varphi}$. Integrate by parts.
+++ Another hint
What is left is again an integral of the same kind, with the function $h = \bigl(\frac g{\varphi'}\bigr)'$, which is only continuous. Replace $h$ by a function that you can differentiate and that differs from $h$ by at most $\epsilon$.
+++ Ours
Put $q = \frac g{\varphi'}$. It is continuously differentiable, and
$$\int_a^b g\,e^{i\lambda\varphi}\,dt = \int_a^b \frac q{i\lambda}\bigl(e^{i\lambda\varphi}\bigr)'\,dt = \frac1{i\lambda}\Bigl[q\,e^{i\lambda\varphi}\Bigr]_a^b - \frac1{i\lambda}\int_a^b q'\,e^{i\lambda\varphi}\,dt .$$
The first part is the one in the law. The second is at most $\frac1\lambda\int_a^b|q'|\,dt$, and this proves the bound.

It remains to see that $\int_a^b q'\,e^{i\lambda\varphi}\,dt$ goes to $0$. For a given $\epsilon > 0$ there is a polynomial $h$ with $|q' - h| \le \epsilon$ on $[a, b]$. With $h$ in place of $q'$ the integral is at most $\frac{C'}\lambda$, by what we have just proved, and the exchange costs at most $\epsilon(b - a)$. So for large $\lambda$ it is smaller than $2\epsilon(b - a)$.
:::

And where the slope *is* $0$? There the arrows turn slowly, and for a while they all point nearly the same way. Such a place counts more than an end.

:::try mirror
A lamp and an eye are above a long flat mirror, both at the height $h$, at the distance $d$ from each other. Each point of the mirror sends light from the lamp to the eye. Take one line on the mirror, below the two. Which of its points count? And why do we see the lamp in *one* place?
+++ A hint
How long is the way over the point $x$? Where does its length stand still?
+++ Ours
The way has the length $\sqrt{h^2 + x^2} + \sqrt{h^2 + (d - x)^2}$. Its derivative is
$$\frac x{\sqrt{h^2 + x^2}} - \frac{d - x}{\sqrt{h^2 + (d - x)^2}} .$$
The two fractions are the sines of the angles against the upright line, and the first grows with $x$ while the second falls. So the derivative is $0$ at one place only, $x = \frac d2$, where the two angles are equal. All other points send arrows that turn quickly from one to the next, and cancel their neighbours. The ends of the mirror remain, but they are weaker.

So the light has never heard of the rule that the angles must be equal. It goes all ways, and of the others hardly anything is left.
:::

How wide is such a place? Near it the angle grows like $\lambda x^2$, so the arrows point in similar directions as long as $\lambda x^2$ is of the size $1$. The width is $\frac1{\sqrt\lambda}$ once more, as for the coins. In the exact formula there is [the same root and one more factor](A:ana.asymptotics.stationary-phase), a turn by $45$ degrees.

:::read R:dev.ana.asymptotics.stationary-phase.thirteen-metres | What is left when almost everything cancels?
There you walk the chain on foot, turning faster and faster, and find the root and the $45$ degrees.
:::

:::found
If the parts turn, being long does not help an arrow if its neighbours cancel it. What wins is where the turning begins or ends and, more strongly, where it stands still. One can also help it, by covering what cancels.
:::

# The angle of the duck
@ And if the place of standstill depends on where I am?

A duck swims over a calm lake. Behind it the water is in motion, in a wedge with two sharp arms. Now watch a swan, and then a barge: larger, faster, with other waves. But hold up two pencils and measure the wedge. The angle is the same.

Two facts about waves are needed. In deep water a wave with the length $L$ has crests that move with the speed $c = \sqrt{\frac{gL}{2\pi}}$. Here $g$ is the acceleration of fall, and the waves are longer than a few centimetres. (On shorter ones the skin of the water pulls more than its weight.) So long waves are faster. And this is the only thing about water that we shall use. The second fact is a consequence, and it is strange.

:::try half
Write a wave with the phase $kx - \omega t$. Here $k = \frac{2\pi}L$ says how fast the phase turns along the way, and $\omega$ how fast it turns in time at one place. The crests then have the speed $\frac\omega k = c$, and so $\omega = \sqrt{gk}$. A stone falls at the place $0$ and makes waves of *all* lengths. You stand at the place $x$ at the time $t$. Which $k$ do you see? How fast must you run in order to see always the same $k$, compared with the crests of this wave?
+++ A hint
All waves arrive at your place at once, one arrow for each $k$. Which arrows do not cancel?
+++ Another hint
Look for the $k$ at which $kx - \omega(k)\,t$ stands still.
+++ Ours
The arrows of neighbouring $k$ agree where the derivative of $kx - \omega(k)\,t$ with respect to $k$ is $0$, that is $x = \omega'(k)\,t$. So you see this $k$ if you run with the speed $\omega'(k)$. From $\omega^2 = gk$ we get $2\omega\omega' = g$, so
$$\omega' = \frac g{2\omega} = \frac12 \cdot \frac\omega k .$$
The crests have the speed $\frac\omega k$. *You must run half as fast as the crests.* And from $x = \omega't = \frac12\sqrt{\frac gk}\;t$ we get the wave at your place, $k = \frac{gt^2}{4x^2}$.
:::

One can see it if a large stone falls into a deep pond: the crests run forward through the ring and vanish at its front. A group of waves carries its place with half the speed of its crests.

Now the duck. It swims with the constant speed $V$, and at each moment it makes waves of all lengths in all directions. Look at the crests that run at the angle $\theta$ to the way of the duck. Those from now must fit those from a moment ago, or they cancel. They fit if the crests keep up with the duck. In one second the duck swims the way $V$, and in the direction $\theta$ this is only $V\cos\theta$. So
$$c = V\cos\theta .$$
Each direction has its own speed, and thus its own length of wave.

:::try circles
The duck was at the point $P$ some time ago, and has swum the distance $D$ since then. Where are now all the waves that it made at $P$? Show that they lie on a circle, and find it.
+++ A hint
In the direction $\theta$ the crests would have come as far as $D\cos\theta$. But the wave itself has come only half as far.
+++ Another hint
Where do all points lie which one reaches from $P$ by going $D\cos\theta$ in the direction $\theta$? Think of a right angle over a diameter.
+++ Ours
If one goes from $P$ in the direction $\theta$ by $D\cos\theta$, one ends at the foot of the perpendicular from the duck. All these points see the way from $P$ to the duck under a right angle, so they lie on the circle over this way as a diameter. The waves have gone half as far. So they lie on a circle of half the size, over the *first half* of the way from $P$ to the duck. Its radius is $\frac D4$, and its middle is $\frac34D$ behind the duck.
:::

:::try angle
Draw these circles for all points $P$ behind the duck. Which part of the lake do they cover? What angle does it have?
+++ A hint
Draw the line from the duck that touches a circle.
+++ Ours
The circle for the distance $D$ has the radius $\frac D4$, and its middle is $\frac34D$ away from the duck. A line from the duck that touches it makes an angle $\alpha$ with the way, and
$$\sin\alpha = \frac{D/4}{3D/4} = \frac13 .$$
Here $D$ has gone. All circles lie in the same wedge, with $\alpha = 19.47\dots$ degrees to each side. Each half line from the duck inside the wedge meets such a circle, and $D$ can have every size. So each point inside the wedge lies on at least one of them. The speed $V$ has gone too, and so has the acceleration of fall. *On the moon it would be the same angle.*
:::

:::try two
Inside the wedge, how many of the waves of the duck does one see at one place? And on its border?
+++ A hint
The place lies at the angle $\beta$ behind the duck. Show first that a wave with the direction $\theta$ lies in the direction $\tan\beta = \frac{\tan\theta}{1 + 2\tan^2\theta}$.
+++ Ours
From $P$ the wave has gone $\frac D2\cos\theta$. So it is $\frac D2\cos\theta\sin\theta$ to the side, and $D - \frac D2\cos^2\theta$ behind the duck. The quotient is
$$\tan\beta = \frac{\cos\theta\sin\theta}{2 - \cos^2\theta} = \frac u{1 + 2u^2}, \qquad u = \tan\theta .$$
For a given $\beta > 0$ this is a quadratic equation, $2u^2\tan\beta - u + \tan\beta = 0$. It has two solutions if $8\tan^2\beta < 1$, one if $8\tan^2\beta = 1$, and none beyond. And $\tan\beta = \frac1{\sqrt8}$ is again the angle with the sine $\frac13$.

So inside there are two: a long wave whose crests lie across the way, and a short one whose crests run outwards. On the border they become one, with $u = \frac1{\sqrt2}$, that is $\theta = 35.3$ degrees. Outside there is none. And exactly behind the duck, for $\beta = 0$, only the long wave is left.
:::

:::piece duck
:::

*Move your place on the lake. The thick lines are the crests that pass there.*

At each place on the lake the waves of all lengths and all moments come together, as arrows. Inside the wedge they stand still for two waves. Outside they stand still nowhere, and the lake is calm there. And why are the *arms* so clearly to be seen, more than the inside? Because on the border two places of standstill have met.

:::try third
At a usual place of standstill the angle of the arrows grows like $\lambda x^2$. If two such places meet, it grows like $\lambda x^3$. How wide is the region in which the arrows agree, in the two cases? Which of the two is larger, and by what factor, for $\lambda = 1000$?
+++ Ours
It ends where the angle has the size $1$. This gives $x = \lambda^{-1/2}$ in the first case and $x = \lambda^{-1/3}$ in the second. For $\lambda = 1000$ these are about $0.03$ and $0.1$. The factor is $\lambda^{1/6}$, here about $3$. So near the border the waves are higher, and the further away from the duck, where more waves lie between, the clearer this becomes.
:::

The first to calculate the wedge was Lord Kelvin, and he published it [in 1887](https://en.wikipedia.org/wiki/Kelvin_wake_pattern). The same meeting of two places makes [the bright border of the rainbow](R:dev.ana.asymptotics.airy.inside-the-rainbow).

:::try same
Sound in the air has the same speed $c$ for all lengths of wave. An aeroplane flies faster, with the speed $V > c$. Draw the circles for this case. What angle does the wedge have now?
+++ A hint
If $\omega = ck$, the place of a wave moves as fast as its crests.
+++ Ours
Now $\omega' = c$, so there is no half. What was sent out at $P$ lies now on the circle round $P$ with the radius $\frac cVD$. The line from the plane that touches it has the angle with
$$\sin\alpha = \frac cV .$$
All waves fit together only in *one* direction, with $\cos\theta = \frac cV$. This wedge becomes narrower if the plane flies faster. On deep water each direction finds a wave of the right speed, however fast the duck swims, and each group goes half as fast as its crests. So with $V$ the picture only becomes larger. Sound has one speed, and so one direction.
:::

Whoever measures the wakes of fast boats on photographs finds angles that are often [much smaller](https://arxiv.org/abs/1304.2653). The circles are not wrong. But at high speed the waves that belong to the border are much longer than the boat, and such waves it hardly makes. A place of standstill needs something that stands there.

:::answer 2
Once more, with the waves. **What is left when a number grows very large?**
:::

:::found
Where one stands decides which waves stand still. Between one kind of answer and another there is a border at which two places meet, and there, or close beside it, most is left.
:::

# A planet beside a star
@ Can one arrange that nothing at all is left?

Next to a star like the sun, a planet like the Earth is about ten thousand million times weaker. That is $10^{-10}$ of the light. And a telescope does not show a star as a point. Its opening cuts a piece out of the wave, and the cut leaves its traces: round the star there is a pattern of rings or stripes. In them the planet drowns.

Let us take one direction only. The opening goes from $-1$ to $1$, and $f(x)$ says how much light it lets through at the place $x$. In a direction a little off the star the arrows from the places $x$ are turned by $\lambda x$. The large number $\lambda$ is proportional to the angle and to the size of the telescope, counted in wavelengths. So the star sends into this direction
$$F(\lambda) = \int_{-1}^1f(x)\,e^{i\lambda x}\,dx .$$
The brightness is $|F(\lambda)|^2$, and we compare it with $|F(0)|^2$, the light of the star in its own direction. Nowhere does anything stand still. What is left comes from the ends. So one must do something about the ends!

:::try edges
Calculate $F$ for the clear opening, $f = 1$. Then for glass that becomes darker evenly from the middle to the edge, $f(x) = 1 - |x|$. How do they fall for large $\lambda$?
+++ A hint
In the second case integrate by parts. $f$ is $0$ at the ends, but its slope jumps, at the ends and in the middle.
+++ Ours
For the clear opening $F(\lambda) = \frac{2\sin\lambda}\lambda$. For the second we take twice the part from $0$ to $1$ with the cosine,
$$F(\lambda) = 2\int_0^1(1 - x)\cos\lambda x\,dx = \frac2\lambda\int_0^1\sin\lambda x\,dx = \frac{2(1 - \cos\lambda)}{\lambda^2} .$$
A jump leaves $\frac1\lambda$. A corner leaves only $\frac1{\lambda^2}$.
:::

:::try smooth
Let $f$ be $m$ times continuously differentiable on the whole line, and $0$ outside $[-1, 1]$. Show that $|F(\lambda)| \le \frac C{\lambda^m}$ for $\lambda > 0$. What follows if $f$ has derivatives of every order?
+++ Ours
Integrate by parts $m$ times. The boundary terms are always $0$, because $f$ and its derivatives up to the order $m - 1$ are $0$ at $\pm1$. Each time a factor $\frac1\lambda$ comes out:
$$|F(\lambda)| = \frac1{\lambda^m}\Bigl|\int_{-1}^1f^{(m)}(x)\,e^{i\lambda x}\,dx\Bigr| \le \frac1{\lambda^m}\int_{-1}^1|f^{(m)}(x)|\,dx .$$
If this holds for every $m$, then $F$ falls faster than every power of $\frac1\lambda$.
:::

There are such openings. The function that is $e^{-1/(1 - x^2)}$ inside and $0$ outside has derivatives of every order, also at the ends. No end, no jump, no corner, no standstill: in the scale of the powers *nothing* is left.

How does one make such glass? One need not. Cut a hole into black paper, and let its height at the place $x$ be proportional to $f(x)$. In the direction in which $x$ goes, the light cannot know the difference. Instruments of this kind were [designed for the search for planets](https://arxiv.org/abs/astro-ph/0404388).

:::piece planet
:::

*Choose an opening. The curve says how bright the star can still be from* $\lambda$ *on. From line to line it is $100\,000$ times weaker. The planet is $10^{-10}$ as bright as the star. The* cut bell *is* $e^{-x^2/2\sigma^2}$ *with* $\sigma = \frac15$*, cut off at* $\pm1$*. Move the planet, and see from where on it stands out.*

:::try best
Which of the five openings shows the planet nearest to the star? Does this fit what we have just proved?
+++ Ours
Best by far is the cut bell. It shows the planet from about $\lambda = 24$ on. The endlessly smooth opening needs more than $90$, the one with $(1 - x^2)^2$ more than $100$, the one with the corner more than $600$. With the clear opening one would have to go to $\lambda = 100\,000$.

But the cut bell has a *jump* at its ends! For $\lambda \to \infty$ it is as bad as the clear one, it falls only like $\frac1\lambda$. Only its jump is so small, about four millionths of the height in the middle, that the planet is brighter all the same. The powers of $\frac1\lambda$ tell what happens in the end. When the end begins, they do not tell.
:::

This is a warning about everything we have done. "For large $n$" is a promise without a date.

The bell itself, uncut, would be better than every power. Its $F$ is $\sqrt{2\pi}\,\sigma\,e^{-\sigma^2\lambda^2/2}$ for $f(x) = e^{-x^2/2\sigma^2}$, once more a bell. But it goes on to infinity, and no telescope does that. Can an opening with ends reach something like $e^{-\lambda}$?

:::law No opening is too good
Let $f$ be continuous on the whole line and $0$ outside $[-1, 1]$. If there are numbers $C$ and $c > 0$ with $|F(\lambda)| \le C\,e^{-c|\lambda|}$ for all real $\lambda$, then $f$ is $0$ everywhere.
:::

The proof needs a way back from $F$ to $f$. It is found with a large number.

:::try back
Under the hypotheses of the law show that
$$f(x) = \frac1{2\pi}\int_{-\infty}^\infty F(\lambda)\,e^{-i\lambda x}\,d\lambda .$$
You may use the formula for the bell, with the roles of $x$ and $\lambda$ exchanged: $\int e^{-\epsilon^2\lambda^2/2}\,e^{i\lambda u}\,d\lambda = \frac{\sqrt{2\pi}}\epsilon\,e^{-u^2/2\epsilon^2}$.
+++ A hint
Put the factor $e^{-\epsilon^2\lambda^2/2}$ into the integral, insert $F$, and exchange the two integrals. What happens for $\epsilon \to 0$?
+++ Ours
With the factor $e^{-\epsilon^2\lambda^2/2}$ the right side becomes
$$\frac1{2\pi}\int_{-1}^1f(y)\int_{-\infty}^\infty e^{-\epsilon^2\lambda^2/2}\,e^{i\lambda(y - x)}\,d\lambda\,dy = \int_{-1}^1f(y)\,\frac{e^{-(y - x)^2/2\epsilon^2}}{\sqrt{2\pi}\,\epsilon}\,dy .$$
On the right the large number is $\frac1{\epsilon^2}$, and the top is at $y = x$. The bell has the whole area $1$, and all of it gathers at the place $x$. As $f$ is continuous, the right side goes to $f(x)$. The left side goes to the integral without the factor, because $|F(\lambda)| \le C\,e^{-c|\lambda|}$ bounds everything.
:::

:::try taylor
Go on. Show that all derivatives of $f$ exist, and that $|f^{(m)}(x)| \le \frac C{\pi}\cdot\frac{m!}{c^{m + 1}}$. What does this say about the Taylor series of $f$ at any point?
+++ A hint
$\int_0^\infty\lambda^m\,e^{-c\lambda}\,d\lambda = \frac{m!}{c^{m + 1}}$.
+++ Ours
Differentiate the formula under the integral. Each time a factor $-i\lambda$ comes down, and the falling $e^{-c|\lambda|}$ carries it. So
$$|f^{(m)}(x)| \le \frac1{2\pi}\int_{-\infty}^\infty|\lambda|^m\,C\,e^{-c|\lambda|}\,d\lambda = \frac C\pi\cdot\frac{m!}{c^{m + 1}} .$$
The error of the Taylor polynomial of degree $m - 1$ at $x_0$ is at most $\frac{|x - x_0|^m}{m!}$ times the largest value of $|f^{(m)}|$, that is at most $\frac C{\pi c}\bigl(\frac{|x - x_0|}c\bigr)^m$. For $|x - x_0| < c$ this goes to $0$. So the Taylor series at $x_0$ gives $f$ at all places that are nearer than $c$.
:::

:::try walk
Finish the proof. Begin outside the opening.
+++ Ours
At $x_0 = 2$ the function is $0$, and so are all its derivatives, because it is $0$ all round. So its Taylor series there is $0$, and $f$ is $0$ up to every distance smaller than $c$. Go inwards by $\frac c2$. There $f$ is again $0$ all round, so all derivatives are $0$, and one can take the next step. The length $c$ is the same everywhere. After finitely many steps one has walked through the whole opening, and $f$ is $0$ there.
:::

An opening that really ends must therefore leave more than $e^{-c\lambda}$ for each $c$, again and again. The smooth one leaves about $e^{-\sqrt\lambda}$. Something is always left, and one can only choose where it is and how small.

:::read R:dev.ana.asymptotics.borel.what-falls-too-fast | What does an expansion know about its function?
Of something like $e^{-\lambda}$ the powers of $\frac1\lambda$ see nothing at all. There one finds how much a function can hide from them.
:::

:::read R:dev.ana.asymptotics.saddle.twenty-steps-home | Which way leads through the pass?
Where waves cancel nearly completely, a detour through the complex numbers finds the little that is left.
:::

:::found
Without a standstill, and if the function is smooth everywhere, also where it becomes $0$, less is left than every power. But an opening that is $0$ outside cannot fall as fast as an exponential function. And what is best in the end need not be best for the number one has.
:::

# Nobody at the top
@ When does the top not win?

Throw darts at a very large wall. Aim at a point, but with a hand that shakes: to the side and upwards the error follows the bell $e^{-x^2/2}$. Where is the wall hit most densely? At the point itself, of course. Now throw in more dimensions than two: a hundred numbers $x_1, \dots, x_{100}$, each from the bell, make a point in a space of a hundred dimensions. The most crowded place is still the middle, where all numbers are $0$.

:::piece shell
:::

*Choose the number of dimensions, and throw. How far from the middle are the points?*

:::try shell
How far from the middle is a point whose $n$ coordinates come from the bell? Show that with a chance of at least $\frac89$ its distance differs from $\sqrt n$ by less than $4.3$, for *every* $n$. You may use that $x^2$ has the average $1$, and that $(x^2 - 1)^2$ has the average $2$.
+++ A hint
Look at the square of the distance, $r^2 = x_1^2 + \dots + x_n^2$.
+++ Another hint
Suppose that $|r^2 - n|$ were at least $3\sqrt{2n}$ with a chance of more than $\frac19$. How large would the average of $(r^2 - n)^2$ be?
+++ Ours
The average of $r^2$ is $n$. The coordinates are independent, so the averages of the squared errors add up: the average of $(r^2 - n)^2$ is $2n$. If $|r^2 - n| \ge 3\sqrt{2n}$ has the chance $p$, this alone makes the average at least $18n\,p$. So $p \le \frac19$. With a chance of at least $\frac89$ we thus have $|r^2 - n| < 3\sqrt{2n}$, and then
$$|r - \sqrt n| = \frac{|r^2 - n|}{r + \sqrt n} < \frac{3\sqrt{2n}}{\sqrt n} = 3\sqrt2 < 4.3 .$$
:::

With $n = 10\,000$ nearly all points are about $100$ away from the middle, in a thin shell. *Nobody is where the crowd is densest.* Did we not say that the neighbourhood of the top wins?

:::try radius
Find the place that wins, with the methods we have. The points at the distance $r$ form a sphere whose area is proportional to $r^{n - 1}$. So the distances have the weight $r^{n - 1}e^{-r^2/2}$. Where is its top, and how wide is it?
+++ A hint
Take the logarithm, and its first two derivatives.
+++ Ours
The logarithm is $(n - 1)\ln r - \frac{r^2}2$, with the derivative $\frac{n - 1}r - r$. It is $0$ for $r = \sqrt{n - 1}$. The second derivative is $-\frac{n - 1}{r^2} - 1$, and at the top this is $-2$, for each $n$. So near the top the weight looks like $e^{-(r - \sqrt{n - 1})^2}$. The top moves outwards, and its width stays the same.
:::

So the method was not wrong. It was the wrong top. The sum is height times width, and in $n$ dimensions the neighbourhood of the middle has the volume "width to the power $n$". As long as $n$ is fixed, this loses against a large number in the exponent. But if $n$ itself is the large number, the room grows as fast as the height falls, and the two have to be weighed together. (The same happens [among dancing guests](R:dev.ana.asymptotics.involutions.who-is-watching).) That was so with the money, too: the richest row is the one with heads in every round. But it is only one.

:::try heads
A bent coin shows heads with the chance $0.6$. It is thrown $100$ times. Which single row of heads and tails is the likeliest? Will it come?
+++ Ours
The likeliest single row is heads a hundred times, because each tails instead of heads makes a row less likely by the factor $\frac23$. But its chance is $0.6^{100}$, about $6.5 \cdot 10^{-23}$. Rows with about $60$ heads are each much rarer, by a factor of about $\bigl(\frac23\bigr)^{40}$, that is $10^{-7}$. But there are about $10^{28}$ rows with exactly $60$ heads. So nearly certainly a row with somewhere near $60$ heads will come, one of very many, and not the likeliest.
:::

The top can also be so flat that no power of the large number says how wide it is.

:::try flat
How wide is the top of $e^{-\lambda h(t)}$ at $t = 0$ if $h(t) = t^4$? And if $h(t) = e^{-1/t^2}$ with $h(0) = 0$? Calculate both for $\lambda = 10^6$ and $\lambda = 10^{12}$.
+++ A hint
The top ends where $\lambda h(t)$ has the size $1$.
+++ Ours
From $\lambda t^4 = 1$ we get $t = \lambda^{-1/4}$, that is $0.032$ and $0.001$.

From $\lambda e^{-1/t^2} = 1$ we get $t = \frac1{\sqrt{\ln\lambda}}$, that is $0.27$ and $0.19$. A million times as much, and the top has hardly become narrower. All derivatives of $h$ at $0$ are $0$. It looks there like a flat top, and only the logarithm of $\lambda$ sees that it is none.
:::

And with waves? If the angle stands still not at a point but on a whole interval, nothing cancels there, and no power of $\frac1\lambda$ comes out. If $g$ becomes infinite at an end, like $\frac1{\sqrt t}$ at $0$, more is left than from a jump. The square root and the simple fraction belong to the usual cases: a round top, a slope at an end, a simple standstill. They are the usual ones, because it needs a coincidence that a second derivative is $0$ just where the first one is. On the lake this coincidence lies along two lines. *A single function can avoid it by a small push. A whole family can meet it, and then a small push need not remove it.*

:::try family
The angle is $\varphi(t) = \frac{t^3}3 - at$ with a number $a$ that one may choose. For which $a$ does it stand still at two places, for which at none, and what happens between? Does the small change $\epsilon t^2$ get rid of this border?
+++ A hint
With the small term too, look at the slope. Can you complete the square?
+++ Ours
The slope is $t^2 - a$. For $a > 0$ it is $0$ at $\pm\sqrt a$, for $a < 0$ nowhere, and for $a = 0$ the two places meet in one, where the second derivative is $0$ too.

With $\epsilon t^2$ the slope is $t^2 + 2\epsilon t - a = (t + \epsilon)^2 - (a + \epsilon^2)$. The border now lies at $a = -\epsilon^2$ in place of $0$. It has moved a little, but it is still there.
:::

For the single function $\frac{t^3}3$ the double standstill is an accident: change $a$ a little, and it is gone. In the family it is a border, and this push only moves it. That is why the duck, the barge and the rainbow all have their bright lines.

:::found
The top wins if the room round it does not grow with the large number. Otherwise one has to weigh the height and the room together, and the top is somewhere else.
:::

# Alone
@ Which few count here?

Four times, look for the place first: the top, the end, or the standstill. Then ask how wide it is, and what bounds the rest.

:::try moment
In the game with the factors $1.5$ and $0.6$ take the average of the *square root* of the money after $n$ rounds. Does it grow or fall? And which players carry it?
+++ A hint
In each round the square root is multiplied by $\sqrt{1.5}$ or $\sqrt{0.6}$.
+++ Another hint
Find the bent coin that belongs to this average.
+++ Ours
In each round the average is multiplied by $\frac{\sqrt{1.5} + \sqrt{0.6}}2 = 0.99967\dots$ So it falls, but terribly slowly: after $1000$ rounds it is still $0.72$.

It is carried by the players whose share of heads is about $\frac{\sqrt{1.5}}{\sqrt{1.5} + \sqrt{0.6}} = 0.6126$. That is between those who are met, with $0.5$, and those who carry the average, with $0.714$. For every power of the money there is such a place. If the power goes from $0$ to $1$, it moves from the one to the other.
:::

:::try sharper
For each $m \ge 3$ there is one real number $k$ with $1^k + 2^k + \dots + (m - 1)^k = m^k$. We know that $\frac km$ goes to $\ln2$. For $m = 100$ a computer finds $k = 68.27497$, but $100\ln2 = 69.31$. Show that $k - m\ln2$ goes to $-\frac32\ln2$.
+++ A hint
One step further than before: $\bigl(1 - \frac jm\bigr)^k$ is about $e^{-jk/m}\bigl(1 - \frac{kj^2}{2m^2}\bigr)$.
+++ Another hint
Put $\frac km = \ln2 - \frac\delta m$. You need $\frac12 + \frac14 + \frac18 + \dots = 1$ and also $\sum\frac j{2^j} = 2$ and $\sum\frac{j^2}{2^j} = 6$.
+++ Ours
Put $\frac km = \ln2 - \frac{\delta_m}m$. We know that $\frac{\delta_m}m$ goes to $0$, and that $\delta_m > 0$.

For a fixed $j$ we have $k\ln\bigl(1 - \frac jm\bigr) = -\frac{jk}m - \frac{kj^2}{2m^2} + O\bigl(\frac1{m^2}\bigr)$. So the $j$th term is
$$2^{-j}\Bigl(1 + \frac{j\delta_m}m\,(1 + o(1)) - \frac{j^2\ln2}{2m} + o\Bigl(\frac1m\Bigr)\Bigr) .$$
For adding up we need a bound for all $j < m$. Above: $\bigl(1 - \frac jm\bigr)^k \le e^{-jk/m} = 2^{-j}e^{j\delta_m/m}$. This exceeds $2^{-j}$ by at most $2^{-j}\,\frac{j\delta_m}m\,e^{j\delta_m/m}$, and $\frac{\delta_m}m$ goes to $0$. Below, for $j \le \frac m2$: from $\ln(1 - x) \ge -x - x^2$ and $k < m\ln2$ we get $\bigl(1 - \frac jm\bigr)^k \ge 2^{-j}\bigl(1 - \frac{j^2}m\bigr)$. For $j > \frac m2$ the term lies below $2^{-j}$ by at most $2^{-j} \le 2^{-j}\,\frac{4j^2}m$. So all differences are at most $\frac{1 + \delta_m}m\,4j^2\,q^j$, with $q = \frac34$ once $m$ is large. The far $j$ do not count, and one may add up:
$$1 = 1 + \frac{2\delta_m}m\,(1 + o(1)) - \frac{6\ln2}{2m} + o\Bigl(\frac1m\Bigr) .$$
Hence $\delta_m \to \frac32\ln2$. For $m = 100$ this gives $k \approx 98.5 \cdot \ln2 = 68.27500$, and even for $m = 3$ it gives $1.04$, where $k = 1$ is exact.
:::

:::try slice
Cut a cube with the edge $1$ in $n$ dimensions through its middle, at a right angle to the longest diagonal. For $n = 2$ the cut has the length $\sqrt2 = 1.414$. For $n = 3$ it is a hexagon with the area $1.299$. In all dimensions its size is
$$A_n = \frac{\sqrt n}\pi\int_{-\infty}^\infty\Bigl(\frac{\sin u}u\Bigr)^n du .$$
What does it go to if $n$ grows?
+++ A hint
The function $\frac{\sin u}u$ has its top at $0$. How does it fall there?
+++ Another hint
$\frac{\sin u}u = 1 - \frac{u^2}6 + \dots$ For the bound use that $\frac{\sin u}u \le e^{-u^2/6}$ for $0 < u \le \pi$. Beyond $\pi$ the size is at most $\frac1u$.
+++ Ours
Put $u = \frac v{\sqrt n}$. Then $A_n = \frac1\pi\int\Bigl(\frac{\sin(v/\sqrt n)}{v/\sqrt n}\Bigr)^n dv$. For a fixed $v$ the bracket is $1 - \frac{v^2}{6n} + \dots$, so its $n$th power goes to $e^{-v^2/6}$. For $|v| \le \pi\sqrt n$ it is at most $e^{-v^2/6}$. The parts with $|u| > \pi$ are together at most $\frac{2\sqrt n}\pi\int_\pi^\infty u^{-n}\,du = \frac{2\sqrt n}{(n - 1)\,\pi^n}$, and this goes to $0$. So
$$A_n \to \frac1\pi\int_{-\infty}^\infty e^{-v^2/6}\,dv = \frac{\sqrt{6\pi}}\pi = \sqrt{\frac6\pi} = 1.38197\dots$$
The bound: $\frac{\sin u}u$ is the product of all $1 - \frac{u^2}{\pi^2k^2}$, and for $0 < u \le \pi$ each factor is at most $e^{-u^2/\pi^2k^2}$. The sum of the $\frac1{k^2}$ is $\frac{\pi^2}6$.
:::

:::try square
Take a *square* plate in place of the round disc, with the half side $h$, and look at the middle of its shadow. How much light arrives there if $h$ is large compared with $\sqrt{Lz}$?
+++ A hint
In each direction the chain of arrows begins at the rim. Its end is always one radius $\frac1a$ away from its beginning, but the direction of this arrow depends on the rim, by the angle $a\,r^2$.
+++ Another hint
In the direction $\theta$, up to $45$ degrees from the middle of a side, the rim is at $r = \frac h{\cos\theta}$. Where does $r^2$ stand still?
+++ Ours
Let the angle of the arrow from the distance $r$ be $a\,r^2$, with $a = \frac\pi{Lz}$. The directions add up, and compared with the free light one gets the mean of $e^{iar(\theta)^2}$ over all directions $\theta$,
$$\frac8{2\pi}\int_0^{\pi/4}e^{iah^2/\cos^2\theta}\,d\theta .$$
The large number is $ah^2$. The angle stands still where $\cos\theta = 1$, at the middles of the four sides, and there $\frac1{\cos^2\theta} = 1 + \theta^2 + \dots$ Each middle of a side gives $\sqrt{\frac\pi{ah^2}}$ in size, and all four point the same way. The corners give only something of the size $\frac1{ah^2}$. So the length of the arrow is about
$$\frac4{2\pi}\sqrt{\frac\pi{ah^2}} = \frac{2\sqrt{Lz}}{\pi h} ,$$
and the brightness is $\frac{4Lz}{\pi^2h^2}$ of the free light. On the whole the middle becomes darker like $\frac1{h^2}$, with small ups and downs from the corners. Only for a round disc is $r$ the same all round the rim. There the angle stands still *everywhere*, and nothing cancels.
:::

What nobody knows is again a sum of waves. Draw a circle with the radius $R$ round a crossing on squared paper, and count the crossings in it. There are about $\pi R^2$. How large is the error? One can write it as a sum of waves which the rim of the circle sends out, one for each crossing, and each wave comes from the two points of the rim where the angle stands still. If the waves were as disorderly as thrown coins, the error would be of the size $\sqrt R$, up to factors that are smaller than every power of $R$. This is the conjecture. It cannot be smaller. That it is at most about $R^{0.624}$ was claimed by [four authors in October 2026](https://arxiv.org/abs/2610.21730), after [$0.6290$ in 2023](https://arxiv.org/abs/2308.14859). From each wave we know what is left. What is left when they all come together, nobody can say.

:::answer 3
A last time. **What is left when a number grows very large?**
:::

:::ours
The neighbourhood of a few places. How small it is, one reads off from how fast things change when one goes away from the place. And the rest does not count if one can make it as small as one likes, by a bound that knows nothing of the large number.

If all parts have the same sign, the places are the tops: the last term of a sum, the middle of the coins. What is left is height times width. But the weights belong to the question, and another question has another top. So an average can hang on players whom nobody meets. And if the room grows together with the number, the top lies where height and room balance, and at the highest point there is nobody.

If the parts are waves, the strongest does not win. They cancel, except at the ends and where they stand still. This is why there is light in the middle of a shadow. Where two such places meet, there is a bright border, with an angle that no duck can change.

If nothing stands still and all is smooth, also where it becomes $0$, less is left than every power of one over the number. But an opening that really ends never leaves nothing.

And "large" is a promise about the end. Whether the number in one's hand is large enough, one has to calculate.
:::
