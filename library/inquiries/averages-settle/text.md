title: The longer wait
question: When does an average settle down?
design: averages-settle
needs: chances of independent events are multiplied, the mean of a random number and that means add, the sum of 1/n is infinite and the sum of 1/n^2 is finite, continuous functions, whole-number division
colour: #7b2d8e
form: chapters

# A longer wait
@ Will it settle?

On the first of January you wait for the bus, and you write down how long. From the next day on you count: *how many days pass until you wait longer than that?* If it happens the very next day, your number is $1$.

Let the waits be independent of each other, always with the same chances, and measured so exactly that no two are ever equal. Your friends do the same, each at a stop of their own. The first gets the number $1$, the second $3$, the third $1$, and so on. What is the average of these numbers?

:::piece machines
:::

*Let a few friends count, then some hundred thousand.* The other machine rolls a die. Do both a few times, with fresh histories.

The averages of the die run about at first, and then they come to rest at $3.5$. The averages of the friends seem to come to rest too. Then somebody has a number of some hundred thousands, and everything begins anew, higher up.

:::answer 0
**When does an average settle down?** What is different in the two machines? Is it only a matter of patience, so that the friends would also come to rest after a million, or after a million million?
:::

## The chance of a long count

What have the friends told us? Not one of the waits, and we do not even know how the buses run. This does not matter.

:::try oneovern
Let $N$ be the number of a friend. Show that $N \ge n$ has the chance $\frac1n$, for each $n = 1, 2, 3, \dots$
+++ A hint
What happened on the first $n$ mornings, the first of January included, if $N \ge n$?
+++ Another hint
All these waits are alike. Which of them is the longest?
+++ Ours
$N \ge n$ says that the first $n - 1$ mornings after the first of January brought nothing longer. So among the first $n$ waits the very first one is the longest. The $n$ waits are independent, with the same chances, and no two are equal. So each of them is the longest with the same chance, and that is $\frac1n$.
:::

So $N = 1$ has the chance $1 - \frac12 = \frac12$. Half of the friends are done after one day. And $N = n$ has the chance
$$\frac1n - \frac1{n+1} = \frac1{n(n+1)} .$$
Only one friend in a hundred has to count to a hundred or further. It sounds harmless.

:::try mean
What is the mean of $N$?
+++ A hint
The mean is the sum of all values, each multiplied by its chance.
+++ Ours
The value $n$ contributes $n \cdot \frac1{n(n+1)} = \frac1{n+1}$. So the mean is
$$\frac12 + \frac13 + \frac14 + \cdots ,$$
and this sum passes every bound. The mean is infinite.
:::

Each friend has a finite number, for the chance of $N \ge n$ tends to $0$. And yet the mean is not a number. This is what the piece shows from outside. How it can be proved that such averages never come to rest, and whether a finite mean is enough for rest, is not at all clear yet. It is not even clear what "come to rest" should mean. The die never stopped moving either. It only moved less.

:::try unlucky
Somebody computes the mean and says: "On average I wait for ever until I wait longer than on the first day. So on the first day I must have been especially unlucky." What is wrong with this? And what is the mean if you *know* that your first wait is exceeded with the chance $p$ each day?
+++ Ours
The infinite mean belongs to everybody who has not looked yet at how long the first wait was. Half of them are done the next day.

If $p > 0$ is known, then the longer wait comes after $\frac1p$ days on average, and this is finite. But $p$ is small for those whose first wait was very long. They are few, and their $\frac1p$ is so large that all together have no finite mean.
:::

# A width
@ How near, and how surely?

Begin with the simplest machine that has a mean: a fair coin. After $100$ tosses, how likely are *exactly* $50$ heads? The chance is about $8\%$. And exactly $5000$ in $10\,000$ tosses? About $0.8\%$. If "settle" means to hit the middle, then the coin settles less and less.

So one has to allow a width. Take all shares of heads between $45\%$ and $55\%$.

:::piece width
:::

*Choose a width, then let the number of tosses grow.* The hill of the shares becomes narrow, and nearly all of its weight moves inside, however small the width.

Can one see without a picture that it must be so? Let the coin show heads with the chance $p$. Write $S$ for the number of heads in $n$ tosses. The mean of $S$ is $np$. How far from it is $S$ usually?

:::try squares
Show that the mean of $(S - np)^2$ is $n\,p(1-p)$.
+++ A hint
Let $X_i$ be $1$ if the toss number $i$ is heads, and $0$ if not. Then $S - np$ is the sum of the $n$ errors $X_i - p$. Multiply out the square of the sum.
+++ Another hint
What is the mean of a product of the errors of two different tosses?
+++ Ours
Let $e_i = X_i - p$. Its mean is $p - p = 0$. The square of $e_1 + \cdots + e_n$ consists of the squares $e_i^2$ and of products $e_ie_j$ with $i \ne j$. Two different tosses are independent, so the mean of $e_ie_j$ is the product of the means, $0 \cdot 0 = 0$. What remains is $n$ times the mean of $e_1^2$. With the chance $p$ the error is $1 - p$, and with the chance $1 - p$ it is $-p$. So this mean is
$$p(1-p)^2 + (1-p)p^2 = p(1-p) .$$
:::

The errors cancel for the most part, and only their *squares* add up. The number of heads is off by about $\sqrt n$, and the share by about $\frac{\sqrt n}n = \frac1{\sqrt n}$.

:::try chebyshev
Let $D \ge 0$ be a random number whose square has the mean $v$. Show that $D \ge a$ has at most the chance $\frac v{a^2}$, for each $a > 0$. What does it say about the share of heads?
+++ A hint
How much do the cases with $D \ge a$ contribute to the mean of $D^2$ at least?
+++ Ours
If $D \ge a$, then $D^2 \ge a^2$. So the cases with $D \ge a$ alone contribute at least $a^2$ times their chance to the mean $v$, and the others contribute nothing negative. So $a^2$ times the chance is at most $v$.

Now let $D$ be the distance of the share $\frac Sn$ from $p$. The mean of $D^2$ is $\frac{np(1-p)}{n^2} = \frac{p(1-p)}n$. And $p(1-p) \le \frac14$, since $\frac14 - p(1-p) = \bigl(p - \frac12\bigr)^2$. So the share is off by $\varepsilon$ or more with at most the chance $\frac1{4n\varepsilon^2}$.
:::

:::law The promise of a width
Toss a coin $n$ times independently. The share of heads differs from the chance of heads by at least $\varepsilon$ with a chance of at most
$$\frac1{4n\varepsilon^2} .$$
:::

The bound is Chebyshev's, and it tends to $0$ for every $\varepsilon > 0$. It is generous. For $1000$ tosses and a width of $5\%$ it allows $10\%$ outside, and in truth it is less than $0.2\%$. But look at what does *not* stand in it.

:::try poll
You want to know which share of the people of a country prefers tea. An error of three points in a hundred is allowed, and you want to be within it with a chance of at least $95\%$. How many people do you have to ask if you follow the bound? Does Malta need fewer than India?
+++ A hint
Each time a person is drawn from all with the same chance, even if the same one comes twice. What is the coin?
+++ Ours
Each question is a toss of a coin whose chance of heads is the unknown share $p$. We want $\frac1{4n \cdot 0.03^2} \le 0.05$, so $n \ge \frac1{4 \cdot 0.0009 \cdot 0.05}$, and $5556$ people are enough. (Whoever computes more exactly gets by with about $1070$.) The number of inhabitants does not occur, and the unknown $p$ does not occur either. Malta and India need the same number.

What is hard is something else: to draw a person so that everybody has the same chance, and to get a true answer.
:::

:::try darts
A shape lies in a cube with side $1$, and somebody tells you of each point whether it belongs to the shape. You want to know its volume, up to an error of $0.03$. In the plane you could lay a grid with $100$ points on each side. How many points does such a grid have in a cube with $20$ dimensions? What do you do instead?
+++ Ours
The grid has $100^{20} = 10^{40}$ points, and nobody can ask that often. Throw $5556$ points at random instead. Each of them hits the shape with a chance that is equal to its volume. So the share of hits is wrong by $0.03$ or more with a chance of at most $5\%$, in $20$ dimensions as in $2$.

But read the promise exactly. The largest ball in the cube with $20$ dimensions has a volume of about $0.000\,000\,025$. The darts will answer $0$, and that is right up to $0.03$. Whoever wants to know how many times smaller the ball is than the cube learns nothing.
:::

## Ten heads

A fair coin has shown heads ten times in a row. After a thousand more tosses the share of heads will be close to one half again. So must tails now be more frequent for a while, to make up for the ten?

:::try tenheads
Call heads minus tails the *lead*. It is $10$ now. What is its mean after the next $1000$ tosses? What is the mean of the share of heads after all $1010$?
+++ Ours
The next tosses know nothing of the first ten. On average they bring as many heads as tails, so the mean of the lead is still $10$. The mean number of heads is $10 + 500 = 510$, and $\frac{510}{1010}$ is about $50.5\%$.

The ten are not paid back. They are *diluted*.
:::

A share can settle although the lead does not. The lead typically even grows, like $\sqrt n$. But $n$ grows faster. *Averages settle by dividing, not by repaying.*

:::try seven
Toss a coin three times, and make seven coins out of it. For each of the seven ways to choose one, two or three of the tosses, the new coin shows heads if the number of heads among the chosen tosses is odd. Show that each of the seven is a fair coin and that any two of them are independent. How many of the seven can show heads?
+++ A hint
Look at one toss that belongs to the choice. Whatever the others show, what does this one do?
+++ Another hint
For two different choices there is a toss that belongs to exactly one of them.
+++ Ours
*Fair.* Fix all tosses but one of the chosen ones. This last one decides whether the number is odd, with the chances $\frac12$ and $\frac12$.

*Independent in pairs.* Take two different choices $A$ and $B$. Some toss belongs to exactly one of them, say to $B$. Whatever the other tosses show, and with them the coin of $A$, this one toss still decides the coin of $B$, with the chances $\frac12$ and $\frac12$.

*How many.* If all three tosses are tails, no coin shows heads. In each other case exactly four do. For then choose a toss that shows heads, and pair each choice with the one that has this toss added or removed. This makes four pairs out of all eight choices, the empty one included. In each pair exactly one number is odd.
:::

Seven coins from three tosses, and in the same way $2^k - 1$ coins from $k$ tosses. In the proof of the promise only *two* tosses at a time had to be independent. So it holds for these coins too. Their average is almost always $\frac{2^{k-1}}{2^k-1}$, hardly more than one half, and once in $2^k$ times it is $0$. A million coins that need only twenty tosses, and the average obeys.

# A curve made of tosses
@ What else settles?

The promise did not ask which coin was tossed. The same bound holds for all chances $p$ from $0$ to $1$ at once. So play a game with an unknown coin. You are given a curve, the graph of a continuous function $f$ on the numbers from $0$ to $1$. Somebody tosses a coin with the chance $x$ for heads $n$ times. If $k$ of the tosses are heads, you are paid $f\bigl(\frac kn\bigr)$.

What do you get on average? The share $\frac kn$ is probably close to $x$. So you get about $f(x)$. On the other hand one can write the mean down exactly. There are $\binom nk$ ways to have $k$ heads, each with the chance $x^k(1-x)^{n-k}$. So the mean is
$$B_n(x) = \sum_{k=0}^n f\Bigl(\frac kn\Bigr) \binom nk\, x^k (1-x)^{n-k} .$$
Now look at this as a function of $x$. It is a polynomial.

:::piece curve
:::

*Pull the point, and then take more tosses.* The bars show how the $n$ tosses are likely to end for your $x$, and the height of the curve over each bar is what is paid there.

The first curve has a corner, and the second one is a staircase with smoothed steps. No polynomial has a corner. Still these polynomials come as near as one likes, and at all places at once.

:::try small
Work out $B_n$ for $f(x) = x$ and for $f(x) = x^2$.
+++ A hint
$B_n(x)$ is a mean. You know the mean of $\frac Sn$, and you know the mean of its squared distance from $x$.
+++ Ours
For $f(x) = x$ the mean of $\frac Sn$ is $x$, so $B_n(x) = x$.

For $f(x) = x^2$ we need the mean of $\bigl(\frac Sn\bigr)^2$. The squared distance from $x$ is $\bigl(\frac Sn\bigr)^2 - 2x \cdot \frac Sn + x^2$, and its mean is $\frac{x(1-x)}n$. So the mean of the square is $\frac{x(1-x)}n + 2x^2 - x^2$, and
$$B_n(x) = x^2 + \frac{x(1-x)}n .$$
The error is largest in the middle and is $\frac1{4n}$ there.
:::

:::try uniform
Prove it for every continuous $f$: for each $\varepsilon > 0$ there is a number $n_0$ such that $B_n(x)$ differs from $f(x)$ by less than $\varepsilon$, for all $n \ge n_0$ and *all* $x$ from $0$ to $1$.
+++ A hint
A continuous function on the numbers from $0$ to $1$, both ends included, is bounded. And there is a $\delta > 0$ such that $f$ changes by at most $\frac\varepsilon2$ between any two places whose distance is less than $\delta$. This $\delta$ does not depend on the place.
+++ Another hint
Divide the cases in two kinds: the share is off by less than $\delta$, or by at least $\delta$. How much can be lost in each kind?
+++ Ours
Let $|f| \le M$, and let $\delta$ be as in the first hint. The difference $B_n(x) - f(x)$ is the mean of $f\bigl(\frac Sn\bigr) - f(x)$.

If $\frac Sn$ differs from $x$ by less than $\delta$, this is at most $\frac\varepsilon2$, up to its sign. In the other cases it is at most $2M$. By the promise these cases have at most the chance $\frac1{4n\delta^2}$, whatever $x$ is. So
$$|B_n(x) - f(x)| \le \frac\varepsilon2 + \frac{2M}{4n\delta^2} .$$
For all large $n$ the second part is less than $\frac\varepsilon2$, and $x$ does not occur in it.
:::

:::law Polynomials imitate everything
For every continuous function $f$ on the numbers from $0$ to $1$ and every $\varepsilon > 0$ there is a polynomial that differs from $f$ by less than $\varepsilon$ everywhere on this interval.
:::

Karl Weierstrass proved this theorem in 1885. The proof with the coin is by Sergei Bernstein. There is no chance in the statement. The coin has only been used to divide $1$ into $n+1$ parts, in such a way that most of the weight lies where it is needed.

:::try order
Let $f$ never fall. Show that $B_n$ never falls either.
+++ A hint
Compare the coins for two chances $x < y$. Can you toss both with the same luck, so that the second one shows heads whenever the first one does?
+++ Ours
Draw $n$ random numbers $U_1, \dots, U_n$ between $0$ and $1$. Let the toss number $i$ of the first coin be heads if $U_i < x$, and of the second coin if $U_i < y$. Then the coins have the chances $x$ and $y$. And whenever the first shows heads, the second does too, since $x < y$. So the second share is never less than the first. Since $f$ never falls, the second payment is never less than the first, and so its mean is not less either.
:::

So a curve that only rises is imitated by polynomials that only rise. The same polynomials are used for drawing. The Bézier curves of computer graphics are made of them, with a small $n$. There the designer chooses the $n + 1$ payments, and each payment is a point of the plane.

:::try corner
How fast is it? Take the curve with a corner, $f(x) = \bigl|x - \frac12\bigr|$, and look at the corner itself, $x = \frac12$. What is $B_n\bigl(\frac12\bigr)$, in words of coins? How many more tosses do you need to divide the error by ten?
+++ Ours
$f\bigl(\frac12\bigr) = 0$, and $B_n\bigl(\frac12\bigr)$ is the mean distance of the share of heads of a fair coin from one half. The number of heads is off by about $\sqrt n$, so the share is off by about $\frac1{\sqrt n}$. (For $n = 100$ the mean distance is $0.0398$.) To divide it by ten one needs a hundred times as many tosses. The proof is short, and the polynomials are slow.
:::

:::answer 1
**When does an average settle down?** So far, to settle means that a given width is hit with a chance as close to $1$ as one likes, if one repeats often enough. Is that all that you saw in the piece with the die?
:::

# Records
@ Does it stay?

At a weather station the highest temperature of each year is written down. A year is a *record* if it was hotter than all years before it. The first year is always a record. How often does it happen later, and does it stop some day?

Suppose that the climate does not change. Then the yearly values are independent, with the same chances, and we again assume that no two are equal. The year number $n$ is a record if it is the highest of the first $n$, and that has the chance $\frac1n$, as with the bus.

:::try independent
Does a record in this year say anything about a record in another one? Show that the events "the year number $n$ is a record" are independent of each other, for all $n$ together.
+++ A hint
Insert the years one after the other into a list ordered by temperature. What are the possible places for the year number $n$?
+++ Another hint
All $n!$ orders of the first $n$ years have the same chance. How many ways are there to choose a place for each year, one after the other?
+++ Ours
Let the year number $n$ enter the ordered list at place $r_n$, counted from the top. Then $r_n$ is one of $1, \dots, n$, and the year is a record if $r_n = 1$. The places $(r_1, \dots, r_n)$ can be chosen in $1 \cdot 2 \cdots n = n!$ ways, and each choice gives exactly one order of the first $n$ years. All $n!$ orders have the same chance, so all choices have the same chance too. This says that the numbers $r_1, \dots, r_n$ are independent, and that each takes its values with equal chances. So the records are independent, and the year number $n$ is one with the chance $\frac1n$.
:::

So one may forget the weather. *A lamp flashes in minute $n$ with the chance $\frac1n$, independently of all other minutes.* On average a century has
$$1 + \frac12 + \frac13 + \cdots + \frac1{100} = 5.19$$
records, and the first year is one of them.

The assumption can be tested in this way. In the United States there have lately been about two new record highs for each new record low, as Gerald Meehl and others counted in 2009. In a climate that does not change, both would become rarer like $\frac1n$, and equally fast.

In each late year there is probably no record. *Will there be a last one?*

:::piece lamps
:::

*Each row is a history, and time runs to the right in steps that grow tenfold.* Look for rows that are dark on the right. Then let the lamp flash with the chance $\frac1{n^2}$.

:::try dark
What is the chance that the lamp with $\frac1n$ stays dark from minute $m + 1$ to minute $n$? And what is the chance that it stays dark for ever after minute $m$?
+++ A hint
Dark in minute $k$ has the chance $\frac{k-1}k$. Multiply.
+++ Ours
$$\frac m{m+1} \cdot \frac{m+1}{m+2} \cdots \frac{n-1}n = \frac mn .$$
To be dark for ever after minute $m$ it has to be dark until each later minute $n$. So the chance is at most $\frac mn$ for every $n$, and that leaves only $0$.

This holds for each $m$. There are countably many $m$, and countably many events with the chance $0$ have together the chance $0$. So the lamp surely flashes again after every minute. *Surely* means here: with the chance $1$.
:::

So here are two sentences that sound alike. *For each late minute, the lamp is probably dark in it.* And: *the lamp is dark from some minute on.* The first is true, and the second is surely false. The promise of a width is a sentence of the first kind.

:::try square
Now let the lamp flash with the chance $\frac1{n^2}$ in minute $n$. Show that surely it flashes only finitely often. Do you need the independence?
+++ A hint
The chance that *some* flash comes after minute $m$ is at most the sum of the chances.
+++ Ours
The chance of a flash after minute $m$ is at most $\frac1{(m+1)^2} + \frac1{(m+2)^2} + \cdots$. This is the rest of a finite sum, and it tends to $0$ when $m$ grows. If the lamp flashes infinitely often, then it flashes after every $m$. So the chance of this is below every one of these rests, and it is $0$.

Independence was not used. The chance that one of several things happens is never more than the sum of their chances.
:::

What decides is whether the sum of the chances is finite. In the first task this was hidden behind the fractions that cancelled.

:::try infinite
Independent events have the chances $p_1, p_2, \dots$, and the sum of the $p_n$ is infinite. Show that surely infinitely many of them happen.
+++ A hint
$1 - p \le e^{-p}$ for every number $p$.
+++ Ours
The chance that none of the events from $m + 1$ to $n$ happens is
$$(1 - p_{m+1}) \cdots (1 - p_n) \le e^{-(p_{m+1} + \cdots + p_n)} .$$
The sum in the exponent grows beyond every bound with $n$. So the chance that nothing happens after $m$ is $0$, for each $m$, and so also for all $m$ together.
:::

:::law Again and again, or not
Let events $E_1, E_2, \dots$ have the chances $p_1, p_2, \dots$

- If the sum of the $p_n$ is finite, then surely only finitely many of the events happen.
- If the sum is infinite *and the events are independent*, then surely infinitely many happen.
:::

:::try onedart
Throw a single dart at the numbers from $0$ to $1$, and let $E_n$ be the event that it lands to the left of $\frac1n$. The sum of the chances is infinite. How many of the events happen?
+++ Ours
If the dart lands at $x > 0$, then $E_n$ happens only as long as $n < \frac1x$, so only finitely often. The point $0$ is hit with the chance $0$. So surely only finitely many happen, although the sum is infinite. The events are not independent: they all hang on the same dart.
:::

:::read R:dev.ana.series.blocks.over-the-edge | How can one see whether an infinite sum has a value?
All now depends on whether a sum is finite. The reading shows how to see it, for $\frac1n$ and for its relatives.
:::

## The coin once more

A coin is tossed for ever. In each late moment the share of heads is probably close to $p$. *Does it stay close from some moment on?* The lamp warns us. Let $\varepsilon > 0$, and let $E_n$ be the event that the share after $n$ tosses is off by at least $\varepsilon$. Its chance is at most $\frac1{4n\varepsilon^2}$. And the sum of these bounds is infinite.

:::try mistake
Does it follow that the coin is surely off by $\varepsilon$ infinitely often?
+++ Ours
No, for two reasons. The $\frac1{4n\varepsilon^2}$ are only upper bounds, so the sum of the chances themselves may be finite. And the events are not independent. After $n$ tosses and after $n + 1$ tosses the shares are nearly the same. So nothing follows, neither yes nor no.
:::

The second reason shows the way out. If neighbouring shares are nearly the same, one need not check all of them.

:::try gates
Look only at the moments $1, 4, 9, 16, \dots$ and prove that surely the share of heads tends to $p$.
+++ A hint
Is the sum of the bounds finite now?
+++ Another hint
How much can the share change between $k^2$ and $(k+1)^2$ tosses?
+++ Ours
*At the squares.* The share after $k^2$ tosses is off by $\varepsilon$ or more with at most the chance $\frac1{4k^2\varepsilon^2}$. The sum over all $k$ is finite. So surely this happens only finitely often.

*Between them.* Let $k^2 \le n < (k+1)^2$, and let $D_n$ be the number of heads minus $np$. Each toss changes $D_n$ by at most $1$, so $D_n$ differs from $D_{k^2}$ by at most $n - k^2 \le 2k$. So
$$\frac{|D_n|}n \le \frac{|D_{k^2}|}{k^2} + \frac{2k}{k^2} ,$$
and the last part is $\frac2k$. Surely the first part is less than $\varepsilon$ from some $k$ on. So surely the share is off by less than $2\varepsilon$ from some moment on.

*All widths.* This holds for $\varepsilon = 1, \frac12, \frac13, \dots$, each time surely. These are countably many exceptions with the chance $0$, so surely it holds for all of them together. This says that the share tends to $p$.
:::

:::piece gates
:::

*Choose a width and toss.* At the posts the share has to pass the gate. Between two posts it is held by the drawn funnel, which nothing can leave.

We have used only that a single error is at most $1$, that its mean is $0$, and that two at a time are independent. So the proof holds for the die too, and for each machine whose results have a bound.

:::law Bounded results settle
Let $X_1, X_2, \dots$ be random numbers with the same mean $\mu$, independent in pairs, and all between two fixed bounds. Then surely their averages tend to $\mu$.
:::

:::try rare
At the moments $2, 4, 8, \dots, 2^k, \dots$ something may happen: with the chance $\frac1k$ you win or lose $2^k$, both equally often. At all other moments you win nothing. All is independent. Show that the average after $n$ moments is probably small when $n$ is large, and that surely it does not settle.
+++ A hint
For the first part: how large is the sum if nothing has happened at the last ten dates?
+++ Another hint
For the second part: by how much does the average change at a moment at which something happens?
+++ Ours
*Probably small.* Let $2^k \le n < 2^{k+1}$. The chance that something happened at one of the last $m$ dates up to $2^k$ is at most $\frac m{k-m+1}$, and this tends to $0$ when $k$ grows. If nothing happened there, the sum is at most $2 + 4 + \cdots + 2^{k-m} < 2^{k-m+1}$, and the average at most $\frac2{2^m}$. Choose $m$ first and then $k$.

*Not settled.* The sum of the $\frac1k$ is infinite. So surely it happens infinitely often that something is won or lost. If it is at the moment $n = 2^k$, and the average before was $A$, then the new one is $\frac{n-1}n A \pm 1$. An average that tends to some number cannot do this infinitely often.
:::

The means are all $0$ here, and yet it fails. So for results without a bound one needs something new. The friends at the bus stop are waiting for it.

# No middle
@ What can averages do without a mean?

The friends count, and their numbers $N_1, N_2, \dots$ are independent. The chance of $N_n \ge m$ is $\frac1m$. What can happen to the average?

:::try never
Show: for each whole number $c$ it surely happens infinitely often that the average of the first $n$ friends is at least $c$.
+++ A hint
A single friend can do it alone. How large must the number of the friend number $n$ be?
+++ Another hint
When is the sum of the chances infinite?
+++ Ours
If $N_n \ge cn$, then already this one number makes the average of the first $n$ at least $c$. Its chance is $\frac1{cn}$. These events are independent for different $n$, and the sum of $\frac1{cn}$ is infinite. So surely infinitely many of them happen.
:::

It is the lamp again. *At infinitely many moments a single friend outweighs all who came before, however many they were.*

:::try nine
How often does one see it? Show that for each $n$ the average of $n$ friends is at least $10$ with a chance of more than $9\%$.
+++ Ours
One of the $n$ friends has a number of at least $10n$ with the chance
$$1 - \Bigl(1 - \frac1{10n}\Bigr)^n \ge 1 - e^{-\frac1{10}} = 0.0951\dots$$
And then the average is at least $10$.
:::

Perhaps the average comes down again and again, and wanders for ever between high and low? It cannot do that either.

:::try up
Show that surely the averages of the friends grow beyond every bound and stay there.
+++ A hint
Let the friends lie: whoever has a number above $M$ says only $M$. What do you know about the averages of these reports?
+++ Ours
Let $N'$ be the smaller one of $N$ and $M$. These reports are bounded, so surely their averages settle at their mean. This mean is the sum of the chances that $N' \ge k$, for $k = 1, \dots, M$, so it is $1 + \frac12 + \cdots + \frac1M$. (A number $N'$ is the number of all $k$ with $1 \le k \le N'$. So its mean is the sum of these chances.)

The true averages are not less than the reported ones. So surely they are, from some moment on, above $\frac12 + \cdots + \frac1M$. This holds for each $M$, and these sums pass every bound.
:::

So a mean that is infinite is, in a way, still a mean, and the averages obey it. They go to infinity. But they do not go calmly.

## The pointer

What if large results come on both sides and could cancel? A pointer is fixed at the distance $1$ from an endless wall. It is spun, and all directions towards the wall have the same chance. Write down where it points to: $0$ straight ahead, negative numbers to the left, positive ones to the right.

:::piece pointer
:::

*Pull the pointer once, then spin.* Watch the average, and watch the *median*, the result that stands in the middle if one orders them.

The picture is perfectly symmetric about $0$. If anything has a middle, then this wall has one. And the average does not find it.

:::try spin
Show that a result $X$ satisfies $|X| \ge r$ with a chance of at least $\frac1{2r}$, for each $r \ge 1$. Conclude that surely the averages of the spins do not settle anywhere.
+++ A hint
If the pointer is turned by the angle $\theta$ from the middle, then it hits at $\tan\theta$. Which angles belong to $|X| \ge r$? The function $\tan$ bends upwards between $0$ and $\frac\pi4$.
+++ Another hint
If averages $A_n$ tend to a number, what happens to $\frac{X_n}n$?
+++ Ours
*The chance.* The angle lies between $-\frac\pi2$ and $\frac\pi2$. The hits with $|X| \ge r$ are those whose angle differs from the wall's direction by at most $\beta$, where $\tan\beta = \frac1r$. This is the share $\frac{2\beta}\pi$ of all angles. Between $0$ and $\frac\pi4$ the graph of $\tan$ lies below its chord, so $\tan\beta \le \frac4\pi\beta$. So $\beta \ge \frac\pi{4r}$, and the chance is at least $\frac1{2r}$.

*The averages.* For $n \ge 1$ the event $|X_n| \ge n$ has at least the chance $\frac1{2n}$, and these events are independent. So surely it happens infinitely often. Now $nA_n = (n-1)A_{n-1} + X_n$, so
$$\frac{X_n}n = A_n - \frac{n-1}n A_{n-1} .$$
If the $A_n$ tended to a number $a$, the right side would tend to $a - a = 0$. But surely the left side has infinitely often at least the size $1$.
:::

It is even worse. Let us ask how the average of $n$ spins is spread. The answer needs complex numbers, and a disguise. Take in place of the hit $X$ the point
$$Z = \frac{1 + iX}{1 - iX} .$$
If the angle of the pointer is $\theta$, then $X = \tan\theta$, and $Z$ is the point $e^{2i\theta}$ on the circle round $0$ with the radius $1$. So $Z$ runs once round the circle, with equal chances everywhere. And what is the mean of $Z$, of $Z^2$, of $Z^3$? It is $0$ each time, since $Z^k$ runs evenly round the circle $k$ times.

:::try replace
Let $g(z) = c_0 + c_1z + c_2z^2 + \cdots$ be a power series that converges a little beyond the circle too. What is the mean of $g(Z)$? Which value of $X$ would give the same, if one were allowed to put it in?
+++ Ours
The mean of each $Z^k$ with $k \ge 1$ is $0$. A power series that converges beyond the circle converges on it equally fast everywhere, so one may add up the means. So the mean of $g(Z)$ is $c_0 = g(0)$. And $Z = 0$ belongs to $1 + iX = 0$, that is, to $X = i$.

So one gets the mean by putting in $i$ for $X$.
:::

For such functions the pointer behaves on average as if it always hit the point $i$, and this point does not lie on the wall. It lies where the pointer is fixed, if one takes the wall for the line of the real numbers and looks from above.

:::try star
Let $A$ be the average of $n$ independent spins, and $W = \frac{1 + iA}{1 - iA}$. Show that all of $W, W^2, W^3, \dots$ have the mean $0$. What does this say about $A$?
+++ A hint
Hold all spins but the first, and look at $W^k$ as a function of the first one. Where is its only pole?
+++ Another hint
The pole is at $A = -i$. What is $X_1$ there? Is this inside the circle or outside, seen as $Z_1$?
+++ Ours
Fix $X_2, \dots, X_n$. Then $W^k$ is a fraction in $X_1$ whose only pole lies at $A = -i$, so at $X_1 = -ni - (X_2 + \cdots + X_n)$. As a function of $Z_1$ it is a fraction as well. A point $X_1$ with a negative imaginary part belongs to a $Z_1$ outside the circle, since
$$|1 + iX_1| > |1 - iX_1|$$
says exactly that $X_1$ is nearer to $-i$ than to $i$. So the pole is outside, and the function is a power series in $Z_1$ that converges beyond the circle. By the last task, one gets the mean over $X_1$ by putting in $i$ for $X_1$.

Then do the same with $X_2$, and so on. The imaginary part of the pole for $X_j$ is again negative, namely $-n - (j-1)$. At the end all $X_j$ are replaced by $i$. The average of $n$ copies of $i$ is $i$, and for $A = i$ we have $W = 0$. So the mean of $W^k$ is $0$ for each $k \ge 1$.

So $W$ has the same means as a point that is spread evenly on the circle.
:::

On the circle, the means of all powers determine how a random point is spread. The mean of $\frac1{W^k}$ is the mirror image of the mean of $W^k$, so it is $0$ too. And every continuous function on the circle is, up to an error as small as one likes, [a sum of multiples of powers of $W$ and of $\frac1W$](A:top.compact.stone-weierstrass). So its mean is the same for $W$ as for $Z$. The chance of an arc can be caught between the means of two such functions. So $W$ is spread as $Z$ is, and that means:

:::law The average of pointers is a pointer
Spin a pointer $n$ times independently. The average of the $n$ hits is spread exactly as a single hit is.
:::

A thousand such measurements, carefully averaged, are worth exactly as much as one.

:::try median
And yet a thousand spins know very well where the middle is. Show that surely the medians tend to $0$.
+++ A hint
Do not add up the results. Ask each of them a question that has only the answers yes and no.
+++ Ours
Let $\varepsilon > 0$. Ask each spin: is $X_n < \varepsilon$? The chance is $\frac12 + \frac1\pi\arctan\varepsilon$, more than one half. The answers are tosses of a coin. So surely the share of "yes" tends to this chance, and from some moment on more than half of the results lie below $\varepsilon$. In the same way more than half lie above $-\varepsilon$ from some moment on. Then the median lies between $-\varepsilon$ and $\varepsilon$. This holds for $\varepsilon = 1, \frac12, \frac13, \dots$ together.
:::

:::answer 2
**When does an average settle down?** You have now seen averages that settle, some that go to infinity and some that wander for ever. Which property of a single result decides it? Say it as exactly as you can.
:::

# Cut off
@ What is enough?

A bound is enough for rest. An infinite mean destroys it. Between the two lies a wide land: results that can be as large as you like, but with a finite mean. Do their averages settle?

The large results are the trouble. So cut them off. The question is *where*, and the friends at the bus stop, of all people, show what matters.

Take $n$ friends and a cut $b$. A friend with a number up to $b$ reports it, and all others report $0$. If the cut is high, probably nobody is affected by it. If it is low, the reports are nearly bounded, and their average hardly wobbles.

:::try twosides
Call the distance of the average from its own mean the *wobble*. Show two things for the reports.

- Somebody is cut off with at most the chance $\frac nb$.
- The mean square of the wobble is at most $\frac bn$.

+++ A hint
For the second one: the squares of the errors add up. And the mean square of an error is at most the mean square of the report itself.
+++ Ours
*Cut off.* Each friend is above $b$ with the chance $\frac1{b+1} < \frac1b$, and there are $n$ of them.

*Wobble.* Let $Y$ be a report and $m$ its mean. The mean of $(Y - m)^2$ is the mean of $Y^2$ minus $m^2$, so at most the mean of $Y^2$. This is
$$\sum_{k=1}^b k^2 \cdot \frac1{k(k+1)} = \sum_{k=1}^b \frac k{k+1} \le b .$$
For the sum of $n$ independent reports the mean square of the error is at most $nb$, and for the average at most $\frac{nb}{n^2} = \frac bn$.
:::

One wants $\frac nb$ small and $\frac bn$ small. Both together are impossible. But the wobble need not be small in itself. It has to be small *compared with the mean of the reports*, and this mean is $\frac12 + \cdots + \frac1{b+1}$. It grows, though only like the logarithm $\ln b$.

:::piece cut
:::

*Look for a cut that keeps both bars short, first for a thousand friends.* Then take more friends. A window opens, very slowly.

:::try log
Cut at $b = n \ln n$ (rounded down). Show: when $n$ is large, the average of $n$ friends divided by $\ln n$ is probably close to $1$.
+++ A hint
Put $b$ into the two bounds, and divide the wobble by $\ln n$.
+++ Ours
Somebody is cut off with at most the chance $\frac n{b+1} \le \frac1{\ln n}$, and this tends to $0$. The average wobble has at most the mean square $\ln n$. So it is at least $\varepsilon \ln n$ with a chance of at most $\frac{\ln n}{\varepsilon^2 (\ln n)^2} = \frac1{\varepsilon^2 \ln n}$, and this tends to $0$ too. The mean of the reports, $\frac12 + \cdots + \frac1{b+1}$, differs from $\ln b$ by less than $2$, and $\ln b$ is about $\ln n + \ln \ln n$. Divided by $\ln n$ this tends to $1$.

So with a chance that tends to $1$ nobody was cut off, and the average of the true numbers lies between $(1 - 2\varepsilon) \ln n$ and $(1 + 2\varepsilon) \ln n$.
:::

A million friends typically have an average of about $15$, and a million million of about $29$. The logarithms are $13.8$ and $27.6$. So the friends obey a law after all, if one is content with a width and a chance near $1$. Does the quotient also *stay* near $1$?

:::try stays
Show that surely it does not: the average of $n$ friends is infinitely often more than $100 \ln n$.
+++ Ours
As before a single friend can do it. If $N_n \ge 100\,n \ln n$, then the average is at least $100 \ln n$. The chance is at least $\frac1{100\,n\ln n + 1}$. And the sum of $\frac1{n \ln n}$ is infinite, since the terms from $2^k + 1$ to $2^{k+1}$ add up to at least $2^k \cdot \frac1{2^{k+1}(k+1) \ln 2} = \frac1{2(k+1)\ln 2}$. The events are independent, so surely infinitely many of them happen.
:::

So here the two meanings of "settle" part in one and the same example. At each late moment the quotient is probably near $1$. And surely it leaves every bound again and again.

## With a finite mean

Now let $X_1, X_2, \dots$ be independent results with the same chances, whole numbers $0, 1, 2, \dots$ with a *finite* mean $\mu$. Let the cut grow with time: the result number $i$ is cut off at $i$. So let $Y_i = X_i$ if $X_i \le i$, and $Y_i = 0$ if not.

:::try harmless
Show that surely only finitely many results are cut off.
+++ A hint
You know how to write the mean as a sum of chances.
+++ Ours
The mean $\mu$ is the sum of the chances of $X \ge k$ for $k = 1, 2, \dots$ The result number $i$ is cut off if $X_i \ge i + 1$. So the sum of these chances is at most $\mu$, and it is finite. So surely this happens only finitely often.
:::

That is the first bar. For the friends the same sum was infinite. Finitely many changes do not matter for the averages in the long run. So it is enough to look at the averages of the $Y_i$. Now the second bar.

:::try onceagain
Let $T_n = Y_1 + \cdots + Y_n$. With the gates at the squares it does not work. Take gates that grow by a factor $\alpha > 1$, so $n_k = \lfloor \alpha^k \rfloor$ for $k = 1, 2, \dots$ Show that surely the distance of $\frac{T_n}n$ from its own mean tends to $0$ *at the gates*.

You need: for each $\varepsilon$ the sum over $k$ of the chances of an error of at least $\varepsilon$ is finite. Show first that it is at most a constant times
$$\sum_{i \ge 1} \frac{\text{mean of } Y_i^2}{i^2} .$$
+++ A hint
At the gate $n_k$ the chance is at most $\frac1{\varepsilon^2n_k^2}$ times the sum of the means of $Y_i^2$ for $i \le n_k$. Now add over $k$, and ask how often each $i$ occurs, and with which factor.
+++ Another hint
$n_k \ge \frac12\alpha^k$. And the sum of a geometric series is a constant times its largest term.
+++ Ours
As for the coin, the mean square of the error of $T_n$ is at most the sum of the means of $Y_i^2$ for $i \le n$, since the results are independent. So the chance of an error of $\varepsilon$ or more at the gate $n_k$ is at most
$$\frac1{\varepsilon^2 n_k^2} \sum_{i \le n_k} \text{mean of } Y_i^2 .$$
Add this over all $k$. The mean of $Y_i^2$ gets the factor $\frac1{\varepsilon^2}$ times the sum of $\frac1{n_k^2}$ over all $k$ with $n_k \ge i$. For these $k$ we have $\alpha^k \ge i$ and $\frac1{n_k^2} \le \frac4{\alpha^{2k}}$. This is a geometric series with a first term of at most $\frac4{i^2}$ and the ratio $\frac1{\alpha^2}$. So its sum is at most $\frac4{1 - \alpha^{-2}} \cdot \frac1{i^2}$.
:::

:::try twice
Now show that the sum of the $\frac1{i^2}$ times the mean of $Y_i^2$ is at most $2\mu$.
+++ A hint
How much does a single value $m$ of $X$ contribute, for all $i$ together? For which $i$ is it not cut off?
+++ Another hint
$\frac1{m^2} + \frac1{(m+1)^2} + \cdots \le \frac2m$ for each $m \ge 1$.
+++ Ours
Let $X$ have the value $m \ge 1$ with the chance $q_m$. This value counts in $Y_i$ exactly if $i \ge m$. So altogether it contributes
$$q_m\,m^2 \Bigl( \frac1{m^2} + \frac1{(m+1)^2} + \cdots \Bigr) .$$
From the second term on, $\frac1{i^2} \le \frac1{i-1} - \frac1i$, and these differences add up to $\frac1m$. So the bracket is at most $\frac1{m^2} + \frac1m \le \frac2m$, and the contribution is at most $2m\,q_m$. Added over all $m$ this is $2\mu$.
:::

This is the heart of the matter, and it is hardly to be believed at first. The mean of $X^2$ may be infinite. But the value $m$ is let in only from the moment $m$ on, and then its square is already divided by more than $m$. What remains is $m$ itself, and that is what the mean pays for.

:::try squeeze
Finish the proof: surely the averages of the $X_i$ tend to $\mu$.
+++ A hint
The means of the $Y_i$ tend to $\mu$. So do their averages.
+++ Another hint
Between two gates the sum only grows, for the results are not negative. Compare $\frac{T_n}n$ with the values at the gates before and after.
+++ Ours
*At the gates.* The mean of $Y_i$ is the sum of $m\,q_m$ over $m \le i$, and it tends to $\mu$. So the mean of $\frac{T_n}n$ tends to $\mu$ too. By the last two tasks surely $\frac{T_{n_k}}{n_k}$ tends to $\mu$.

*Between them.* Let $n_k \le n \le n_{k+1}$. Since the sum only grows,
$$\frac{n_k}{n_{k+1}} \cdot \frac{T_{n_k}}{n_k} \;\le\; \frac{T_n}n \;\le\; \frac{n_{k+1}}{n_k} \cdot \frac{T_{n_{k+1}}}{n_{k+1}} .$$
The quotient $\frac{n_{k+1}}{n_k}$ tends to $\alpha$. So surely in the long run $\frac{T_n}n$ lies between $\frac\mu\alpha - \varepsilon$ and $\alpha\mu + \varepsilon$, for each $\varepsilon > 0$. This holds for $\alpha = 2, \frac32, \frac43, \dots$ together. So $\frac{T_n}n$ tends to $\mu$.

*Back to the $X_i$.* Surely only finitely many of them differ from the $Y_i$. These add a fixed number to the sum, and divided by $n$ it tends to $0$.
:::

This proof is by Etemadi, from 1981. The theorem is half a century older. Andrei Kolmogorov proved it around 1930.

:::try general
Get rid of the whole numbers and of the sign: let $X$ be any random number for which $|X|$ has a finite mean.
+++ Ours
*Not negative.* Choose $\delta > 0$ and round each result down to a multiple of $\delta$. The rounded results are $\delta$ times whole numbers with a finite mean, so surely their averages settle at their mean. Each average and each mean is changed by rounding by at most $\delta$. So surely the averages of the $X_i$ stay in the long run within $3\delta$ of $\mu$. Do this for $\delta = 1, \frac12, \frac13, \dots$

*Any sign.* Write $X = X^+ - X^-$, where $X^+$ is $X$ if this is positive and $0$ if not, and $X^-$ is $-X$ if $X$ is negative and $0$ if not. Both have finite means, and both averages settle.
:::

And this is the end of the road. The pointer has shown how to get back.

:::try converse
Let $|X|$ have an infinite mean. Show that surely the averages do not tend to any number.
+++ A hint
How large is the sum of the chances of $|X| \ge n$?
+++ Ours
Round $|X|$ up to a whole number. This has an infinite mean too, and the mean is the sum of the chances of $|X| > n$ for $n = 0, 1, 2, \dots$ So the sum of the chances of $|X_n| \ge n$ is infinite. These events are independent, so surely infinitely many happen. But if the averages tended to a number, $\frac{X_n}n$ would tend to $0$, as we saw for the pointer.
:::

:::law When averages settle
Let $X_1, X_2, \dots$ be independent, always with the same chances.

- If $|X_1|$ has a finite mean, then surely the averages tend to the mean of $X_1$.
- If $|X_1|$ has an infinite mean, then surely the averages tend to no number.
:::

There is nothing between "surely" and "surely not". No independent repetition settles with the chance one third.

:::try bag
In a bag there are two coins. One shows heads with the chance $\frac13$, the other with the chance $\frac23$. You draw one coin and toss it again and again. Does the share of heads settle? Where? Does this contradict the law?
+++ Ours
Whichever coin it is, its share surely settles, at $\frac13$ or at $\frac23$. Before the draw both have the chance $\frac12$. So surely the share settles, but it is chance that decides where. The mean of a single toss is $\frac12$, and there the share surely does not settle.

The tosses are not independent as long as one does not know the coin: heads make it more likely that you hold the second one, and with it more heads. So the law does not speak of them.
:::

If you repeat a measurement with a ruler that is a little too short, all errors are in the same bag. The average settles, very quietly, at a wrong number.

# Digits
@ Does a number know?

Choose a number between $0$ and $1$ at random, so that each interval is hit with a chance equal to its length. What do its digits look like? The first digit is $7$ on an interval of the length $\frac1{10}$. And whatever the first digits are, the next one is $7$ on one tenth of what is left. So the digits are independent, and all ten have the same chances. *A random number is a die with ten faces that has been rolled for ever.*

So the share of the sevens surely tends to $\frac1{10}$. The numbers for which this fails can be covered by intervals whose lengths together are as small as you like. One says: it holds for *almost every* number.

:::try blocks
Show: for almost every number the block $1789$ makes up a share of $\frac1{10\,000}$ of all places in the long run.
+++ A hint
Whether the block stands at place $1$ and whether it stands at place $2$ is not independent. For which places is it?
+++ Ours
Whether the block begins at the places $1, 5, 9, 13, \dots$ depends on different digits each time. So these are independent tosses with the chance $\frac1{10^4}$, and surely the share settles there. The same holds for the places $2, 6, 10, \dots$, for $3, 7, 11, \dots$ and for $4, 8, 12, \dots$ These are four shares that settle at the same number, and so does the share of all places.
:::

There are countably many blocks, and countably many bases besides $10$. For each of them the exceptions have the length $0$, so together they have too. *Almost every number has each block of digits with the right share, in every base at once.* Émile Borel proved this in 1909 and called such numbers normal.

:::try swing
Not every number is so. Find one whose share of ones does not settle at all.
+++ A hint
Write long blocks, each much longer than all before it, or at least as long.
+++ Ours
Write one $1$, two $0$, four $1$, eight $0$, and so on, always twice as many. After a block of ones, there are $1 + 4 + \cdots + 4^{j}$ ones among $2 \cdot 4^j - 1$ digits, and that is a share close to $\frac23$. After the following block of zeros the share has fallen to about $\frac13$. So it swings for ever between $\frac13$ and $\frac23$.
:::

## The other digits of the same number

One can also describe a number without choosing a base. Turn $x$ over, take the whole part away, turn over what is left, and so on:
$$x = \cfrac1{a_1 + \cfrac1{a_2 + \cfrac1{a_3 + \cdots}}}$$
So $a_1$ is the whole part of $\frac1x$. If $t$ is what remains, then $a_2$ is the whole part of $\frac1t$, and so on. The numbers $a_1, a_2, \dots$ are called the *quotients* of $x$. If $x$ is not a fraction, this never ends.

What do the averages of the quotients do? For $\sqrt2 - 1$ all quotients are $2$. For $\frac{\sqrt5-1}2$ all are $1$. So these averages are as quiet as can be. And for a number chosen at random?

:::piece quotients
:::

*Try the numbers one after the other, and then draw some at random.* You have seen such pictures before.

How likely is it that $a_1 \ge k$? For this $x$ must be at most $\frac1k$, so the chance is $\frac1k$. *It is the number of a friend at the bus stop.* And the later quotients? They are not independent of the earlier ones. But nearly.

:::try fraction
Suppose that $a_1, \dots, a_n$ are given, and let $t$ be what remains after the step number $n$, a number between $0$ and $1$. Show that
$$x = \frac{p + p'\,t}{q + q'\,t}$$
with whole numbers that depend only on $a_1, \dots, a_n$, and that $0 \le q' \le q$, $q > 0$ and $p'q - pq' = \pm1$.
+++ A hint
Before the first step $x = t$. What happens if you replace $t$ by $\frac1{a+u}$?
+++ Ours
Before the first step $x = t$, so $p = 0$, $p' = 1$, $q = 1$, $q' = 0$, and $p'q - pq' = 1$. Suppose that the formula holds after $n$ steps. The next quotient is $a \ge 1$, and $t = \frac1{a + u}$, where $u$ is the new rest. Put this in and multiply by $a + u$:
$$x = \frac{(ap + p') + p\,u}{(aq + q') + q\,u} .$$
The new four numbers are $ap + p'$, $p$, $aq + q'$ and $q$. The new $q$ is at least as large as the new $q'$, since $a \ge 1$. And $p(aq + q') - (ap + p')q = pq' - p'q$ has only changed its sign.
:::

:::try nearly
Show: whatever the first $n$ quotients are, the next one is at least $k$ with a chance between $\frac1k$ and $\frac2k$.
+++ A hint
The numbers $x$ with the given first quotients form an interval, one for all $t$ from $0$ to $1$. How long is it? And which part of it belongs to $t \le \frac1k$?
+++ Another hint
The distance between the $x$ for $t = 0$ and the $x$ for another $t$ is $\frac t{q(q + q't)}$.
+++ Ours
The distance is
$$\frac{p + p't}{q + q't} - \frac pq = \frac{(p'q - pq')\,t}{q(q + q't)} = \pm\frac t{q(q + q't)} .$$
It grows with $t$. The whole interval has the length for $t = 1$, that is $\frac1{q(q+q')}$. The next quotient is at least $k$ exactly if $t \le \frac1k$, and this part has the length $\frac1{q(kq + q')}$. So the chance is
$$\frac{q + q'}{kq + q'} .$$
For $q' = 0$ this is $\frac1k$, for $q' = q$ it is $\frac2{k+1}$, and in between it grows with $q'$. So it lies between $\frac1k$ and $\frac2k$.
:::

Each new quotient is a new friend who is, whatever has happened before, at least as unlucky as those at the bus stop.

:::try quotients
Conclude: for almost every number the averages of its quotients have no bound.
+++ A hint
Let $c$ be a whole number. What is the chance that $a_n < cn$ for *all* $n$ from $m + 1$ to $M$?
+++ Ours
Whatever came before, $a_n < cn$ has at most the chance $1 - \frac1{cn}$. So the chance that this holds for all $n$ from $m+1$ to $M$ is at most the product of these numbers, and this is at most $e^{-\frac1c\left(\frac1{m+1} + \cdots + \frac1M\right)}$. It tends to $0$ when $M$ grows. So surely $a_n \ge cn$ for infinitely many $n$, and each time the average of the first $n$ quotients is at least $c$. This holds for all $c$ together.
:::

:::law Two kinds of digits
For almost every number between $0$ and $1$ both of these hold.

- In the decimal expansion the share of each digit tends to $\frac1{10}$.
- The averages of the quotients have no bound.
:::

It is the same number, and the same roll of the same die. *Whether an average settles is not a property of the chance alone. It is a property of the question that is put to it.*

And now an uncomfortable remark. The proofs speak of almost every number, and of none by name.

:::try name
For which numbers do you *know* that the share of the digits is right? For which do you know that the averages of the quotients have no bound?
+++ Ours
Make them yourself. The number $0.123456789101112\dots$, all whole numbers written one after the other, has the right shares. (That needs a proof, and D. G. Champernowne gave one in 1933.) For the quotients take $a_n = n$, or anything else that grows.

For numbers that were there before the question, one is rarely so lucky. The number $e$ is an exception for the quotients. Those of $e - 2$ are $1, 2, 1, 1, 4, 1, 1, 6, 1, \dots$, and their averages grow beyond every bound. But nobody knows whether its digits have the right shares. And nobody can prove that $\pi$ contains infinitely many sevens.
:::

# Your turn
@ What do you average?

In each of these four, an average has to be found first. It is not always an average of what the question speaks about.

:::try stick
**The stick.** A stick with the length $1$ is broken at a random place, all places alike. Keep the left part, break it in the same way, keep the left part again, and so on. The mean length after $n$ breaks is $\frac1{2^n}$. Show that surely the $n$-th root of the length tends to $\frac1e = 0.367\dots$, and not to $\frac12$. How do the two fit together?
+++ A hint
The length is a product. What turns products into sums?
+++ Another hint
The mean of $\ln U$ for a random number $U$ between $0$ and $1$ is the integral of $\ln u$ from $0$ to $1$.
+++ Ours
The length is $L_n = U_1U_2\cdots U_n$ with independent random numbers between $0$ and $1$. So
$$\ln \sqrt[n]{L_n} = \frac{\ln U_1 + \cdots + \ln U_n}n$$
is an average. The function $u \ln u - u$ has the derivative $\ln u$, so the mean of $\ln U$ is $-1$. It is finite, although the results have no bound. So surely the averages tend to $-1$, and the $n$-th root tends to $e^{-1}$.

The mean length $\frac1{2^n}$ is made by a few sticks that are much too long. Almost all are far shorter. After $100$ breaks a typical stick is about $\bigl(\frac2e\bigr)^{100}$, or $5 \cdot 10^{-14}$, times as long as the mean says.
:::

:::try bulbs
**Light bulbs.** A bulb burns for a random time and is then replaced at once by a new one. The times are positive, independent, with the same chances and the finite mean $\mu$. Show that the number of bulbs used up until the time $t$, divided by $t$, surely tends to $\frac1\mu$.
+++ A hint
Let $S_n$ be the time when the bulb number $n$ goes out. What do you know about $\frac{S_n}n$?
+++ Another hint
If $K$ bulbs have gone out until the time $t$, then $S_K \le t < S_{K+1}$.
+++ Ours
Surely $\frac{S_n}n$ tends to $\mu$. Let $K$ be the number of bulbs used up until the time $t$. Each bulb has a finite time, so $K$ grows beyond every bound with $t$. From $S_K \le t < S_{K+1}$ follows
$$\frac{S_K}K \le \frac tK < \frac{S_{K+1}}{K+1} \cdot \frac{K+1}K .$$
Both ends tend to $\mu$, and so $\frac tK$ does too. So $\frac Kt$ tends to $\frac1\mu$.
:::

:::try values
**Something new.** Results are drawn independently, always with the same chances, from countably many possible values. Let $D_n$ be the number of *different* values among the first $n$ results. Show that surely $\frac{D_n}n$ tends to $0$. Is a mean needed?
+++ A hint
Number the values. Choose a finite set of values that catches nearly all of the chance.
+++ Ours
Let $\varepsilon > 0$. Choose finitely many values, say $M$, such that a result lies outside them with a chance $q < \varepsilon$. Among the first $n$ results there are at most $M$ different values inside, and outside at most as many as there are results outside. The share of these results surely tends to $q$. So surely
$$\frac{D_n}n \le \frac Mn + (\text{share of the results outside}),$$
and in the long run this is less than $\varepsilon$. Do this for $\varepsilon = 1, \frac12, \frac13, \dots$

No mean is needed, and the values need not even be numbers. It holds for the friends at the bus stop too. Nearly everything that somebody says there has been said before.
:::

:::try run
**The longest run.** Toss a fair coin for ever, and let $R_n$ be the length of the longest unbroken row of heads in the first $n$ tosses. Show that surely $\frac{R_n}{\log_2 n}$ tends to $1$.
+++ A hint
Let $\varepsilon > 0$. What is the chance that the last $\ell$ tosses up to toss number $n$ are all heads, with $\ell$ about $(1 + \varepsilon)\log_2 n$? Is the sum over $n$ finite?
+++ Another hint
For the other direction cut the first $n$ tosses into blocks of the length $\ell$, about $(1 - \varepsilon)\log_2 n$. What is the chance that no block is all heads?
+++ Ours
*Not much longer.* The $\ell$ tosses that end with the toss number $n$, where $\ell \ge (1+\varepsilon)\log_2 n$, are all heads with at most the chance $\frac1{n^{1+\varepsilon}}$. The sum of these is finite. So surely from some $m$ on it never happens again. A run that ends at the toss number $j \le n$, with $j > m$, is then shorter than $(1+\varepsilon)\log_2 n + 1$, and the runs that end before that are at most $m$ long. So in the long run $\frac{R_n}{\log_2 n} \le 1 + 2\varepsilon$.

*Not much shorter.* Let $\varepsilon < 1$ and $\ell = \lfloor(1 - \varepsilon)\log_2 n\rfloor$. A block is all heads with the chance $2^{-\ell} \ge n^{\varepsilon - 1}$. There are at least $\frac n\ell - 1$ blocks, for large $n$ at least $\frac n{2\ell}$, and they are independent. So the chance that none is all heads is at most
$$\bigl(1 - n^{\varepsilon-1}\bigr)^{\frac n{2\ell}} \le e^{-\frac{n^\varepsilon}{2\ell}} .$$
The exponent grows faster than $2\ln n$, so the sum over $n$ is finite. So surely in the long run $R_n \ge \ell$. Do both for $\varepsilon = \frac12, \frac13, \frac14, \dots$
:::

## Still open

**The digits of $\sqrt2$.** It is expected that each digit has the share $\frac1{10}$. As far as we know nobody can prove it for any digit in any base. Émile Borel asked about these digits, and expected in 1950 that every real root of an equation with whole coefficients is normal, if it is not a fraction. For the base $2$ a way to a proof had been proposed twenty years ago. In October 2026 Ralf Stephan showed that the condition on which it rests is false.

**The quotients of $\sqrt[3]2$.** They begin with $1, 3, 1, 5, 1, 1, 4, 1, 1, 8, 1, 14$. The quotient $a_{35}$ is $534$, and $a_{571}$ is $7451$. It looks exactly like a number drawn at random. But as far as we know nobody can prove that these quotients are not all below some bound, neither for $\sqrt[3]2$ nor for any other root of an equation with whole coefficients that is not a fraction and not a root of a quadratic one. In 2023 a proof for many such roots was announced and withdrawn after two days, because it had a gap.

:::answer 3
**When does an average settle down?** Give your answer for the last time. A good one says what "settle" means, what decides it, how one proves it, and what one can do when it fails.
:::

:::ours
**Our answer.** Repeat something independently, always with the same chances. If a single result, counted without its sign, has a finite mean, then surely the averages settle at the mean. If it does not, they surely settle nowhere. For friends who count until a longer wait they go to infinity, and for the pointer they are spread after a thousand spins exactly as after one.

"Settle" can mean two things. At each late moment the average is probably near the mean: if the squares have a finite mean, this needs only that the squares of the errors add up. Or it surely stays near from some moment on: this needs in addition that the chances of large errors at well-chosen moments have a finite sum. If this sum is infinite and the events are independent, then rare things happen again and again, and one single result can outweigh all that came before.

An average settles because it is divided, not because luck is repaid. Where it does not settle, another question may: how many results lie below a line, or what the logarithm does. And if all repetitions hang on the same draw, the average settles at a place that chance has chosen.
:::

:::found
- Half of all people wait longer the very next day, and on average it takes for ever
- How many people have to be asked does not depend on the size of the country
- Ten heads are diluted and not paid back
- A proof with coins that polynomials imitate every continuous curve
- When a lamp surely flashes again, and when it surely stays dark
- The average of a thousand pointers is no better than one pointer, and the middle one of a thousand is
- The cut that proves the law of averages with nothing but a finite mean
- In almost every number the digits settle and the quotients do not
:::
