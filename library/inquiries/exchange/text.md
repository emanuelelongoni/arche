title: Which one first?
question: When may two limits change places?
design: exchange
needs: limits of numbers, continuous functions, slopes, areas under curves, the mean value theorem, exponential function and logarithm; chances for two examples
colour: #b01242
form: chapters

# Ten in, one out
@ Where has everything gone?

At one minute before noon you put ten balls into an urn, with the numbers $1$ to $10$, and take out the ball $1$. At half a minute before noon you put in the balls $11$ to $20$, and take out the ball $2$. At a quarter of a minute before noon come the balls $21$ to $30$, and out goes the ball $3$. And so on, always in half of the time that is left. In a real kitchen this cannot be done, but the plan is perfectly clear.

Each time the urn gains nine balls. *How many balls are in it at noon?*

:::piece urn
:::

:::try noon
Give two answers, each with a good reason. Then look for the mistake in one of them.
+++ A hint
Do not ask how many there are. Ask where the ball $1000$ is at noon.
+++ Ours
*Infinitely many.* After $n$ steps there are $9n$ balls in the urn, and $9n$ grows beyond every bound.

*None.* The ball $1$ went out at the first step, the ball $2$ at the second, and the ball $1000$ at the step $1000$. Nothing that has gone out is put back. So whatever ball you name, it is not in the urn at noon. An urn in which no ball can be found is empty.

There is no mistake in the reasons. The first one says something about the *numbers of balls* at the times before noon. The second one says something about *each ball*. To go from the numbers before noon to the number at noon is a step of its own, and the first answer took it without a word.
:::

The puzzle is from a book by John Littlewood of 1953, and it still starts quarrels. It helps to write down what happens in a dry way. Let $a_n(k)$ be $1$ if the ball $k$ lies in the urn after $n$ steps, and $0$ if not. Then for each $n$
$$a_n(1) + a_n(2) + a_n(3) + \cdots = 9n .$$
And for each $k$ the numbers $a_1(k), a_2(k), a_3(k), \dots$ end in zeros, so their limit is $0$. *First add, then go to the limit: the result is infinite. First go to the limit, then add: the result is $0$.*

To add up endlessly many numbers is itself a limit. So here stand two limits, one behind the other, and it matters which one is taken first.

:::try rules
The balls come in as before, ten at each step, and one goes out. Only you choose which one. Can you choose so that infinitely many remain at noon? So that exactly seven remain? How many are in the urn before noon does not depend on your choice.
+++ Ours
Take out the ball with the highest number each time, $10$, then $20$, then $30$. Then all others stay for ever, and at noon there are infinitely many.

For seven, never touch the balls $1$ to $7$. Take out $8$ at the first step, $9$ at the second, and always the lowest one above $7$. Each ball above $7$ has its turn, and at noon there are the balls $1$ to $7$.

So the numbers $9, 18, 27, \dots$ do not know what will be in the urn at noon.
:::

Nothing was destroyed at any time. The nine balls more are always there, only with higher and higher numbers. They run away along the row of numbers, and whoever stands at one place of the row and waits sees them pass by and then nothing more.

:::law Nothing comes from nothing
Let all numbers $a_n(k)$ be at least $0$, and for each $k$ let $a_n(k) \to b(k)$ as $n$ grows. If $a_n(1) + a_n(2) + \cdots \le T$ for every $n$, then $b(1) + b(2) + \cdots \le T$.
:::

:::try nothing
Prove it. In the limit something can be lost, but nothing can be gained.
+++ A hint
Look only at the first $K$ places.
+++ Ours
For finitely many places there is no danger: $a_n(1) + \dots + a_n(K)$ tends to $b(1) + \dots + b(K)$. As nothing is negative, the left side is at most the whole sum, so at most $T$. So $b(1) + \dots + b(K) \le T$. This holds for each $K$, so also for the endless sum.
:::

## An evening without risk

Now let the entries be negative too. In a fair game you win your stake or lose it, each with the chance $\frac12$. You stake one euro. If you win, you go home. If you lose, you stake two euros, then four, then eight, until you win for the first time.

:::try evening
What have you gained when you go home? Sooner or later you do win, except with the chance $0$. But in a fair game nobody has an advantage. After an evening of at most $n$ rounds, what do you gain on average?
+++ A hint
If you win in the round $k$, you have lost $1 + 2 + \dots + 2^{k-2}$ before. And how much is gone if you lose all $n$ rounds?
+++ Ours
If the first win comes in the round $k$, you win $2^{k-1}$ and have lost $1 + 2 + \dots + 2^{k-2} = 2^{k-1} - 1$. So you go home with one euro more, whenever it happens.

After at most $n$ rounds you have won this euro with the chance $1 - \frac1{2^n}$. With the chance $\frac1{2^n}$ you have lost every round, that is $2^n - 1$ euros. The average is
$$\left(1 - \frac1{2^n}\right)\cdot 1 - \frac1{2^n}\,(2^n - 1) = 0 .$$
So each evening of limited length is fair, however long. And the evening without a limit brings a euro with certainty.
:::

:::piece evening
:::

There the euro is. Nearly everybody has won one, and it has been paid by the few who are still unlucky. They become fewer and fewer, and lose more and more. In the limit nobody belongs to them, and their loss has disappeared with them. This time a gain has come from nothing, because it was a *debt* that ran away.

*Lose something, gain something.* Whenever two limits stand one behind the other, one can ask whether something has slipped out between them. And they stand one behind the other nearly everywhere: endless sums are limits, and so are slopes and areas, and the values of a function near a point.

:::answer 0
A first answer, however rough. **When may two limits change places?**
:::

# Who speaks first
@ What must hold for all at once?

Take a photograph and press the button for more contrast. What is darker than the middle grey becomes darker, what is brighter becomes brighter. Press it again, and again.

:::piece contrast
:::

A grey is a number $x$ between $0$, black, and $1$, white. Our button replaces it by
$$\frac{x^2}{x^2 + (1 - x)^2} .$$

:::try greys
What becomes of a single grey if one presses for ever? Find what is left after $n$ presses.
+++ A hint
Do not look at $x$, but at $u = \frac x{1-x}$, the share of white against the share of black.
+++ Ours
The new share of white against black is $\frac{x^2}{(1-x)^2} = u^2$. So each press squares $u$, and after $n$ presses it is $u^{2^n}$. For $x < \frac12$ we have $u < 1$, and the grey tends to black. For $x > \frac12$ it tends to white. (White itself has no $u$, but it stays white.) The grey $\frac12$ has $u = 1$ and stays as it is.
:::

So *every point of the picture settles*. But look at the picture as a whole. The photograph was soft, with no edge in the sky, and each press makes a soft picture out of a soft one. The limit has hard edges. Something was true of all the pictures and is not true of their limit.

Where do two limits stand one behind the other here? That a function is without a jump at the point $a$ is a statement about a limit: its values at $x$ tend to its value at $a$ when $x$ tends to $a$. So we have the limit of many presses, and the limit $x \to a$.

## A game

Let us play. I claim that after many presses the picture is nearly finished. "Nearly" means: each point has its final grey up to $\frac1{100}$. You doubt it.

*First version.* You show me a point, and then I say how many presses are enough for it. I always win.

*Second version.* I must say first how many presses are enough. After that you show me a point.

:::try second
Show that in the second version you always win.
+++ A hint
For each number $n$ of presses you need a grey that is, for instance, $\frac14$ after $n$ presses, although it will become black.
+++ Ours
The grey $\frac14$ has $u = \frac13$. So look for $x$ with $\left(\frac x{1-x}\right)^{2^n} = \frac13$. Take the root: $\frac x{1-x} = 3^{-1/2^n}$. There is such an $x$, and it is a little below $\frac12$. After $n$ presses it is still $\frac14$ away from its goal.
:::

In the first version the number of presses may depend on the point. In the second one number has to do for all. It is the same sentence with two of its parts exchanged, and that makes the whole difference.

:::law One pace
The functions $f_1, f_2, f_3, \dots$ converge to $f$ *at one pace* on a set if for each $\varepsilon > 0$ there is one $N$ such that $|f_n(x) - f(x)| < \varepsilon$ for all $n \ge N$ and *all* $x$ in the set.
:::

The usual word is *uniformly*. It took a long time to see that a word was needed. In 1821 Augustin-Louis Cauchy published a proof that a convergent sum of continuous functions is continuous. In 1826 Niels Henrik Abel remarked that there seem to be exceptions, sums of waves. What Cauchy had meant by "convergent" is still discussed. The distinction was worked out by Karl Weierstrass, and in their own ways by Philipp Ludwig von Seidel and George Gabriel Stokes.

## The table and its corner

Let us look at the matter from above. Two limits, one behind the other, always make a table. Let $t(m, n)$ be the number in the row $m$ and the column $n$. Suppose that each row settles: for fixed $m$ and growing $n$, $t(m, n) \to r(m)$. And each column settles: for fixed $n$ and growing $m$, $t(m, n) \to s(n)$. We imagine the numbers $r(m)$ written along the right edge of the endless table, and the numbers $s(n)$ along the lower edge. One order asks for the limit of the $r(m)$, down the right edge. The other one asks for the limit of the $s(n)$, along the lower edge. Both walks lead to the same corner.

Say that the *corner has the value* $L$ if for each $\varepsilon > 0$ all entries that are far enough down *and* far enough to the right lie within $\varepsilon$ of $L$. One may then come to the corner by any road.

:::try mixture
Look at the table $t(m, n) = \frac{mn}{m^2 + n^2}$. What does one find along the two edges? Has the corner a value?
+++ A hint
Walk along the diagonal.
+++ Ours
If $m$ is fixed and $n$ grows, the denominator wins, and the row tends to $0$. The columns do so too. So both edges carry only zeros, and both orders give $0$.

But on the diagonal, for $m = n$, all entries are $\frac12$. For $n = 2m$ they are $\frac25$. So the corner has no value. Two orders can agree by good luck.
:::

:::try laterow
Suppose that the columns settle *at one pace*: for each $\varepsilon > 0$ there is an $M$ such that $|t(m, n) - s(n)| < \varepsilon$ for all $m \ge M$ and all $n$. And let each row settle, in its own time. Show that the corner has a value.
+++ A hint
Compare two late rows first. How far apart are their ends $r(m)$ and $r(m')$?
+++ Another hint
So the numbers $r(m)$ crowd together and have a limit $L$. Now walk from $t(m, n)$ to $L$ over the row $M$. Which steps are short, and when?
+++ Ours
Let $m$ and $m'$ be at least $M$. Then $t(m, n)$ and $t(m', n)$ are both within $\varepsilon$ of $s(n)$, so they differ by less than $2\varepsilon$, for each $n$. Let $n$ grow: $|r(m) - r(m')| \le 2\varepsilon$. So the $r(m)$ crowd together. Numbers that crowd together have a limit. Call it $L$. Then $|r(M) - L| \le 2\varepsilon$.

Now keep the *one* row $M$. It settles, so there is an $N$ with $|t(M, n) - r(M)| < \varepsilon$ for all $n \ge N$. For $m \ge M$ and $n \ge N$ we walk
$$t(m,n) \to s(n) \to t(M,n) \to r(M) \to L$$
with steps shorter than $\varepsilon$, $\varepsilon$, $\varepsilon$, and at most $2\varepsilon$. So $|t(m, n) - L| < 5\varepsilon$.
:::

The order of the choices is the whole secret. First comes $M$, so late that it is good for all columns. Then this row is held fast, and only then does one ask how long *it* needs. If $M$ depended on $n$, one would run in a circle.

:::try backwards
And the other direction: if all rows and all columns settle and the corner has a value, then the columns settle at one pace.
+++ A hint
Beyond some column $N$ the corner itself takes care of it. How many columns are left?
+++ Ours
Let $|t(m, n) - L| < \varepsilon$ for $m \ge M$ and $n \ge N$. For $n \ge N$ let $m$ grow: $|s(n) - L| \le \varepsilon$. So $|t(m, n) - s(n)| < 2\varepsilon$ for all $m \ge M$ and all $n \ge N$ at once. There remain the columns $1$ to $N - 1$. Each of them needs its own time, but there are only finitely many. Take the longest of these times.
:::

Rows and columns play the same part. So we have a complete answer for tables.

:::law The corner
Let all rows and all columns of a table settle. Then these say the same:
1. The columns settle at one pace.
2. The rows settle at one pace.
3. The corner has a value.

If they hold, both orders give this value.
:::

And the photograph? If a sequence of continuous functions $f_n$ tends to $f$ at one pace, then *$f$ is continuous*. For let $x_1, x_2, x_3, \dots$ tend to $a$, and look at the table with $t(m, n) = f_n(x_m)$. For fixed $n$ it settles at $f_n(a)$. For fixed $m$ it settles at $f(x_m)$, at one pace. So the corner has a value, and it is the limit of the $f(x_m)$ and also of the $f_n(a)$. The latter tend to $f(a)$. So $f(x_m) \to f(a)$, without a jump. The picture got its edges because the greys near the middle need longer and longer.

:::read R:dev.ana.exchange.limits.syrup-and-water | Does it matter which limit is taken first?
The same theorem for points that approach another point in any space with a distance. It begins with a jug of infinitely much syrup and infinitely much water.
:::

# Lighthouses
@ What if somebody vouches for everyone?

For an endless sum the condition takes a very handy form. Let $a_n(1) + a_n(2) + a_n(3) + \cdots$ be a sum for each $n$, and let each single term settle, $a_n(k) \to b(k)$. In the urn the total ran away to ever higher $k$. That cannot happen if the high places are too poor to hold anything.

:::law With caps
Suppose that there are numbers $M_1, M_2, M_3, \dots$ with a finite sum such that $|a_n(k)| \le M_k$ for all $n$ and all $k$. If $a_n(k) \to b(k)$ for each $k$, then
$$a_n(1) + a_n(2) + a_n(3) + \cdots \;\to\; b(1) + b(2) + b(3) + \cdots$$
:::

:::try caps
Derive it from the corner. Which table do you take?
+++ A hint
Let the entry in the row $K$ and the column $n$ be the sum of the first $K$ terms.
+++ Ours
Let $t(K, n) = a_n(1) + \dots + a_n(K)$. For a fixed $K$ this is a sum of $K$ terms, so it tends to $b(1) + \dots + b(K)$ as $n$ grows. For a fixed $n$ it tends to the whole sum, and the error is
$$|a_n(K+1) + a_n(K+2) + \cdots| \le M_{K+1} + M_{K+2} + \cdots$$
The right side does not contain $n$, and it tends to $0$. So the columns settle at one pace. By the law of the corner both orders give the same value.
:::

The theorem has the name of Jules Tannery. The balls had no such caps: each $a_n(k)$ is at most $1$, but the sum $1 + 1 + 1 + \cdots$ is not finite.

:::try bank
A bank pays $100$ percent interest in a year, so one euro becomes two. If it pays half of that twice, the euro becomes $\left(1 + \frac12\right)^2 = 2.25$. What happens if the year is divided into more and more parts? Show for each $x \ge 0$ that
$$\left(1 + \frac xn\right)^n \to 1 + x + \frac{x^2}2 + \frac{x^3}{2 \cdot 3} + \frac{x^4}{2 \cdot 3 \cdot 4} + \cdots$$
+++ A hint
Multiply out. How often does $\left(\frac xn\right)^k$ occur?
+++ Ours
The term with $\left(\frac xn\right)^k$ occurs as often as one can choose $k$ of the $n$ brackets. So
$$a_n(k) = \frac{n(n-1)\cdots(n-k+1)}{k!}\cdot\frac{x^k}{n^k} = \frac{x^k}{k!}\cdot\frac nn\cdot\frac{n-1}n\cdots\frac{n-k+1}n$$
for $k \le n$, and $0$ for $k > n$. For fixed $k$ each of the last fractions tends to $1$, so $a_n(k) \to \frac{x^k}{k!}$. And they are at most $1$, so $M_k = \frac{x^k}{k!}$ is a cap for all $n$. These caps have a finite sum, since from some $k$ on each is less than half of the one before. For $x = 1$ the euro becomes at most $2.71828\dots$ euros.
:::

## The lake

Now something more beautiful. You stand at night on the shore of a round lake. Its shore is $2$ kilometres long. Exactly opposite you is a lighthouse. A lamp at the distance $d$ gives you the light $\frac1{d^2}$. The lake has the diameter $\frac2\pi$, so you receive the light $\frac{\pi^2}4$.

Now the lake grows. Its shore becomes twice as long, $4$ kilometres, and two lighthouses stand on it, one kilometre from you along the shore on each side. Then the shore is $8$ kilometres long, with four lighthouses, always two kilometres from one to the next, and you in the middle between two of them. And so on.

:::piece shore
:::

*Let the lake grow and watch the light.* It does not change.

:::try altitude
Begin with a triangle. It has a right angle with the short sides $a$ and $b$, and the height on the long side is $h$. Show that
$$\frac1{h^2} = \frac1{a^2} + \frac1{b^2} .$$
So one lamp at the foot of the height gives the same light, at the right angle, as two lamps at the other corners.
+++ A hint
Calculate the area in two ways.
+++ Ours
The long side is $c$ with $c^2 = a^2 + b^2$. Twice the area is $ab$ and also $ch$. So $\frac1{h^2} = \frac{c^2}{a^2b^2} = \frac{a^2 + b^2}{a^2b^2} = \frac1{b^2} + \frac1{a^2}$.
:::

:::try growing
Use it to show that the light stays the same when the lake doubles. In the picture the small lake lies in the large one and touches it where you stand, at $O$. The centre $C$ of the large lake lies on the shore of the small one, opposite you. Draw a line through $C$ and a lighthouse $P$ of the small lake. It meets the shore of the large lake at two points $A$ and $B$.
+++ A hint
Which angles do you know, if $OC$ is a diameter of the small circle and $AB$ a diameter of the large one?
+++ Another hint
Then ask whether the points $A$ and $B$, for all the $P$ together, stand at equal distances. Compare the angle at $C$ with the angle in the centre of the small circle.
+++ Ours
$AB$ is a diameter of the large circle, so the angle at $O$ in the triangle $AOB$ is a right angle. $OC$ is a diameter of the small circle, so the angle $OPC$ is a right angle, and $OP$ is the height of this triangle. So the lamp at $P$ gives as much light as two lamps at $A$ and $B$ together. (If $P$ is $C$ itself, take the line that is perpendicular to $OC$.)

Now the places. If the small lake has $N$ lighthouses, neighbours are seen from its centre under the angle $\frac{2\pi}N$. From $C$, a point on its circle, they are seen under half of this angle. So the lines through $C$ make angles of $\frac{2\pi}{2N}$ with their neighbours, and they mark $2N$ points on the large circle at equal distances. The large shore is twice as long, so the distance along the shore is again two kilometres. And the picture is symmetric about the line $OC$ with no lamp at $O$, so you are again in the middle between two of them.
:::

So with each doubling the light remains $\frac{\pi^2}4$. And the lake becomes so large that its shore looks straight. In the limit you stand on a straight shore, with lighthouses at the distances $1, 3, 5, 7, \dots$ on both sides. They give the light $2\left(1 + \frac19 + \frac1{25} + \frac1{49} + \cdots\right)$.

Is this $\frac{\pi^2}4$? Now you know enough to be careful. Light could have run away. Imagine an additional lamp on each lake, exactly opposite you, and so strong that you always receive the light $1$ from it. On the straight shore it is nowhere.

:::try straight
Show that no light has been lost. Then find $1 + \frac14 + \frac19 + \frac1{16} + \cdots$
+++ A hint
You need a cap for each lighthouse that is good for all lakes. How much shorter than the way along the shore can the straight way be?
+++ Another hint
On a circle the straight way is at least $\frac2\pi$ times the way along the shorter arc.
+++ Ours
Let the lake have the diameter $D$. A lighthouse at the distance $s$ along the shorter arc is seen at the straight distance $D \sin\frac sD$, and $\frac sD$ is at most $\frac\pi2$. Between $0$ and $\frac\pi2$ the curve of the sine lies above the straight line from its beginning to its end, so $\sin x \ge \frac2\pi x$. So the straight distance is at least $\frac2\pi s$, and the light of this lamp is at most $\frac{\pi^2}{4s^2}$. The pair of lamps at the distance $s = 2k - 1$ gives at most $M_k = \frac{\pi^2}{2(2k-1)^2}$, on every lake. These caps have a finite sum.

As the lake grows, the straight distance tends to $s$, since $\frac{\sin x}x \to 1$ for $x \to 0$. So by the law with caps the light tends to $2\left(1 + \frac19 + \frac1{25} + \cdots\right)$. It was $\frac{\pi^2}4$ all the time. So $1 + \frac19 + \frac1{25} + \cdots = \frac{\pi^2}8$.

Let $S$ be the sum of all $\frac1{k^2}$. The even numbers contribute $\frac14 + \frac1{16} + \frac1{36} + \cdots = \frac S4$. So $\frac34 S = \frac{\pi^2}8$, and $S = \frac{\pi^2}6$.
:::

:::law The sum of the squares turned over
$$1 + \frac1{2^2} + \frac1{3^2} + \frac1{4^2} + \cdots = \frac{\pi^2}6 .$$
:::

Pietro Mengoli had asked for this number in 1650, and Leonhard Euler found it in 1734. The road over the lake is from a note by Johan Wästlund of 2010. The circle has disappeared from the sum, and its $\pi$ has stayed.

# The same pieces
@ May one add in any order?

Here is a stick of length $1$. It has been cut into endlessly many pieces, one of the length $\frac1{m^k}$ for each pair of whole numbers $m \ge 2$ and $k \ge 2$. So there are pieces of the length $\frac14, \frac18, \frac1{16}, \dots$, and $\frac19, \frac1{27}, \dots$, and another one of the length $\frac1{16}$, since $4^2$ is $16$ too.

:::piece stick
:::

*Sort the pieces in another way.* One can sort them by $m$ or by $k$. That the stick remains equally long is clear, if it is a stick. But is it clear for sums? To add up by $m$ and to add up by $k$ means to take two limits in two orders.

:::law Without debts
Let $x(m, k) \ge 0$ be the entries of a table. Add up each row, and then the sums of the rows. Or add up each column, and then the sums of the columns. Or go through all places in any single row of steps. The results are the same number, or all are infinite.
:::

:::try nodebts
Prove it. Look for a number that is defined without any order, and show that every order leads to it.
+++ A hint
Take *finitely many* places and add up their entries. Consider all such finite sums. What is the least number that none of them exceeds?
+++ Ours
Let $B$ be the least number that no finite sum exceeds, or infinite if there is none.

*No order gives more.* Take the first $R$ rows, and in each of them the first $C$ entries. This is a finite sum, so at most $B$. Let $C$ grow: the first $R$ rows together give at most $B$. Let $R$ grow: rows first gives at most $B$.

*No order gives less.* Any finite set of places lies in finitely many rows, and in each row it is worth at most as much as the row. So rows first gives at least each finite sum, and so at least $B$.

For columns first it is the same with the words exchanged. And whoever goes through all places in one row of steps has only finite sums before them, and passes sooner or later over each finite set.
:::

A sum without debts can be infinite, but it cannot be undecided. So one may turn it over, and calculate in the more convenient order.

:::try powers
Show that the pieces really fill a stick of length $1$. Then sort by $k$. What do you learn about the sums $\frac1{2^k} + \frac1{3^k} + \frac1{4^k} + \cdots$?
+++ A hint
All the pieces for one $m$ form a series in which each term is the $m$-th part of the one before.
+++ Another hint
$\frac1{m(m-1)} = \frac1{m-1} - \frac1m$.
+++ Ours
For one $m$ we get $\frac1{m^2} + \frac1{m^3} + \cdots = \frac1{m^2}\cdot\frac1{1 - \frac1m} = \frac1{m(m-1)} = \frac1{m-1} - \frac1m$. If one adds this for $m = 2, 3, 4, \dots$, nearly all cancels:
$$\left(1 - \tfrac12\right) + \left(\tfrac12 - \tfrac13\right) + \left(\tfrac13 - \tfrac14\right) + \cdots = 1 .$$
Sorted by $k$, the same pieces give the sums $\frac1{2^k} + \frac1{3^k} + \cdots$, one for each $k \ge 2$. The first is $\frac{\pi^2}6 - 1 = 0.6449\dots$, the second $0.2020\dots$, the third $0.0823\dots$ The others are not easy to name. But all of them together make exactly $1$.
:::

There is a third way to sort them, and it leads to a small miracle. Write down all numbers that are powers of a smaller number, each of them once:
$$4,\ 8,\ 9,\ 16,\ 25,\ 27,\ 32,\ 36,\ 49,\ \dots$$
Subtract $1$ from each, and turn it over: $\frac13, \frac17, \frac18, \frac1{15}, \frac1{24}, \frac1{26}, \dots$

:::try goldbach
Show that $\frac13 + \frac17 + \frac18 + \frac1{15} + \frac1{24} + \frac1{26} + \frac1{31} + \cdots = 1$.
+++ A hint
Each $m \ge 2$ can be written in exactly one way as $m = r^j$, where $r$ is *not* a power of a smaller number and $j \ge 1$. Call $r$ the root of $m$. Sort by roots.
+++ Another hint
For a power $q$ we have $\frac1{q-1} = \frac1q + \frac1{q^2} + \frac1{q^3} + \cdots$. If $r$ is the root of $q$, what are the exponents of $r$ here?
+++ Ours
For one root $r$, the pieces of the stick are $\frac1{m^k}$ with $m = r^j$, so they are $\frac1{r^{jk}}$ with $j \ge 1$ and $k \ge 2$.

The numbers in the list with the root $r$ are $q = r^i$ with $i \ge 2$. They contribute
$$\frac1{q - 1} = \frac1q + \frac1{q^2} + \frac1{q^3} + \cdots, \qquad\text{that is, the pieces } \frac1{r^{il}} \text{ with } i \ge 2,\ l \ge 1 .$$
These are the *same* pieces, with $k = i$ and $j = l$. Nothing is negative, so the order does not matter. So the sum over the list is the length of the stick, $1$.
:::

Euler published this in 1737, and he said that he had it from Christian Goldbach. The numbers in the list follow each other in no simple rhythm. The sum does not mind.

## With debts

If entries can be negative, the evening of the players is a warning. But there is a simple protection.

:::try signs
Let the entries of a table have any signs, and let the sum of their *sizes* $|x(m, k)|$ be finite, in one order, and so in each. Show that the entries themselves have the same sum in each order.
+++ A hint
Every number is its gain minus its debt.
+++ Ours
Let $g(m, k)$ be $x(m, k)$ where this is positive, and $0$ elsewhere. Let $d(m, k)$ be $-x(m, k)$ where $x(m, k)$ is negative, and $0$ elsewhere. Then $x = g - d$, and neither $g$ nor $d$ is ever negative. Both are at most $|x|$, so both have finite sums $G$ and $D$, the same in every order. So the sum of the $x(m, k)$ is $G - D$ in every order.
:::

So one first forgets the signs, turns the table as one likes, and looks whether the result is finite. If it is, one may turn the true table as well. If not, all is open.

:::read R:dev.ana.series.rearrangement.the-head-start | May the terms of an infinite sum be moved?
What happens to a single row of numbers if the sum of the sizes is infinite. Then an order can be found for every result that one likes.
:::

:::answer 1
**When may two limits change places?** You have seen balls and debts that run away, a corner with a value, caps, and tables without debts. What would you say now?
:::

# A quarter turn
@ What is the difference, if the orders disagree?

To find the volume of a loaf, one can cut it into slices from left to right, or from front to back. One finds the area of each slice and adds up the slices. Each is an area of areas, and an area is a limit. So again there are two orders. That they agree is so plain for a loaf that one needs courage to ask why.

Let $f(x, y)$ be the height of the loaf over the point $(x, y)$ of a rectangle, and let $f$ be continuous, on the border of the rectangle too.

:::try spread
Let $\varepsilon > 0$. Show that one can cut the rectangle, by finitely many lines parallel to its sides, into small rectangles such that in each of them $f$ varies by less than $\varepsilon$.
+++ A hint
Suppose that it cannot be done for some rectangle. Cut this one into four quarters. What can you say about the quarters?
+++ Another hint
You get smaller and smaller rectangles in which it cannot be done. They close in on a point. What does $f$ do near this point?
+++ Ours
Call a rectangle *difficult* if it cannot be done there. If all four quarters of a rectangle are easy, the rectangle is easy too: take all the lines and make them long enough to go through it. Longer lines only make the pieces smaller. So a difficult rectangle has a difficult quarter, this one has another, and so on.

These rectangles, with their borders, lie one in the other and shrink to a point. As $f$ is continuous at this point, $f$ varies by less than $\varepsilon$ in a whole neighbourhood of it. From some step on the rectangles lie in this neighbourhood. But then nothing has to be cut at all, and they are easy. That is a contradiction. So no rectangle is difficult.
:::

:::law Slices
If $f$ is continuous on a rectangle with its border, then
$$\int_a^b\left(\int_c^d f(x, y)\,dy\right)dx = \int_c^d\left(\int_a^b f(x, y)\,dx\right)dy .$$
:::

:::try slices
Prove it. What do the two sides have in common, on a small rectangle on which $f$ lies between two numbers $u$ and $v$?
+++ Ours
(The inner areas change continuously with $x$ or $y$, by the last task, so the outer areas make sense.)

If $u \le f \le v$ on a rectangle with the area $A$, then both sides lie between $uA$ and $vA$. So they differ by at most $(v - u)A$.

And both sides add up: if one cuts the rectangle by a line, each side is the sum of its values for the two parts. So cut as in the last task. On each small rectangle the two sides differ by at most $\varepsilon$ times its area. In all they differ by at most $\varepsilon\,(b-a)(d-c)$. This holds for every $\varepsilon$.
:::

One pace again: one $\varepsilon$ was good for all the little rectangles together. And what one may turn over, one may use.

:::try wave
The waves of $\frac{\sin x}x$ become lower and lower. No formula gives the area under this curve up to a point $R$. Nevertheless find its limit as $R$ grows. Use that $\frac1x = \int_0^\infty e^{-xy}\,dy$ for $x > 0$, and turn over.
+++ A hint
Take first $0 \le x \le R$ and $0 \le y \le B$, and the function $e^{-xy}\sin x$. The formula
$$\int_0^R e^{-xy}\sin x\,dx = \frac{1 - e^{-Ry}(\cos R + y \sin R)}{1 + y^2}$$
can be tested by taking the slope with respect to $R$.
+++ Another hint
In both orders you need an estimate for the error. Useful are $\left|\frac{\sin x}x\right| \le 1$ and $|\cos R + y \sin R| \le \sqrt{1 + y^2}$.
+++ Ours
On the rectangle the law of the slices holds. With $\int_0^B e^{-xy}\,dy = \frac{1 - e^{-Bx}}x$ it says
$$\int_0^R \frac{\sin x}x\left(1 - e^{-Bx}\right)dx = \int_0^B \frac{1 - e^{-Ry}(\cos R + y\sin R)}{1 + y^2}\,dy .$$
Let $B$ grow. On the left the error is at most $\int_0^R e^{-Bx}\,dx \le \frac1B$. So
$$\int_0^R\frac{\sin x}x\,dx = \int_0^\infty\frac{dy}{1 + y^2} - \int_0^\infty\frac{e^{-Ry}(\cos R + y\sin R)}{1 + y^2}\,dy .$$
The first area is $\frac\pi2$, since $\frac1{1+y^2}$ is the slope of the angle whose tangent is $y$. The second is at most $\int_0^\infty e^{-Ry}\,dy = \frac1R$ in size. So the area under the waves tends to $\frac\pi2$, and at $R$ it is wrong by at most $\frac1R$.
:::

## The loaf with a bad corner

Now a loaf that has no height at one corner. Over the square with the sides from $0$ to $1$ take
$$f(x, y) = \frac{x^2 - y^2}{(x^2 + y^2)^2} .$$
Near the corner $(0, 0)$ it is very high on the side where $x$ is larger, and very low where $y$ is larger.

:::try square
Calculate the volume in both orders. It helps that $\frac y{x^2 + y^2}$, for fixed $x$, has the slope $f(x, y)$ in the direction of $y$.
+++ Ours
For fixed $x > 0$ the inner area is $\int_0^1 f\,dy = \frac1{x^2 + 1}$. Then $\int_0^1\frac{dx}{1 + x^2} = \frac\pi4$.

If one exchanges $x$ and $y$, $f$ changes its sign. So the other order gives $-\frac\pi4$.
:::

The same loaf has the volume $\frac\pi4$ or $-\frac\pi4$. The difference is $\frac\pi2$. That is a right angle. *Where in this loaf is there an angle?*

:::piece corner
:::

Cut the bad corner away: keep only what lies to the right of $x = a$ and above $y = b$. Pull the point $(a, b)$ in the picture. The volume of the rest can be calculated, and it depends only on the *direction* in which one sees the point from the corner.

:::try angle
Let $\theta(x, y)$ be the angle between the $x$-axis and the line from the corner to $(x, y)$. Its slope in the direction of $x$ is $-\frac y{x^2 + y^2}$. Find the volume over the rectangle from $(a, b)$ to $(1, 1)$, with angles only. Then explain the two orders.
+++ A hint
If you go first along $y$ and then along $x$, or the other way, only the values of $\theta$ at the four corners of the rectangle remain.
+++ Ours
The slope of $-\frac y{x^2+y^2}$ in the direction of $y$ is $-f$. So $-f$ is the slope of a slope of $\theta$. Take the area along $y$: this gives the slope of $\theta$ in the direction of $x$, at the upper border minus the lower one. Then take the area along $x$. What remains are four corners:
$$-\text{volume} = \theta(1, 1) - \theta(a, 1) - \theta(1, b) + \theta(a, b) .$$
If $a$ and $b$ tend to $0$, then $\theta(1,1) = \frac\pi4$ stays, $\theta(a, 1)$ tends to $\frac\pi2$, and $\theta(1, b)$ to $0$. So the volume tends to
$$\frac\pi4 - \theta(a, b), \qquad\text{as nearly as one likes.}$$
Whoever takes the area along $y$ first lets $b$ tend to $0$ first, with $a$ fixed. Then $\theta(a, b)$ becomes $0$, and the volume $\frac\pi4$. Whoever begins with $x$ lets $a$ go first. Then $\theta(a, b)$ becomes a right angle, and the volume $-\frac\pi4$. Between these there is every other direction, and one can bring back every volume from $-\frac\pi4$ to $\frac\pi4$.
:::

The corner has no value, but it does have a memory. It keeps the direction from which one comes. The two orders are the two extreme directions, along the one side and along the other, and what they differ by is the turn from one side to the other.

## Slopes of slopes

Four corners appeared, and they are the key to another exchange. Take a hill with the height $F(x, y)$. The slope in the direction of $x$ is $F_x$. How this slope changes if one moves in the direction of $y$ is again a slope, and we write $F_{xy}$ for it. In the other order one gets $F_{yx}$. So $F_{xy}$ says how the path to the east becomes steeper when one steps north, and $F_{yx}$ how the path to the north becomes steeper when one steps east. Why should these have anything to do with each other?

:::law The slopes of the slopes
If $F_{xy}$ and $F_{yx}$ exist and are continuous near a point, they are equal there.
:::

:::try mixed
Prove it with slices. What do both give, if one takes their volume over a small rectangle?
+++ A hint
As with the angle: four corners remain.
+++ Ours
Take a rectangle with the corners $(p, q)$ and $(p + h, q + k)$. The volume under $F_{xy}$, along $y$ first and then along $x$, is
$$F(p+h, q+k) - F(p, q+k) - F(p+h, q) + F(p, q) .$$
The volume under $F_{yx}$, along $x$ first and then along $y$, is the same number, because in the four corners nothing tells which direction came first. By the law of the slices the order does not matter for continuous functions. So $F_{xy}$ and $F_{yx}$ have the same volume over *each* small rectangle. If the one were larger than the other at a point, it would be larger in a whole neighbourhood, and the volumes there would differ.
:::

Euler and Alexis Clairaut published proofs in 1740, and for more than a century others followed, all with gaps. In 1867 Ernst Lindelöf took the proofs apart and showed a function for which the two are different. Six years later Hermann Amandus Schwarz gave a proof without a gap.

:::try saddle
Here is such a function: $F(x, y) = xy\,\frac{x^2 - y^2}{x^2 + y^2}$, and $F(0, 0) = 0$. Find $F_x$ at the points $(0, y)$ and $F_y$ at the points $(x, 0)$. What are the two slopes of slopes at $(0, 0)$?
+++ Ours
For $y \ne 0$ we have $\frac{F(x, y) - F(0, y)}x = y\,\frac{x^2 - y^2}{x^2 + y^2} \to -y$ as $x \to 0$. So $F_x(0, y) = -y$, and this holds for $y = 0$ too, since $F$ is $0$ on the axes. Its slope in the direction of $y$ is $-1$. In the same way $F_y(x, 0) = x$, with the slope $1$. So $F_{xy} = -1$ and $F_{yx} = 1$. Around the point the two agree everywhere, but they are not continuous at the point itself.
:::

One can feel this theorem on the lips. Hang a small weight on a rubber band and warm the band with a hair dryer. It does not become longer, as a wire would. It becomes shorter, so when it is warm it pulls more strongly. John Gough described this in 1805.

From physics we take this: for a rubber band there is a function $F(L, T)$ of its length and its temperature whose slope in the direction of $L$ is the force $f$ with which it pulls. The slope in the direction of $T$ is $-S$, where $S$ is a quantity called entropy. At a fixed length, $S$ grows with the temperature. And if one stretches the band quickly, so that no heat can flow, $S$ stays as it is.

:::try rubber
What happens if you stretch a rubber band quickly? Predict it, and then hold it to your lips.
+++ A hint
Write down what the equality of $F_{LT}$ and $F_{TL}$ says about $f$ and $S$.
+++ Ours
The slope of $f$ in the direction of $T$ is equal to the slope of $-S$ in the direction of $L$. By the experiment with the hair dryer the first is positive. So if one stretches the band at a fixed temperature, $S$ becomes smaller. But in a quick stretch $S$ stays the same. So the temperature must make up for the loss, and it rises. *The band becomes warm.* If one lets it shrink again, it becomes cool. Both can be felt.

Two observations that seem to have nothing in common, a warm band that pulls and a pulled band that warms, are one and the same number, read in two orders.
:::

:::read R:dev.ana.linearise.symmetric.four-corners | Why does the order of two slopes not matter?
The theorem in any number of directions, with less than continuity, and what the four corners say about hills and passes.
:::

# Low and steep
@ What does the limit know about slopes?

Somebody measures the place of a runner a hundred times in each second, and never errs by more than one centimetre. That is excellent. From the places one calculates the speed: the way between two measurements, divided by the time. How large can the error of the speed be? The way between two measurements can be wrong by two centimetres, and it is divided by a hundredth of a second. That makes two metres per second. With a thousand measurements in each second it is twenty.

:::piece speed
:::

*Make the wave lower and faster.* The place looks better and better, and the speed worse and worse.

Areas do not have this trouble. If $f_n$ and $f$ differ by less than $\varepsilon$ everywhere from $a$ to $b$, then the areas under them differ by at most $\varepsilon\,(b - a)$. *So the area of a limit at one pace is the limit of the areas.* But for slopes the closeness of the heights says nothing.

:::try quick
Give functions that tend to $0$ at one pace on the whole line, while their slopes at $0$ grow beyond every bound.
+++ Ours
For instance $f_n(x) = \frac1n\sin(n^2x)$. Its values are at most $\frac1n$ in size. Its slope is $n\cos(n^2x)$, and at $0$ this is $n$.
:::

And yet one would like to take the slopes of endless sums, term by term. So one has to demand the pace from the slopes.

:::law The slope of a limit
Let $f_1, f_2, f_3, \dots$ be functions on an interval of finite length that have slopes everywhere. Let the slopes $f_n'$ converge *at one pace* to a function $g$, and let the values $f_n(c)$ converge for one point $c$. Then the $f_n$ converge at one pace to a function $f$, and $f$ has the slope $g$ everywhere.
:::

A slope is a limit of quotients. So let $c$ be any point of the interval, and look at
$$q_n(x) = \frac{f_n(x) - f_n(c)}{x - c}, \qquad x \ne c .$$
For $x \to c$ this tends to $f_n'(c)$. We want to go to the limit with $n$ first, and with $x$ afterwards.

:::try quotients
Show that the functions $q_n$ settle at one pace, for all $x \ne c$ together, however close to $c$.
+++ A hint
Compare $q_n$ with $q_m$, and not with a limit. We do not know yet that there is one.
+++ Another hint
$q_n(x) - q_m(x)$ is the quotient of the *one* function $f_n - f_m$. What does the mean value theorem say?
+++ Ours
Let $h = f_n - f_m$. Then $q_n(x) - q_m(x) = \frac{h(x) - h(c)}{x - c}$. By the mean value theorem this is $h'(z) = f_n'(z) - f_m'(z)$ at some point $z$ between $c$ and $x$. The slopes converge at one pace. So for each $\varepsilon > 0$ there is an $N$ with $|f_n'(z) - f_m'(z)| < \varepsilon$ for all $n, m \ge N$ and *all* $z$. We do not know where $z$ lies, and we need not know it. So $|q_n(x) - q_m(x)| < \varepsilon$ for all $x$.

So for each $x$ the numbers $q_n(x)$ crowd together and have a limit $q(x)$. Let $m$ grow: $|q_n(x) - q(x)| \le \varepsilon$ for all $n \ge N$ and all $x$.
:::

:::try finish
Finish the proof.
+++ A hint
Begin with the point $c$ at which the values converge, and get back $f_n(x)$ from $q_n(x)$. Then the last step is a table.
+++ Ours
Let the values converge at $c$. As $f_n(x) = f_n(c) + (x - c)\,q_n(x)$ and $|x - c|$ is at most the length of the interval, the $f_n$ converge at one pace to some function $f$. In particular the values converge at *every* point. So from now on $c$ can be any point.

The quotients of $f$ are $\frac{f(x) - f(c)}{x - c} = q(x)$. Let $x_1, x_2, \dots$ tend to $c$, without reaching it, and take the table $t(m, n) = q_n(x_m)$. For fixed $n$ it settles at $f_n'(c)$. For fixed $m$ it settles at $q(x_m)$, at one pace. So the corner has a value, and it is the limit of $f_n'(c)$, that is $g(c)$, and also the limit of $q(x_m)$. So $f$ has the slope $g(c)$ at $c$.
:::

The step on which everything hangs is the mean value theorem. A bound for the slopes is a bound for all quotients, for wide steps and for narrow ones.

:::try dice
Throw a coin until it shows heads. The chance that this takes $k$ throws is $\frac1{2^k}$. So on average it takes $\frac12 + \frac24 + \frac38 + \frac4{16} + \cdots$ throws. Find this sum by taking the slope of $1 + x + x^2 + x^3 + \cdots = \frac1{1 - x}$. And what is $\frac12 + \frac44 + \frac98 + \frac{16}{16} + \cdots$, with the squares $k^2$?
+++ A hint
Stay on an interval from $-r$ to $r$ with $\frac12 < r < 1$. There the slopes of the terms have caps.
+++ Ours
The slope of $x^k$ is $k x^{k-1}$, and for $|x| \le r$ its size is at most $k r^{k-1}$. These caps have a finite sum: the quotient of two neighbours is $\frac{k+1}k\,r$, and from some $k$ on it is below a fixed number that is less than $1$. So the rest of the sum of slopes, after $K$ terms, is small for all these $x$ at once, and the slopes converge at one pace. So
$$1 + 2x + 3x^2 + 4x^3 + \cdots = \frac1{(1-x)^2} .$$
Multiply by $x$ and put $x = \frac12$: on average it takes $\frac{1/2}{1/4} = 2$ throws.

Now take the slope of $x + 2x^2 + 3x^3 + \cdots = \frac x{(1-x)^2}$ in the same way. This gives $1 + 4x + 9x^2 + \cdots = \frac{1 + x}{(1-x)^3}$. Multiplied by $x$, at $\frac12$, it is $\frac12\cdot\frac{3/2}{1/8} = 6$.
:::

Without caps for the slopes a sum can be continuous and have no slope at all, at no point. Let $s(x)$ be the distance from $x$ to the nearest whole number. Its graph is a row of roofs with the slopes $1$ and $-1$. Let
$$T(x) = s(x) + \tfrac12 s(2x) + \tfrac14 s(4x) + \tfrac18 s(8x) + \cdots$$
Smaller and smaller roofs are set on the roofs, all equally steep. The terms have the caps $\frac12, \frac14, \frac18, \dots$, so the sum settles at one pace, and $T$ is continuous.

:::try roofs
Show that $T$ has a slope at no point $x$.
+++ A hint
Let $u \le x < v$, where $u$ and $v$ are neighbours among the numbers $\frac i{2^n}$. Calculate $\frac{T(v) - T(u)}{v - u}$. What does each kind of roof contribute?
+++ Ours
The term $\frac1{2^k}s(2^kx)$ is $0$ at $u$ and $v$ if $k \ge n$, for then $2^ku$ and $2^kv$ are whole numbers. For $k < n$ it is straight between $u$ and $v$, with the slope $1$ or $-1$, because its bends lie at multiples of $\frac1{2^{k+1}}$. So the quotient is a sum of $n$ numbers, each $1$ or $-1$.

For the next $n$ the points $u$ and $v$ move closer to $x$, the first $n$ slopes stay the same, and a new $1$ or $-1$ is added. So the quotients change by $1$ in each step and do not converge. But if $T$ had a slope at $x$, they would converge to it: $\frac{T(v) - T(u)}{v - u}$ lies between the quotients from $u$ to $x$ and from $x$ to $v$. (If $u = x$, it is one of them.)
:::

:::answer 2
**When may two limits change places?** You have met a corner that remembers a direction, four corners that do not know an order, and slopes that must be asked themselves. How would you answer now?
:::

# What a magnet is
@ Is it always a fault if the orders disagree?

Until now the exchange was something that one wishes for, and its failure was an accident. Look at an iron nail. Lay it beside a strong magnet, and take the magnet away. The nail has become a magnet itself, and it stays one. But if it is heated above $770$ degrees Celsius, it forgets. Where does the memory sit?

Here is a model that leaves out nearly everything. $N$ small arrows point up or down. Write $1$ or $-1$ for them, and let $m$ be their average, a number between $-1$ and $1$. Two things influence the arrows. They like to point in the same direction as the others, and there may be a field $h$ from outside that favours "up". So let each of the $2^N$ states have the *weight*
$$e^{N\left(\frac J2 m^2 + hm\right)} ,$$
and let its chance be its weight divided by the sum of all weights. A state in which many agree has a large weight. The number $J$ says how much the arrows care for each other. When iron is cold, $J$ is large, and when it is hot, $J$ is small. The *magnetisation* $\mu_N(h)$ is the average of $m$ over all states, each counted with its chance.

:::piece crowd
:::

*Take $J = 2$, and let $N$ grow.*

:::try finite
Show for each $N$: without a field, for $h = 0$, the magnetisation is $0$. And $\mu_N(h) \to 0$ as $h \to 0$. So a nail of finitely many arrows does not remember anything.
+++ Ours
If all arrows are turned round, $m$ becomes $-m$. For $h = 0$ the weight stays the same. So the states come in pairs whose contributions cancel, and the average is $0$.

And $\mu_N(h)$ is a quotient of two sums with finitely many terms, each a continuous function of $h$. The denominator is never $0$. So it is continuous, and near $h = 0$ it is near $0$.
:::

Every finite nail forgets. So one might think that a very large nail does so too. Now take the limits in the other order. *First* let the nail be large, with a weak field, and let the field become $0$ afterwards. Let $J = 2$.

:::try undecided
Call a state *undecided* if $|m| \le \frac12$. Show that for $h \ge 0$ the chance of an undecided state tends to $0$ as $N$ grows.
+++ A hint
There are at most $2^N$ undecided states. Compare all of them together with a single one, the state in which all arrows point up.
+++ Ours
For $J = 2$ the weight is $e^{N(m^2 + hm)}$. If all arrows point up, it is $e^{N(1 + h)}$. An undecided state has at most the weight $e^{N\left(\frac14 + \frac h2\right)}$, and there are at most $2^N = e^{N \cdot 0.6931\ldots}$ of them. So the chance of all undecided states together is at most
$$\frac{e^{N\left(0.6932 + 0.25 + \frac h2\right)}}{e^{N(1 + h)}} \le e^{-0.05\,N} .$$
A single state outweighs them all, although there are so many. Whoever is large must decide.
:::

:::try field
Let $h > 0$, however small. Show that for large $N$ nearly certainly $m > \frac12$, and so $\mu_N(h) > 0.4$ from some $N$ on.
+++ A hint
Compare each state with $m < -\frac12$ with the state in which all arrows are turned round.
+++ Ours
If a state has the average $-m$ with $m > \frac12$, then the weight of the reversed state is larger by the factor $e^{2Nhm} \ge e^{Nh}$. So the states below $-\frac12$ have together at most the $e^{-Nh}$-fold chance of those above $\frac12$. This tends to $0$, *for each fixed* $h > 0$. The chance of the undecided states tends to $0$ too. So the chance of $m > \frac12$ tends to $1$. If it is $1 - \delta$, then $\mu_N(h) \ge \frac12(1 - \delta) - \delta$, and this is above $0.4$ if $\delta$ is small.
:::

:::law A magnet
Let $J = 2$. For each $N$, $\mu_N(h)$ tends to $0$ as the field $h > 0$ tends to $0$. But for each $h > 0$, however small, $\mu_N(h) > 0.4$ for all large $N$.
:::

*First the field away, then the large nail: $0$. First the large nail, then the field away: never below $0.4$.* (We have not shown that the numbers $\mu_N(h)$ settle on a limit as $N$ grows. But whatever they do, from some $N$ on they stay above $0.4$.) The two limits cannot be exchanged. And this is not a defect of the calculation. *It is the magnet.* The trace of a field that is no longer there is exactly the difference between the two orders.

Look at the proof for the place where the pace was lost. The factor $e^{-Nh}$ is small only if $N$ is large compared with $\frac1h$. The weaker the field, the larger the nail must be. For a real nail $N$ is about $10^{23}$, so a field that deserves the name "zero" would have to be absurdly weak. The nail is finite, and still the order in which $N$ comes first describes it, and the other one does not.

:::try hot
Suppose that the arrows do not care for each other, $J = 0$. Calculate $\mu_N(h)$, and show that now the orders agree.
+++ A hint
The weight of a state is now a product with one factor for each arrow.
+++ Ours
For $J = 0$ the weight is $e^{Nhm}$, and $Nm$ is the sum of the arrows. So each arrow contributes a factor $e^h$ or $e^{-h}$, independently of the others. Its average is
$$\mu_N(h) = \frac{e^h - e^{-h}}{e^h + e^{-h}} .$$
There is no $N$ on the right side. So the limit with $N$ is reached at once, for all $h$ together, and both orders give $0$. A hot nail has no memory, whatever its size.
:::

*Move $J$ in the picture from $0$ to $2$, with a large $N$.* Somewhere on the way the middle hill splits into two. In the limit [this happens exactly at $J = 1$](A:prob.ising.curie-weiss). Without a field, and up to $J = 1$, nearly all of the chance gathers round $m = 0$ as $N$ grows. Beyond it the chance gathers round two values, $m^*$ and $-m^*$, one half round each, where $m^*$ is the positive solution of $m = \frac{e^{Jm} - e^{-Jm}}{e^{Jm} + e^{-Jm}}$.

Ice and water, iron above and below its temperature: there is no sharp border in any finite crowd, for all its functions are smooth. The sharp borders of nature live in the limit, and they show themselves in limits that must not change places. A soft picture got an edge in the same way.

# Your turn
@ Where could something slip away?

Before one exchanges two limits, one asks what could run away, and who prevents it. Sometimes it is a cap, sometimes the lack of debts, sometimes something else.

## Four problems

:::try dream
**A power of itself.** Show that
$$\int_0^1 \frac{dx}{x^x} = \frac1{1^1} + \frac1{2^2} + \frac1{3^3} + \frac1{4^4} + \cdots$$
You may use that $e^u = 1 + u + \frac{u^2}{2!} + \frac{u^3}{3!} + \cdots$
+++ A hint
$\frac1{x^x} = e^{-x\ln x}$. How large can $-x \ln x$ be between $0$ and $1$?
+++ Another hint
For the area under $x^k(-\ln x)^k$ one integrates by parts, and lowers the exponent of the logarithm step by step.
+++ Ours
Let $v(x) = -x\ln x$. It lies between $0$ and $\frac1e$, because its slope $-\ln x - 1$ is $0$ at $x = \frac1e$. So the terms of $e^{v} = 1 + v + \frac{v^2}{2!} + \cdots$ have the caps $\frac1{e^k\,k!}$, for all $x$ at once. The sum settles at one pace, so the area may be taken term by term.

Let $I(q)$ be the area under $x^k(-\ln x)^q$ from $0$ to $1$. By parts, $I(q) = \frac q{k+1}\,I(q-1)$, since the values at the borders are $0$. And $I(0) = \frac1{k+1}$. So $I(k) = \frac{k!}{(k+1)^{k+1}}$. Divide by $k!$: the term $k$ contributes $\frac1{(k+1)^{k+1}}$. The value is $1.29128\dots$ Johann Bernoulli found it in 1697.
:::

:::try downwards
**Always downwards.** Let $f_1 \ge f_2 \ge f_3 \ge \cdots$ be continuous functions on the interval from $0$ to $1$, with its ends, and let $f_n(x) \to 0$ for each $x$. Nobody gives you a cap or a pace. Show that they converge at one pace all the same. Where do you use "downwards", and where the ends?
+++ A hint
Let $\varepsilon > 0$. Call an interval *late* if for no $n$ all values of $f_n$ on it are below $\varepsilon$. What about the two halves of a late interval?
+++ Ours
Suppose that the whole interval is late. If both halves were not late, there would be an $n$ for the one and an $n'$ for the other. As the functions go downwards, the larger of the two numbers would do for both. So one of the halves is late, one of its halves too, and so on. These intervals close in on a point $x$, and with the ends $0$ and $1$ the point belongs to our interval.

As $f_n(x) \to 0$, there is an $N$ with $f_N(x) < \varepsilon$. As $f_N$ is continuous, it is below $\varepsilon$ in a neighbourhood of $x$, and this contains one of our late intervals. That is a contradiction. So there is an $n$ with $f_n < \varepsilon$ everywhere, and downwards means that it remains so.

"Downwards" was used twice. A bump of the height $1$ that becomes narrower and moves towards $0$ shows that it is needed. The ends are needed too: on $0 < x \le 1$ the functions $\frac1{1 + nx}$ go downwards to $0$, and near $0$ each of them comes close to $1$.
:::

:::try lights
**The missing light.** In the row $m$ and the column $n$ of a table stands $\frac1{m^2 - n^2}$, and $0$ if $m = n$. Add it up rows first and columns first. You will meet the lighthouses again.
+++ A hint
$\frac1{n^2 - m^2} = \frac1{2m}\left(\frac1{n-m} - \frac1{n+m}\right)$. For a fixed $m$ nearly everything cancels.
+++ Ours
Fix $m$ and add $\frac1{n-m} - \frac1{n+m}$ for $n$ from $1$ to a large $R$, without $n = m$. Let $H_j = 1 + \frac12 + \dots + \frac1j$, and $H_0 = 0$. The fractions $\frac1{n-m}$ give $H_{R-m} - H_{m-1}$. The fractions $\frac1{n+m}$ give $H_{R+m} - H_m - \frac1{2m}$, since $n = m$ is missing. The difference is
$$\left(H_{R-m} - H_{R+m}\right) + \left(H_m - H_{m-1}\right) + \frac1{2m} \;\to\; 0 + \frac1m + \frac1{2m} = \frac3{2m} .$$
Here $H_{R+m} - H_{R-m}$ consists of $2m$ terms, each at most $\frac1{R-m}$. So the row $m$ of $\frac1{n^2 - m^2}$ has the sum $\frac1{2m}\cdot\frac3{2m} = \frac3{4m^2}$, and the row $m$ of our table has the sum $-\frac3{4m^2}$. All rows together give $-\frac34\cdot\frac{\pi^2}6 = -\frac{\pi^2}8$.

If rows and columns are exchanged, the table changes its sign. So columns first gives $\frac{\pi^2}8$. The two orders differ by $\frac{\pi^2}4$, and that is the light at the lake. So the sum of the sizes must be infinite.
:::

:::try coprime
**Nothing in common.** Choose two whole numbers from $1$ to $N$ by chance, independently. Let $c_N$ be the chance that no number above $1$ divides both. Show that $c_N$ has a limit as $N$ grows, and find it.
+++ A hint
For the existence: let $t(P, N)$ be the chance that no *prime up to* $P$ divides both numbers. Which limits exist, and which of them at one pace?
+++ Another hint
For the value: sort all pairs by their greatest common divisor $d$. If one divides both numbers by $d$, what remains?
+++ Ours
*There is a limit.* For fixed $P$ let $N$ grow. Whether the primes up to $P$ divide a number depends only on its remainder modulo the product of these primes. All pairs of remainders occur equally often, up to a border that does not matter in the end. So $t(P, N)$ has a limit. For fixed $N$ let $P$ grow: as soon as $P \ge N$, $t(P, N) = c_N$. And the pace? At most $\left(\frac Np\right)^2$ of the $N^2$ pairs are divisible by $p$. So
$$|t(P, N) - c_N| \le \frac1{(P+1)^2} + \frac1{(P+2)^2} + \cdots$$
for all $N$ at once. By the law of the corner the $c_N$ have a limit $c$.

*Its value.* The pairs up to $N$ with the greatest common divisor $d$ are the $d$-fold pairs without a common divisor up to $\frac Nd$. If $n_d$ is the whole part of $\frac Nd$, there are $n_d^2\,c_{n_d}$ of them, and none if $d > N$. All pairs together are $N^2$, so
$$1 = \sum_{d \ge 1}\left(\frac{n_d}N\right)^2 c_{n_d} .$$
For fixed $d$ the term $d$ tends to $\frac c{d^2}$, and it is at most $\frac1{d^2}$. These are caps. So
$$1 = c\left(1 + \frac14 + \frac19 + \cdots\right) = c\,\frac{\pi^2}6 .$$
The chance tends to $\frac6{\pi^2} = 0.6079\dots$ Two exchanges, and the lake has told us something about divisors.
:::

## Still open

**A magnet with neighbours.** In our nail each arrow sees all others. In a crystal it sees mainly its neighbours, and by quantum theory it is no simple arrow with two directions. The usual model for this is that of Werner Heisenberg. Hardly anybody doubted that in space, at low temperature, it is a magnet, but for a very long time there was no proof. A paper of 2012 by Michele Correggi and Alessandro Giuliani still calls it an important open problem. In September 2026 a proof was announced, found by a computer system. It says that at every sufficiently low temperature an endless crystal has a state of equilibrium in which the arrows prefer one direction, although there is no field. Its formal version has been checked by computer. As far as we know, no expert has yet published a review of the written proof.

**Water without friction.** Stir water, and it comes to rest, because its friction turns motion into heat. Let the friction become smaller and smaller. In experiments with strong turbulence the loss does not seem to become smaller with it. But a smooth flow with friction $0$ loses nothing. So here, too, "first the limit of the flow" and "first the limit of the loss" seem to disagree, and what runs away goes into ever smaller eddies. As far as we know, a proof from the equations of fluids is missing, and in 2025 a large calculation even suggested that without walls the loss does die out.

:::answer 3
**When may two limits change places?** Answer for the last time. A good answer says what can be lost, who prevents it, and what a disagreement can mean.
:::

:::ours
**Our answer.** Two limits, one behind the other, make a table, and each order is a walk along one of its edges to the corner. If the rows and the columns settle, then the corner has a value exactly if one of the limits is reached at one pace, by all rows or all columns together. Then one may exchange. One late row stands for all later ones, and one can take the other limit in this single row.

Where does the pace come from? In a sum it comes from caps, one for each term, with a finite sum. For slopes it must be asked of the slopes, not of the heights. On a closed rectangle a continuous function brings it along, and so do continuous functions on a closed interval that go downwards to a continuous limit. And if there are no debts, one may add in any order without asking for a pace at all.

If nobody prevents it, something can slip away: balls with ever higher numbers, a debt that ever fewer people have to bear, a wave that becomes ever lower and steeper. Where nothing is negative, the limit can only lose, and never gain.

And if the orders disagree, the difference is not nothing. It was the turn from one side of a square to the other. It was the light of all lighthouses. It was the magnetism of a nail. Then the corner is not a place with a value but a place with a memory, and the question which limit comes first is a question about the world.
:::

:::found
- Why an urn can be empty although it became fuller at every step
- That a limit can lose something, and gain only what somebody owes
- The corner of a table, and why one late row is enough
- Caps, a lake with lighthouses, and $\frac{\pi^2}6$
- That one may add in any order if there are no debts, and what the powers have to do with a stick of length $1$
- An exchange that fails by a quarter turn
- Why the order of two slopes does not matter, and why a stretched rubber band becomes warm
- When one may take the slope of a limit, and a curve without any slope
- That a magnet is two limits which cannot change places
:::
