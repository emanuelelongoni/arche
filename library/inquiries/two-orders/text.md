title: When must I leave?
question: When do two orders answer each other?
design: two-orders
needs: sets and maps, real numbers and their order, polynomials, rounding down, plane geometry with circles and tangents, how to follow a proof
colour: #345b1c
form: chapters

# The last bus
@ Two questions about one timetable. What have they to do with each other?

From a village some buses go to the town. One is slow and stops everywhere. Another one starts later and overtakes it. There are two people who read the timetable.

The first is standing at the stop. *I am here now. When can I be in the town at the earliest?*

The second has an appointment. *I must be there at a certain time. How late can I come to the stop?*

:::piece buses
:::

*Move the two times.* Above is the time at the stop, below the time in the town. Each bus is a line from its departure to its arrival. Press the point where it starts to cancel a bus or to let it run again.

Let $f(t)$ be the earliest arrival for somebody who is at the stop at the time $t$, and let $g(s)$ be the latest time at the stop for somebody who must be in the town at the time $s$. If no bus is left, we say $f(t) = \infty$, and if none is early enough, $g(s) = -\infty$. Whoever comes at the very minute of the departure still gets on.

There are finitely many buses, and they overtake one another as they please. Nobody has calculated $f$ and $g$ from each other. And yet there is one sentence that ties them together.

:::try sentence
Compare the two questions "is $f(t) \le s$?" and "is $t \le g(s)$?". Try some times with the piece. Then find the reason.
+++ A hint
Say in words, with the word *bus*, what $f(t) \le s$ means.
+++ Ours
The answers are always the same. $f(t) \le s$ says: there is a bus that leaves at $t$ or later and arrives at $s$ or earlier. And $t \le g(s)$ says: there is a bus that arrives at $s$ or earlier and leaves at $t$ or later. This is the same sentence.

(Here $s$ is a real time and not $\infty$. If $f(t) = \infty$, no such bus exists, and then $g(s) < t$, also if $g(s) = -\infty$. So that nothing is left out, we put $f(-\infty) = -\infty$ and $g(\infty) = \infty$.)
:::

:::law Two orders that answer each other
Let $P$ and $Q$ be ordered sets, and let $f : P \to Q$ and $g : Q \to P$ be maps with
$$f(t) \le s \quad \text{exactly when} \quad t \le g(s), \qquad \text{for all } t \text{ in } P \text{ and } s \text{ in } Q .$$
Then $f$ and $g$ respect the order, $t \le g(f(t))$ and $f(g(s)) \le s$, and
$$f(g(f(t))) = f(t), \quad g(f(g(s))) = g(s) .$$
And $g$ is determined by $f$, as $f$ is by $g$.
:::

Every line of it says something about buses. Going there and back, $g(f(t))$, is the time until which I may linger without arriving later. It cannot be earlier than $t$. And if I linger until then, $f$ of it is the same arrival.

:::try lines
Prove the law from the one sentence alone. Do not think of buses.
+++ A hint
In "$f(t) \le s$ exactly when $t \le g(s)$" put $s = f(t)$.
+++ Another hint
For the order: let $t \le t'$. You know $t' \le g(f(t'))$.
+++ Ours
With $s = f(t)$ the left side is true, so $t \le g(f(t))$. With $t = g(s)$ the right side is true, so $f(g(s)) \le s$.

If $t \le t'$, then $t \le t' \le g(f(t'))$, and by the sentence $f(t) \le f(t')$. In the same way $g$ respects the order.

Now $t \le g(f(t))$ gives $f(t) \le f(g(f(t)))$, since $f$ respects the order. And $f(g(s)) \le s$ with $s = f(t)$ gives $f(g(f(t))) \le f(t)$. So they are equal. The other equation is proved in the same way.

Finally let $g$ and $g'$ both belong to $f$. Then $t \le g(s)$ and $t \le g'(s)$ hold for the same $t$. Take $t = g(s)$, and then $t = g'(s)$. So $g(s) \le g'(s) \le g(s)$.
:::

Such a pair is called a *Galois connection*, and $f$ and $g$ are *adjoint*. A bus that another one overtakes never plays a part. Whatever you ask, its times do not appear in the answers.

:::try useful
Call a bus *useful* if no other bus leaves at the same time or later and arrives at the same time or earlier. Suppose that no two buses agree in both times. Show that the values of $f$ other than $\infty$ are the arrivals of the useful buses, that the values of $g$ other than $-\infty$ are their departures, and that $f$ and $g$ lead from each departure to the arrival that belongs to it, and back.
+++ Ours
Let $s = f(t)$ be a value of $f$, not $\infty$. Among the buses that leave at $t$ or later and arrive at $s$ take the one that leaves last. Suppose that another bus leaves at the same time or later and arrives at the same time or earlier. It does not arrive earlier, since $s$ was the earliest arrival. So it arrives at $s$ too, and it does not leave later. Then it would agree in both times, which is excluded. So the bus is useful. Conversely let a useful bus leave at $t$ and arrive at $s$. Each bus that leaves at $t$ or later arrives later than $s$, or is the bus itself. So $f(t) = s$. In the same way $g(s) = t$. The values of $g$ are treated like those of $f$.
:::

Now leave the village. Let $f$ be multiplication by $3$ on the whole numbers. What is its partner? We ask for the largest $x$ with $3x \le y$.

:::try rounding
For whole numbers $a, b \ge 1$ and every whole number $y$ show without any calculation with remainders that
$$\Big\lfloor \frac{\lfloor y / a \rfloor}{b} \Big\rfloor = \Big\lfloor \frac{y}{ab} \Big\rfloor .$$
Here $\lfloor\ \rfloor$ means rounding down.
+++ A hint
Somebody has to change buses. First $f$, then $f'$. How does one calculate the last time at the first stop?
+++ Another hint
Multiplying by $a$ has the partner $y \mapsto \lfloor y/a \rfloor$. Multiply by $b$ first and then by $a$.
+++ Ours
If $f$ has the partner $g$, and $f'$ after it the partner $g'$, then $f'(f(t)) \le s$ holds exactly when $f(t) \le g'(s)$, and this exactly when $t \le g(g'(s))$. So the partner of "first $f$, then $f'$" is "first $g'$, then $g$". Backwards one goes through the changes in reverse order.

For whole numbers $ax \le y$ says the same as $x \le \frac ya$, and, as $x$ is whole, the same as $x \le \lfloor \frac ya \rfloor$. So rounding down after dividing is the partner of multiplying. First times $b$, then times $a$ is times $ab$. Its partner is first "divide by $a$ and round", then "divide by $b$ and round". It is also "divide by $ab$ and round". As there is only one partner, both are equal.
:::

To divide and round down is not a makeshift, then, for a division that does not come out. It is the exact answer to a question about order.

:::read R:dev.alg.closure.adjoint-exists.how-many-coffees | How many coffees can I buy?
The best answer to a map, and what the map must respect.
:::

:::answer 0
A first answer. **When do two orders answer each other?** You have two examples. What must two maps do for each other, so that each of them knows the other?
:::

# The numbers left over
@ Who counts what somebody else has left out?

Cross out the squares among $1, 2, 3, 4, \dots$ There remain
$$2, 3, 5, 6, 7, 8, 10, 11, \dots$$
What is the hundredth number that remains? One could count. But there is a formula, and it is a timetable.

:::piece path
:::

*Press a field to raise or to lower a column.* A path runs along the top of the columns, from the bottom left. Its steps are numbered in order: some go up, some go to the right.

Let $f$ be a map that gives to each of the numbers $1, 2, 3, \dots$ one of the numbers $0, 1, 2, \dots$, never falls and grows beyond every bound. Draw a column of height $f(n)$ over the $n$-th place. For $m \ge 1$ let $h(m)$ be the number of columns that are lower than $m$.

:::try column
Show that $f(n) < m$ exactly when $n \le h(m)$.
+++ Ours
As $f$ never falls, the columns that are lower than $m$ are the first ones, and there are finitely many, since $f$ grows beyond every bound. Their number is $h(m)$. So the $n$-th column is among them exactly if $n \le h(m)$.
:::

Here is the sentence of the buses again, with a little twist: it says "smaller" on the one side and "at most" on the other. So each of the two is known if the other one is. Seen from above $f$ gives the heights of the columns. Seen from the side $h$ gives the lengths of the rows that are free.

:::law What one does not count, the other counts
Let $f$ and $h$ be as above. Then each of the numbers $1, 2, 3, \dots$ occurs exactly once among the numbers
$$n + f(n) \quad \text{and} \quad m + h(m), \qquad n, m = 1, 2, 3, \dots$$
:::

:::try steps
Prove it by looking at the path. Which number has the $n$-th step to the right?
+++ A hint
How many steps up have been made before the $n$-th step to the right?
+++ Ours
The path goes up at the left side of each column to its height and then one step to the right over it. Before the $n$-th step to the right is done, there are $n - 1$ steps to the right and as many steps up as the height that has been reached, $f(n)$. So the $n$-th step to the right has the number $n + f(n)$.

The $m$-th step up leads from the height $m - 1$ to the height $m$. Before it exactly those columns have been passed that are lower than $m$. There are $h(m)$ of them. So its number is $m + h(m)$.

Each step goes either up or to the right, and the path never ends, neither in the one direction nor in the other. So each number belongs to exactly one step.
:::

Whoever remembers the path remembers the proof. Joachim Lambek and Leo Moser [published the theorem in 1954](https://en.wikipedia.org/wiki/Lambek%E2%80%93Moser_theorem).

:::try squares
Now choose $h$ so that $m + h(m)$ are the squares. Find $f$, and with it the hundredth number that is not a square.
+++ A hint
$h(m) = m^2 - m$. And $m \le f(n)$ holds exactly when $n > h(m)$.
+++ Another hint
$m^2 - m < n$ holds for whole numbers exactly when $\big(m - \frac12\big)^2 < n$.
+++ Ours
With $h(m) = m^2 - m$ the numbers $m + h(m)$ are the squares. By the sentence $m \le f(n)$ holds exactly when $h(m) < n$. So $f(n)$ is the largest $m$ with $m^2 - m < n$. For whole numbers this is the same as $m^2 - m + \frac14 < n$, that is $m - \frac12 < \sqrt n$. So $f(n)$ is the largest whole number below $\sqrt n + \frac12$, and this is $\sqrt n$ rounded to the nearest whole number. ($\sqrt n$ never lies exactly in the middle, because $\big(m - \frac12\big)^2$ is not whole.)

So the $n$-th number that is not a square is $n$ plus the rounded root of $n$. The hundredth is $100 + 10 = 110$. Check: up to $110$ there are ten squares.
:::

The same picture holds a fact that looks like magic. Take an irrational number $\alpha > 0$ and a line through the corner that rises by $\alpha$ for each step to the right. Under the line draw the columns.

:::try beatty
Let $f(n) = \lfloor n\alpha \rfloor$. Show that the numbers $\lfloor n(1 + \alpha) \rfloor$ and $\lfloor m(1 + \frac1\alpha) \rfloor$ with $n, m \ge 1$ together are all numbers $1, 2, 3, \dots$, each exactly once. What goes wrong for $\alpha = 1$?
+++ A hint
How many columns are lower than $m$?
+++ Ours
$\lfloor n\alpha \rfloor < m$ holds exactly when $n\alpha < m$, that is $n < \frac m\alpha$. As $\frac m\alpha$ is not whole, there are $\lfloor \frac m\alpha \rfloor$ such $n$. So $h(m) = \lfloor \frac m\alpha \rfloor$, and $n + f(n) = \lfloor n(1 + \alpha) \rfloor$ and $m + h(m) = \lfloor m(1 + \frac1\alpha) \rfloor$.

For $\alpha = 1$ both lists are $2, 4, 6, \dots$ The line goes exactly through corners, and there it matters whether one says "smaller" or "at most".
:::

[Two lists that share out all numbers](A:nt.approx.beatty) in this way carry the name of Samuel Beatty. With the golden ratio they give the lost positions in [a game with two heaps](A:comb.games.wythoff).

So a pair of orders that answer each other is more than a convenience. Two people count quite different things, and because their questions are one question, between them they miss nothing and count nothing twice.

# Ask, and ask back
@ What stands still if one asks for everything that fits?

Some houses lie in a plain. A well is to be dug that is at most one kilometre away from *every* house. Where can it be?

Draw the disc with radius $1$ round each house. The well must lie in all of them. We write $A^*$ for the set of all points that are at most $1$ away from every point of the set $A$.

Now ask back. Suppose that there were wells at all these places. Where could a house stand that is at most $1$ away from every well? The answer is $(A^*)^*$, written $A^{**}$.

:::piece discs
:::

*Pull the three houses.* The dark field is where wells can be. The outlined one contains all the places for houses that fit every one of these wells.

:::try asking
Let $A$ and $B$ be sets of points. Show that $B \subseteq A^*$ holds exactly when $A \subseteq B^*$. Conclude that $A \subseteq A^{**}$ and $A^{***} = A^*$.
+++ A hint
Say both sentences with the word *every*.
+++ Ours
Both sentences say that every point of $A$ is at most $1$ away from every point of $B$.

With $B = A^*$ the first is true, so $A \subseteq A^{**}$. This holds for every set, so also $A^* \subseteq A^{***}$. And if $A \subseteq C$, then $C^* \subseteq A^*$, since more houses allow fewer wells. With $C = A^{**}$ we get $A^{***} \subseteq A^*$.
:::

This is the bus sentence once more, only that one of the orders is turned round: the larger the one, the smaller the other. Instead of houses and wells there can be anything. *A table says which $x$ fits which $y$.* For a set $A$ of rows one asks for all columns that fit all of them, and then one asks back. What is the same after going there and back is called *closed*.

The whole numbers and their divisors: ask for all common divisors of $12$ and $18$. They are $1, 2, 3, 6$. Ask back: which numbers are divisible by all these? The multiples of $6$. To ask back for the common divisors of two numbers is to find the multiples of their greatest common divisor.

:::read R:dev.alg.closure.from-relation.who-speaks-what | Who speaks what?
The same with people and languages, and the third question that brings nothing new.
:::

:::try table
One could think that tables are only one kind of example. Let $X$ and $Y$ be sets, and let $\rho$ and $\lambda$ be maps between their subsets with: $B \subseteq \rho(A)$ exactly when $A \subseteq \lambda(B)$. Show that there is a table from which $\rho$ and $\lambda$ come.
+++ A hint
When must $x$ fit $y$? Put sets with one element in.
+++ Ours
Let $x$ fit $y$ if $y$ is in $\rho(\{x\})$. By the sentence this is the same as: $x$ is in $\lambda(\{y\})$.

Now $y$ is in $\rho(A)$ exactly when $\{y\} \subseteq \rho(A)$, and this exactly when $A \subseteq \lambda(\{y\})$. This means that every $x$ in $A$ fits $y$. So $\rho(A)$ is what the table gives. For $\lambda$ it is the same.
:::

Back to the plain. Here rows and columns are of the same kind, points and points. So something can happen that makes no sense for people and languages. A set can be *its own answer*: $A = A^*$.

:::try half
Find a set of points with $A = A^*$.
+++ A hint
How far apart can two points of such a set be? And which points must belong to it?
+++ Ours
The disc with radius $\frac12$. Two of its points are at most $1$ apart, so $A \subseteq A^*$. And a point whose distance from the middle is $\frac12 + d$ with $d > 0$ is $1 + d$ away from the point of the disc that lies opposite. So it is not in $A^*$.
:::

Is it the only one? Pull the three houses in the piece so that they are exactly $1$ apart.

:::law The triangle that answers itself
Let $a, b, c$ be three points at the distance $1$ from each other, and let $T$ be the set of all points that are at most $1$ away from each of them. Then $T = T^*$.
:::

$T$ is the region between three arcs of circles, each with its centre in the opposite corner. [It is named after Franz Reuleaux](https://en.wikipedia.org/wiki/Curve_of_constant_width).

:::try triangle
Prove the law. One half is a matter of asking back. For the other half you have to show that no two points of $T$ are more than $1$ apart.
+++ A hint
$T = \{a, b, c\}^*$, and $a, b, c$ lie in $T$. So how does $T^*$ compare with $T$?
+++ Another hint
Let $x$ be in $T$, and let $y$ be a point of $T$ that is as far from $x$ as possible. Where can $y$ lie? If $y$ is on the arc round $a$, but not a corner, in which direction does $x$ lie, seen from $y$?
+++ Ours
*First half.* The corners $a, b, c$ lie in $T$. So every point of $T^*$ is at most $1$ away from each of them, and lies in $T$. So $T^* \subseteq T$.

*Second half.* We show that two points of $T$ are at most $1$ apart. Then $T \subseteq T^*$. Let $x$ be in $T$, and let $y$ be a point of $T$ with the greatest distance from $x$. It is not $x$ itself. Inside $T$ one could go a little further away from $x$, so $y$ lies on the boundary.

If $y$ is a corner, then $|x - y| \le 1$, since $x$ is in $T$.

Otherwise $y$ lies inside one of the arcs, say the one round $a$. Moving along the arc must not increase the distance from $x$. So the arc is at right angles to the line from $x$ to $y$, and $x$ lies on the line through $y$ and $a$. There are three cases. Beyond $y$ there are only points that are more than $1$ away from $a$, so they are not in $T$. Between $y$ and $a$, both included, the distance from $y$ is at most $1$. And beyond $a$ there is no point of $T$: at $a$ the region $T$ lies inside an angle of $120°$ between the tangents of the two arcs that meet there, and the direction from $a$ to $y$ lies inside this angle. The opposite direction does not. So $x$ lies between $y$ and $a$, and $|x - y| \le 1$.
:::

In $T$ no two points are more than $1$ apart, and still it is not a disc. In fact there are very many sets of this kind, and one can say which.

:::try largest
Call a set *narrow* if no two of its points are more than $1$ apart. Show that $A = A^*$ holds exactly when $A$ is narrow and no point can be added without spoiling this.
+++ A hint
"$A$ is narrow" can be written with $A$ and $A^*$.
+++ Ours
$A$ is narrow exactly when $A \subseteq A^*$.

Let $A = A^*$. Then $A$ is narrow. If $A$ together with a further point $y$ is still narrow, then $y$ is at most $1$ away from every point of $A$. So $y$ is in $A^* = A$.

Conversely let $A$ be narrow and let it be impossible to add a point. Each $y$ in $A^*$ is at most $1$ away from all points of $A$. So $A$ with $y$ is narrow, and $y$ is in $A$. So $A^* \subseteq A$.
:::

[These sets are exactly the convex bodies that have the same width $1$ in every direction](https://en.wikipedia.org/wiki/Curve_of_constant_width). A heavy plate rolls on them as evenly as on round rollers. Of all such bodies in the plane the disc has the greatest area and the triangle $T$ [the smallest, as Lebesgue and Blaschke showed in 1914 and 1915](https://en.wikipedia.org/wiki/Blaschke%E2%80%93Lebesgue_theorem).

:::answer 1
**When do two orders answer each other?** You have met buses, columns, houses and wells. What did one have to check each time, and what did one get for nothing?
:::

# What does it cost?
@ What can the market know about a workshop?

A joiner can make $x$ tables a week, from $0$ to $6$. This costs $f(x)$, whatever the reasons may be: the second journeyman, the night shift, the discount on timber. At the price $p$ per table the profit is $px - f(x)$. The joiner chooses $x$ so that it is as large as possible, and then earns
$$f^*(p) = \max_x\, \big(px - f(x)\big) .$$

Nobody outside sees $f$. But everybody can see how much the joiner earns at each price. *How much of $f$ can one learn from $f^*$?*

:::piece prices
:::

*Press above or below a point to change a cost, and move the price.* The line rises by $p$ for each table. It is pushed up from below until it touches.

:::try below
Let $p$ and $c$ be numbers. Show that $f^*(p) \le c$ holds exactly when the line $y = px - c$ lies nowhere above the points $(x, f(x))$.
+++ Ours
$f^*(p) \le c$ says that $px - f(x) \le c$ for every $x$. This is $px - c \le f(x)$ for every $x$.
:::

So again there is a table: on the one side the points of the plane, on the other side the lines that do not stand upright, and a point *fits* a line if it does not lie below it. The costs of the joiner are a set of points, and $f^*$ tells which lines lie below all of them. To ask back is to ask: what is the highest that one can say about $f$ if one only knows the lines below it?
$$f^{**}(x) = \max_p\, \big(px - f^*(p)\big) .$$

:::try market
Show that $f^{**}(x) \le f(x)$, and that equality holds exactly for those $x$ that the joiner makes at some price, that is, for which there is a $p$ with $px - f(x) = f^*(p)$. Show also that somebody with the costs $f^{**}$ earns exactly the same at every price.
+++ A hint
There is a maximum in the definition of $f^{**}(x)$, for every $x$ from $0$ to $6$: for very large and for very small $p$ the value $px - f^*(p)$ does not grow any more.
+++ Another hint
For the last part: ask, ask back, and ask again.
+++ Ours
For every $p$ we have $f^*(p) \ge px - f(x)$, so $px - f^*(p) \le f(x)$. So the maximum over $p$ is at most $f(x)$. It is equal to $f(x)$ exactly if there is a $p$ with $px - f^*(p) = f(x)$, and this is the condition.

(The maximum exists. For $p$ large enough $f^*(p) = 6p - f(6)$, so that $px - f^*(p) = (x - 6)p + f(6)$ does not grow with $p$. For $p$ small enough $f^*(p) = -f(0)$, and $px + f(0)$ does not grow if $p$ falls further. In between there is a continuous function on a closed interval.)

With the costs $f^{**}$ one earns $f^{***}(p)$. From $f^{**} \le f$ follows $f^{***} \ge f^*$, since lower costs bring no less. And $f^{***} \le f^*$ is the first statement, applied to $f^*$ in the place of $f$: for each $x$ we have $px - f^{**}(x) \le f^*(p)$ by the definition of $f^{**}$. So $f^{***} = f^*$.
:::

If making three tables is unreasonably dear, the market never finds out how dear. It sees only that three are never made. What it knows of $f$ is the lower edge of the region over the points, as if one had stretched a thread below them. *This is the closed part.* It is what belongs to all lines below.

The function $f^*$ goes back to Adrien-Marie Legendre, and [in this generality to Werner Fenchel](https://en.wikipedia.org/wiki/Convex_conjugate). One has it in mechanics, in the theory of heat and in economics, and each time under a different name. What it is good for shows when two workshops work for one owner.

:::try two
Two workshops have the costs $f$ and $g$. For $n$ tables altogether the owner divides the work in the cheapest way: $F(n)$ is the smallest value of $f(x) + g(n - x)$. Show that
$$F^*(p) = f^*(p) + g^*(p) .$$
+++ A hint
At a fixed price, do the two workshops have to talk to each other?
+++ Ours
$F^*(p)$ is the largest value of $pn - F(n)$, and so the largest value of $pn - f(x) - g(n - x)$ over all $n$ and all $x$. With $y = n - x$ this is $\big(px - f(x)\big) + \big(py - g(y)\big)$. Here $x$ and $y$ can be chosen independently. So the largest value is the sum of the two largest values.
:::

Dividing work is a difficult operation: for each $n$ one must try all divisions. On the other side it becomes *adding*. This is why a price is enough to steer a thousand workshops that know nothing of each other.

And is there again something that is its own answer? Now let $x$ and $p$ be arbitrary real numbers.

:::law The only function that answers itself
Let $f$ be a function on the real numbers such that for each $p$ the function $x \mapsto px - f(x)$ has a greatest value $f^*(p)$, and let $f^* = f$. Then $f(x) = \frac{x^2}2$ for all $x$. And this function does satisfy $f^* = f$.
:::

:::try parabola
Prove it.
+++ A hint
For $f(x) = \frac{x^2}2$ complete the square. For the other direction use $px - f(x) \le f^*(p)$ with $p = x$.
+++ Another hint
You have $f(x) \ge \frac{x^2}2$. What does a larger function have for an $f^*$?
+++ Ours
$px - \frac{x^2}2 = \frac{p^2}2 - \frac{(x - p)^2}2$ has the greatest value $\frac{p^2}2$, for $x = p$. So $\frac{x^2}2$ answers itself.

Let $f = f^*$. For all $x$ and $p$ we have $px \le f(x) + f^*(p) = f(x) + f(p)$. With $p = x$ this gives $f(x) \ge \frac{x^2}2$. So for each $p$ and $x$ we have $px - f(x) \le px - \frac{x^2}2 \le \frac{p^2}2$, and the greatest value of the left side is $f^*(p) \le \frac{p^2}2$. So $f(p) = f^*(p) \le \frac{p^2}2$ too.
:::

Among sets of points there are very many that answer themselves. Among functions there is one. The thought was the same both times: the larger the one, the smaller the other, and where both are equal, nothing can be added and nothing taken away.

# What a machine may know
@ How can one prove something about endlessly many cases?

A calculator shows $1$. It has only two keys. One takes $x$ to $3x$, the other takes $x$ to $4x + 1$. So one can reach $3$ and $5$, then $9, 13, 15, 21$, and so on. *Can it ever show $2027$?*

One can try for a long time. But nobody wants to look through all rows of keys. So we give up knowing the number. We remember only its remainder on division by some $m$.

:::piece keys
:::

*Choose the number $m$.* The remainders that can be reached are filled. The marked one belongs to $2027$.

:::try year
Find an $m$ that settles the question, and prove the answer without a computer.
+++ A hint
Up to $11$ no $m$ helps.
+++ Another hint
Take $m = 12$. Which remainders come from $1$, $3$, $5$ and $9$?
+++ Ours
On division by $12$ the remainders $1, 3, 5, 9$ are never left again. Times $3$ they give $3, 9, 3, 3$, since $15$ leaves $3$ and $27$ leaves $3$. Under $4x + 1$ they give $5, 1, 9, 1$, since $13$ leaves $1$, $21$ leaves $9$ and $37$ leaves $1$. The calculator begins with $1$. So it shows only numbers with one of these four remainders. But $2027 = 12 \cdot 168 + 11$ leaves $11$.
:::

What has happened here is a fourth pair. On the one side there are the sets of numbers, on the other side the sets of remainders. For a set $A$ of numbers let $\alpha(A)$ be the set of its remainders. For a set $R$ of remainders let $\gamma(R)$ be the set of all numbers that have one of them. Then
$$\alpha(A) \subseteq R \quad \text{exactly when} \quad A \subseteq \gamma(R) .$$

To go from $A$ to $\alpha(A)$ is to forget, and $\gamma(R)$ is everything that is still possible. What we did can now be said in general.

:::law One fact for all runs
Let a machine lead from each state to one or several next states. Let $R$ be something that one can know, and $\gamma(R)$ the set of states for which it is true. If the first state is in $\gamma(R)$, and if every step from a state in $\gamma(R)$ leads into $\gamma(R)$ again, then the machine never leaves $\gamma(R)$.
:::

*Proof.* After $0$ steps it is in $\gamma(R)$. If it is after $k$ steps, it is after $k + 1$. $\square$

The proof is a single line. The art is to find an $R$ that is small enough to say something and simple enough to be checked. If one chooses in advance what one wants to know (remainders, signs, bounds), a computer can search for it: it begins with the first state and adds whatever the steps force it to add, until nothing new comes. In the late 1970s [Patrick and Radhia Cousot](https://en.wikipedia.org/wiki/Abstract_interpretation) made from this a theory of how programs can be examined without being run.

:::try bounds
Now a different knowledge: of a number one knows only a smallest and a greatest value. So $\alpha(A)$ is the smallest interval round $A$. Somebody knows that $x$ lies between $0$ and $10$, and calculates with intervals. What do they get for $x - x$? And what for $x(10 - x)$? Which values are really possible?
+++ A hint
The difference of two numbers, both between $0$ and $10$, lies between $-10$ and $10$.
+++ Ours
For $x - x$ they get the interval from $-10$ to $10$. Really only $0$ is possible. They have forgotten that it is the same $x$ both times.

For $10 - x$ they get $0$ to $10$, rightly, and for the product $0$ to $100$. Really $x(10 - x) = 25 - (x - 5)^2$ lies between $0$ and $25$.

What they say is never wrong: all possible values lie in their interval. But it is more than necessary.
:::

:::try order
Let $F$ and $G$ be two steps of a calculation, and write $F$ and $G$ also for what they do with sets. The best that one can know after $F$, if one knew $R$ before, is $\alpha(F(\gamma(R)))$. Show that one who forgets after each step knows at most as much at the end as one who forgets only once. Find an example in which they know less.
+++ A hint
Use $A \subseteq \gamma(\alpha(A))$.
+++ Another hint
For the example take intervals, and for $G$ a map that only asks "is $x = 1$?".
+++ Ours
Let $A = F(\gamma(R))$. Forgetting once gives $\alpha(G(A))$. Forgetting after each step gives $\alpha\big(G(\gamma(\alpha(A)))\big)$. Since $A \subseteq \gamma(\alpha(A))$, the first is contained in the second. So whoever forgets in between has more possibilities left.

Example with whole numbers and intervals: $R$ is the interval from $0$ to $1$, $F(x) = 2x$, and $G(x) = 1$ if $x = 1$, otherwise $G(x) = 0$. After $F$ only $0$ and $2$ are possible, and $G$ gives $0$ in both cases. But whoever remembers only "between $0$ and $2$" has to reckon with $1$ and gets "between $0$ and $1$".
:::

A "no" of the machine is a proof. A "perhaps" is nothing.

:::try seventeen
A second calculator begins with $1$ as well and has only one key, which adds $1$. Of course it never shows $0$. Show that no remainder can prove this. What does one have to know instead? Then show without remainders that the first calculator never shows $17$.
+++ A hint
For the second question: which key could have been the last one?
+++ Ours
On division by $m$ the second calculator reaches $1, 2, \dots, m - 1$ and then $0$, so it reaches all remainders. Each $m$ says "perhaps". But "the number is at least $1$" is true at the beginning and is kept by the key. So one has to know a bound and not a remainder.

On the first calculator the last key before $17$ was not "times $3$", since $3$ does not divide $17$. So it was the other one, and before it there was $4$. But $3$ does not divide $4$, and $4x + 1 = 4$ has no whole solution, and the calculator did not begin with $4$. So it never shows $4$, nor $17$.
:::

So there is a choice before all calculation: *what* does one want to know? Whoever chooses badly is told nothing false, but perhaps nothing at all.

:::found
- If $f(t) \le s$ says the same as $t \le g(s)$, then going there and back changes something at most once.
- What one learns on the other side is never false. It may be less than the truth.
:::

# Five reasons
@ When something cannot be built, is there always a reason?

A box contains small parts. Each has one or more wires that lead in, and one that leads out. Each wire has current or has none, $1$ or $0$. Parts can be connected behind one another as one likes, and there are as many of each as one wants. With the box one is to build a lamp circuit with a prescribed behaviour.

Out of "and" and "or" one cannot build "not". Why? Because both *keep the order*: if at some inputs a $0$ becomes a $1$, the output never falls from $1$ to $0$. Whatever one builds from them has the same property. "Not" does not have it.

So we have a table again. On the one side there are the operations with zeros and ones, on the other the properties that are passed on when one connects. To ask there and back means: collect all properties that are common to the parts in the box, and then all operations that have these properties. *Is that what can be built?* On a finite set it is, [if one admits enough properties](A:alg.closure.pol-inv). But how many does one have to know?

Here are five.

- *It keeps $0$.* If all inputs are $0$, so is the output.
- *It keeps $1$.* If all inputs are $1$, so is the output.
- *It keeps the order.* If some inputs are raised from $0$ to $1$, the output does not fall.
- *It is even-handed.* If all inputs are exchanged, $0$ for $1$ and $1$ for $0$, the output is exchanged too.
- *It is a sum.* The output is the sum of some of the inputs, and perhaps $1$, where only even and odd counts.

:::piece gates
:::

*Put parts into the box and take them out.* For each of the five properties you see whether all parts in the box have it.

:::law Five reasons are enough
With the parts in a box one can build every operation on zeros and ones with at least one input exactly if for each of the five properties there is a part in the box that does not have it.
:::

One direction is clear, once one has seen that all five are passed on: then everything that is built from the parts has the property too. And none of the five is had by all operations. The other direction is a small masterpiece of thrift. We have five parts, and of each we know only what it *cannot* do. We build from them step by step.

:::try passed
Show that the last two properties are passed on when parts are connected. Find for each of the five an operation that does not have it.
+++ Ours
*Even-handed.* If all inputs of the circuit are exchanged, the outputs of the first parts are exchanged, so all inputs of the next ones, and so on to the end. *Sums.* If one puts sums into a sum, the result is a sum: inputs that occur an even number of times drop out.

"Not" keeps neither $0$ nor $1$ nor the order. "And" is not even-handed: $0$ and $1$ give $0$, and $1$ and $0$ give $0$ as well. And it is not a sum: in a sum an input that occurs changes the output whenever it is changed, and one that does not occur never does. In "and" the first input matters only if the second is $1$.
:::

:::try constants
Let the box contain a part $f_0$ that does not keep $0$, a part $f_1$ that does not keep $1$, and a part $h$ that is not even-handed. Build a circuit that always gives $0$ and one that always gives $1$.
+++ A hint
Connect all inputs of $f_0$ with a single wire $x$. What can come out?
+++ Another hint
Either you get both constants in this way, or you get "not". If you have "not", use $h$: there are inputs $a_1, \dots, a_k$ for which $h$ gives the same as for the exchanged ones.
+++ Ours
$f_0(x, \dots, x)$ is $1$ for $x = 0$. If it is $1$ for $x = 1$ as well, we have the constant $1$. Otherwise it is "not". In the same way $f_1(x, \dots, x)$ is $0$ for $x = 1$, and is either the constant $0$ or "not". If no "not" has come out, we have both constants.

If we have "not", take inputs $a_1, \dots, a_k$ for which $h$ gives the same value $c$ as for the exchanged ones. Put $x$ into the places with $a_i = 1$ and "not $x$" into the places with $a_i = 0$. For $x = 1$ these are the $a_i$, for $x = 0$ the exchanged ones. So the output is always $c$. With "not" one gets the other constant from it.
:::

:::try fall
Now let the box contain in addition a part $f$ that does not keep the order. Build "not".
+++ A hint
There are inputs for which raising some of them makes $f$ fall. Raise them one after the other.
+++ Ours
There are inputs $a$ and $b$, where $b$ comes from $a$ by raising some places, with $f(a) = 1$ and $f(b) = 0$. Raise the places one after the other. At the beginning there is $1$ and at the end $0$, so at some step the output falls from $1$ to $0$, and there only a single place is raised. Put $x$ into this place and into the others the constants that stand there at this step. This is "not $x$".
:::

:::try nosum
At last let the box contain also a part that is not a sum. Build "and". Why does one then have everything?
+++ A hint
Write the operation as a polynomial: every operation on zeros and ones is a sum of products of inputs, where $1 + 1 = 0$. For instance "or" is $x + y + xy$.
+++ Another hint
As it is not a sum, there is a product with at least two factors. Take a shortest one among these, and put constants into all places but two.
+++ Ours
*Each operation is a polynomial.* It gives $1$ for certain inputs. For each of them there is a product that is $1$ only there: take the factor $x_i$ where the input is $1$, and the factor $1 + x_i$ where it is $0$. The sum of these products is the operation. Multiply out. As $x_i^2 = x_i$, only products of different inputs remain.

Take a shortest product with at least two factors, and call two of them $x$ and $y$. Put $0$ into all places that do not occur in it, and $1$ into the other places of it. Of all products with at least two factors only this one survives, since each other one contains a place outside. So there remains $xy + \alpha x + \beta y + \gamma$ with fixed $\alpha, \beta, \gamma$.

With "not" one can put $x + \beta$ for $x$ and $y + \alpha$ for $y$. Then
$$(x + \beta)(y + \alpha) + \alpha(x + \beta) + \beta(y + \alpha) + \gamma = xy + \alpha\beta + \gamma .$$
This is "and", or its opposite, and then a "not" behind it helps.

With "and" and "not" one has $xy$ and $1 + x$. So one also has "or" and every sum of products as above, if one reads "or" for the sum: the products are never $1$ at the same time. If the operation is $0$ everywhere, take the constant.
:::

Emil Post proved this, in a much larger work that [appeared in 1941](https://en.wikipedia.org/wiki/Functional_completeness).

:::try alone
Which operations with two inputs are enough on their own?
+++ A hint
What must they give for $0, 0$ and for $1, 1$?
+++ Ours
Two: "not both" and "neither nor". The operation must not keep $0$, so it gives $1$ for $0, 0$. It must not keep $1$, so it gives $0$ for $1, 1$. If it gave different values for $0, 1$ and $1, 0$, it would be even-handed. So it gives the same for both, $1$ or $0$. These are the two operations. Both really suffice: they do not keep the order, and they are not sums: a sum gives $1$ for none, for two or for all four of the possible inputs, and these two give it for three and for one.
:::

So the two sides answer each other completely. Whoever claims that something can be built shows the circuit. Whoever claims the opposite shows one of five properties. Nobody has to say "I have tried for a long time".

:::answer 2
**When do two orders answer each other?** Among the gates one side consists of what can be done, the other of what forbids it. Say what "answering" means there, and what it costs to find the other side.
:::

# Questions without a best answer
@ Who has no partner?

Everything hung on a best answer: *the* latest bus, *the* greatest profit, *the* smallest interval. It need not exist.

:::try never
A company with infinitely many buses. For $n = 1, 2, 3, \dots$ one leaves $\frac1n$ hours before eight. All of them arrive at nine. What is $g(9)$? Show that there is no $g$ that belongs to $f$.
+++ Ours
One can leave at every time before eight, but not at eight. Among the times before eight there is no latest. If there were a $g$, then $t \le g(9)$ would hold exactly when $f(t) \le 9$, that is, for all $t < 8$ and no other. But $t = g(9)$ itself satisfies $t \le g(9)$. So $g(9) < 8$, and for $t$ between $g(9)$ and $8$ the sentence is wrong.
:::

What has $f$ done wrong? Each of the times before eight leads to nine o'clock. Eight is their least upper bound, and it leads to "never". *The map $f$ jumps just where the limit is reached.*

:::law Who has a partner
Let every set of elements of $P$ have a least upper bound, and let $f : P \to Q$ be a map into an ordered set. There is a $g$ that belongs to $f$ if and only if $f$ takes the least upper bound of each set to the least upper bound of its images.
:::

[The library has a proof](A:alg.closure.adjoint-exists). The idea is short. If there is a $g$, then an upper bound $s$ of all images $f(t)$ satisfies $t \le g(s)$ for all these $t$, so their least upper bound $u$ satisfies $u \le g(s)$, that is $f(u) \le s$. If $f$ has the property, let $g(s)$ be the least upper bound of all $t$ with $f(t) \le s$.

This is a condition on one map. With it one can see *beforehand* who gets a partner.

:::try nearest
Round each real number to the nearest whole number. For the numbers in the middle, such as $2\frac12$, one has to agree on something: up or down. Is there a $g$ with "the rounded $x$ is $\le n$ exactly when $x \le g(n)$", for all whole $n$?
+++ A hint
Which $x$ are rounded to at most $2$?
+++ Ours
It depends on the agreement. If the middle is rounded down, then $x$ is rounded to at most $n$ exactly when $x \le n + \frac12$. So $g(n) = n + \frac12$ is a partner. If the middle is rounded up, the condition is $x < n + \frac12$, and among these $x$ there is no greatest one. So there is none.

In that case there is a partner on the other side: $n \le$ the rounded $x$ holds exactly when $n - \frac12 \le x$.
:::

A map can have a partner on the one side, on the other, on both, or on neither. And this tells what it respects.

:::try both
Let $\varphi : X \to Y$ be a map between sets. For $A \subseteq X$ let $\varphi(A)$ be the set of its images, and for $B \subseteq Y$ let $\varphi^{-1}(B)$ be the set of all $x$ with $\varphi(x)$ in $B$. Everybody who begins with mathematics learns: $\varphi^{-1}$ respects unions and intersections, but $\varphi$ only unions. Find the reason in partners.
+++ A hint
$\varphi(A) \subseteq B$ says the same as $A \subseteq \varphi^{-1}(B)$.
+++ Another hint
When is $\varphi^{-1}(B) \subseteq A$? Look at the $y$ for which *all* $x$ with $\varphi(x) = y$ lie in $A$.
+++ Ours
By the first hint $\varphi$ has the partner $\varphi^{-1}$ on the right. So $\varphi$ respects least upper bounds, that is unions, and in the same way, with both orders turned round, $\varphi^{-1}$ respects intersections.

But $\varphi^{-1}$ has a partner on its other side too. Let $\varphi_!(A)$ be the set of all $y$ in $Y$ such that every $x$ with $\varphi(x) = y$ lies in $A$. Then $\varphi^{-1}(B) \subseteq A$ says: each $x$ that goes into $B$ lies in $A$. And $B \subseteq \varphi_!(A)$ says the same. So $\varphi^{-1}$ respects unions as well.

$\varphi$ has no partner on the left in general. If $x$ and $x'$ are different with the same image $y$, then $\varphi(\{x\} \cap \{x'\})$ is empty, and $\varphi(\{x\}) \cap \varphi(\{x'\})$ is $\{y\}$.
:::

So "there is an $x$" and "for all $x$" are the two partners of one and the same map. The first says which $y$ have *some* $x$ in $A$, the second which $y$ have *all*.

Finally there is something that the pair never tells. Take the table in which points of a line fit equations: the number $a$ fits the polynomial $q$ if $q(a) = 0$. Everything that holds for tables holds here, without work. One asks for all polynomials that vanish at the points of $A$, and back. But *which sets are closed?*

:::try closed
Find the closed sets of real numbers for this table. Then ask about the other side: is the set of all multiples of $x^2 + 1$ closed?
+++ Ours
If $A$ is finite, the product of the factors $x - a$ with $a$ in $A$ vanishes on $A$ and nowhere else. So $A$ is closed. If $A$ is infinite, only the polynomial $0$ vanishes on $A$, and all numbers fit it. So the closed sets are the finite ones and the whole line.

No real number fits $x^2 + 1$. So the set that fits is empty, and if one asks back, every polynomial fits the empty set. So the multiples of $x^2 + 1$ are not closed: the question goes out with few and comes back with all.
:::

That there are closed sets, and that those on the one side correspond to those on the other, is given for nothing. To know them is work, and it is different work each time.

# Your turn
@ When do two orders answer each other?

Four problems. Each of them has two sides. Find the second one.

:::try gaps
*Leftovers.* Calculate $n + \lfloor \sqrt n \rfloor$ for $n = 1, 2, 3, \dots$ Which numbers never occur?
+++ A hint
$f(n) = \lfloor \sqrt n \rfloor$. How many $n$ have $f(n) < m$?
+++ Ours
$\lfloor \sqrt n \rfloor < m$ holds exactly when $n < m^2$. So $h(m) = m^2 - 1$. The numbers that are missing are $m + h(m) = m^2 + m - 1$, that is $1, 5, 11, 19, 29, \dots$, and no others.
:::

:::try circles
*Circles of friends.* In a finite group some people know each other, and we say that everybody knows themselves. For a set $A$ of people let $A^*$ be the set of all who know everybody in $A$. Which sets satisfy $A = A^*$? Show that every set of people who all know each other is contained in such a set.
+++ A hint
Think of the narrow sets in the plain.
+++ Ours
Exactly the sets in which all know each other and to which nobody can be added. For "all in $A$ know each other" means $A \subseteq A^*$. If $A = A^*$ and $y$ knows everybody in $A$, then $y$ is in $A^* = A$. Conversely, if nobody can be added and $y$ is in $A^*$, then $A$ with $y$ is still a set of people who know each other, so $y$ is in $A$.

If all in $A$ know each other, add somebody who knows all of them, as long as there is somebody. As the group is finite, this ends, and it ends with such a set.
:::

:::try fair
*An even-handed box.* A box contains "not" and the part $m(x, y, z)$ that gives what at least two of its three inputs have. Show that "and" cannot be built. Now somebody may put one more part into the box, whichever they like. Which parts make the box complete?
+++ A hint
Which of the five properties do "not" and $m$ have in common?
+++ Ours
Both are even-handed. "And" is not. So it cannot be built.

"Not" keeps neither $0$ nor $1$ nor the order. And $m$ is no sum: if $y = z$, then $x$ does not matter, and if $y \neq z$, it does. In a sum an input matters always or never. So four of the five reasons have gone already. Every part that is not even-handed removes the last one, and then everything can be built. Every other part leaves it there. So it is exactly the parts that are not even-handed. Even a wire with constant current is enough.
:::

:::try resistors
*Sharing a load.* Two workshops have the costs $ax^2$ and $by^2$ with fixed $a, b > 0$, and $x, y$ may be arbitrary real numbers. Find the smallest total cost for $x + y = n$ without a derivative. What does this have to do with electric resistors?
+++ A hint
What does the market see? Calculate the greatest value of $px - ax^2$.
+++ Another hint
For each price $p$ we have $ax^2 \ge px - \frac{p^2}{4a}$. Add the same for $b$, and choose $p$ well.
+++ Ours
$px - ax^2 = \frac{p^2}{4a} - a\big(x - \frac p{2a}\big)^2$. So the greatest value is $\frac{p^2}{4a}$, for $x = \frac p{2a}$. Let $c$ be the number with $\frac1c = \frac1a + \frac1b$. Then for each $p$
$$ax^2 + by^2 \ge p(x + y) - \frac{p^2}{4a} - \frac{p^2}{4b} = pn - \frac{p^2}{4c} .$$
For $p = 2cn$ the right side is $2cn^2 - cn^2 = cn^2$. So the costs are at least $cn^2$. They are equal to it for $x = \frac p{2a} = \frac{cn}a$ and $y = \frac{cn}b$, and the sum of these is $n$.

So the smallest cost is $cn^2$ with $\frac1c = \frac1a + \frac1b$. This is the rule for two resistors in parallel. There the current $n$ divides itself so that the heat $ax^2 + by^2$ is smallest, and $2cn$ is twice the voltage.
:::

## Still open

*How many operations keep the order?* For $n$ inputs the number of operations on zeros and ones that keep the order is called the [Dedekind number](https://en.wikipedia.org/wiki/Dedekind_number). With $n = 0, 1, 2, 3, 4$ there are $2, 3, 6, 20, 168$. The one for $n = 9$ has $42$ digits and was found in 2023, by two groups independently. For $n = 10$ nobody knows it. According to [a preprint of November 2026](https://arxiv.org/abs/2611.13887) it leaves the remainder $106$ on division by $210$.

*The narrowest roller in space.* In space, too, there are sets with $A = A^*$. Which of them has the smallest volume? Bonnesen and Fenchel guessed the answer in 1934: a tetrahedron with curved faces, three of whose edges are rounded off. One can choose the three edges in two ways, so that they meet in a corner or lie round a face. Both bodies have the same volume, for the width $1$ about $0.4199$. In December 2026 [Mingchang Liu announced a proof](https://hexagonmath.org/pdf/2612.01390v1) that these two and no others have the smallest volume. It has still to be checked by others. [Another preprint of 2026](https://arxiv.org/abs/2610.13964) shows that the volume is at least $0.41275$.

:::answer 3
**When do two orders answer each other?** Write it for somebody who is standing at a bus stop.
:::

:::ours
Two orders answer each other if every comparison on the one side can be exchanged for a comparison on the other: $f(t) \le s$ says the same as $t \le g(s)$. Mostly one sees this by saying both in words and finding that there is a single sentence in the middle. There is a bus that does not leave too early and does not arrive too late. Everything in $A$ fits everything in $B$.

From this one sentence much follows for nothing. Each of the two maps determines the other. Going there and back loses nothing and brings something new only the first time. What stands still on the one side corresponds to what stands still on the other. And hard questions may become easy when they are asked over there: dividing work becomes adding, endlessly many runs become four remainders, and "it cannot be built" becomes a property that one can point to.

A map has a partner if each of its questions has a best answer. Whether this is so, one sees from what the map respects. But that there is a pair does not say what stands still. Which sets are closed, which functions, which boxes: this has to be found out each time anew.
:::
