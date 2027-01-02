title: The lost day
question: What does a choice leave behind, if it does not fit with adding?
design: cocycle
needs: groups, commuting and not commuting; remainders and quotients; coprime numbers; limits of sequences in the chapters on nearly adding; words in two letters and their inverses in one chapter
colour: #1e3a5f
form: chapters

# The lost day
@ Who made the mistake?

On the ninth of July 1522 a ship reached the Cape Verde Islands. It was the Victoria, the last of five ships with which Ferdinand Magellan had set out to sail round the world. On board Antonio Pigafetta had kept a diary for nearly three years, day after day. By his diary it was a Wednesday. But the people on land said that it was Thursday.

Pigafetta was [much amazed](https://webspace.science.uu.nl/~gent0113/idl/idl_discovery.htm), for he had written down each day without leaving one out. And he was right. He had not made a mistake, and the people on land had not made one either.

Today every traveller knows the reason. Whoever goes to the west puts the watch back, again and again. Whoever goes to the east puts it forward. After a journey round the world these small changes add up to a whole day. In order that nobody needs to be amazed any more, there is a date line in the Pacific Ocean. Whoever crosses it changes the date.

:::piece globe
:::

*You look at the earth from above the north pole. The sun stands still, and it is noon at $0$. Travel round, and move the date line.* Where the line lies has been decided by people, and it has been moved more than once. At the end of 2011 Samoa went over to the other side of it, and there was no 30 December there.

Let us describe a place by a number $x$ between $0$ and $1$, the part of a full turn by which it lies to the east of $0$. Places can be added, like hours on a clock: $x + y$ is the place that is as far to the east of $x$ as $y$ is to the east of $0$. For each place one has to decide by how much its calendar is ahead of the calendar at $0$, measured in days. Call this number $s(x)$. Since the sun decides about the hour, $s(x)$ must be one of the numbers
$$\dots,\ x - 1,\ x,\ x + 1,\ x + 2,\ \dots$$
Which one it is can be *chosen*. At first each place may choose for itself.

:::try round
A traveller goes from place to place, from $x_0$ over $x_1, x_2, \dots$ to $x_n = x_0$. On the step from $x_{i-1}$ to $x_i$ they travel a part $d_i$ of a full turn, positive to the east and negative to the west. Their own count is ahead by $d_i$ days after this step. The calendars on land say $s(x_i) - s(x_{i-1})$ instead. Show that the difference $e_i = d_i - s(x_i) + s(x_{i-1})$ is a whole number, and find the sum of all $e_i$.
+++ A hint
Write the sum out. What cancels?
+++ Ours
$s(x_i)$ and $s(x_{i-1}) + d_i$ belong to the same place, $x_i$. So they differ by a whole number of days.

In the sum each $s(x_i)$ occurs once with plus and once with minus, and since $x_n = x_0$, everything of this kind cancels. What is left is $d_1 + \dots + d_n$. This is the number of times that the traveller has gone round the earth, where turns to the west count as negative.
:::

:::law Moved, and not removed
On a round trip the corrections of the date add up to the number of turns round the earth. Another choice of the calendars changes the single corrections, but not their sum.
:::

So the lost day belongs neither to the diary nor to the people on land. It belongs to the earth, which is round. One may put the correction at one place, as we do today, or spread it over many.

:::try fogg
In a novel by Jules Verne, Phileas Fogg travels round the world to the east in order to win a bet. By his own count he has been away for $80$ days, and he believes that he is a few minutes late. How many days have gone by in London? How long, on average, were his days?
+++ Ours
He has gone once round the earth to the east, so he has counted one day more than people in London. There only $79$ days have gone by, and he wins.

His $80$ days from noon to noon took $79 \cdot 24$ hours. So each of them had $23$ hours and $42$ minutes on average. Nobody tells him, and his servant finds it out by chance.
:::

:::try noon
A plane flies to the west, just as fast as the sun. It starts on Tuesday at noon and flies for $24$ hours. All the time it is noon outside. So when does it become Wednesday?
+++ Ours
At the date line. West of it the calendar is one day ahead. The passengers see Tuesday noon at all places up to the line, and then Wednesday noon at all places behind it. When they are back, $24$ hours have gone by, and it is Wednesday at noon, as it should be.

There must be a place where the date changes, even if nobody had thought about it. Otherwise it would be Tuesday for ever.
:::

:::try twolines
In a book each of three countries has a line of its own: on crossing it to the east one takes off $a$, $b$ or $c$ days, which are whole numbers and may be negative or $0$. Everywhere else the date goes on without a jump. Which $a, b, c$ are possible?
+++ Ours
Going once round to the east, the traveller has put the watch forward by $24$ hours. The corrections must make up for it. So $a + b + c = 1$. For example $1, 1, -1$ is possible. So there may be many lines, but not none.
:::

## Adding places

There is a second way to see what is wrong, without going round.

:::try half
Show that one cannot choose the numbers $s(x)$ so that $s(x) + s(y) = s(x + y)$ holds for all places $x$ and $y$. One single place is enough to see it.
+++ A hint
Which place, added to itself, gives $0$?
+++ Ours
From $s(0) + s(0) = s(0)$ one gets $s(0) = 0$. Let $h$ be the place on the other side of the earth, half a turn away. Then $h + h = 0$, so $s(h) + s(h) = 0$, and $s(h) = 0$. But $s(h)$ is one of the numbers $\dots, -\frac12, \frac12, \frac32, \dots$.
:::

So a choice leaves something behind. Let us write it down, for every two places:
$$f(x, y) = s(x) + s(y) - s(x + y) .$$
This is always a whole number of days. If everybody chooses $s(x)$ between $0$ and $1$, without $1$, then $f(x, y)$ is $0$ or $1$, depending on whether $x$ and $y$ together make less than a full turn or not. With other choices one gets other tables.

The questions are now these. When can one choose so well that nothing is left behind? What does one do if it is impossible? And can one perhaps make use of what is left?

:::answer 0
A first answer, however rough. **What does a choice leave behind, if it does not fit with adding?**
:::

# Forty-nine hours
@ When can one choose so well that nothing goes wrong?

A bell is to ring $24$ times and then begin again from the start. It is to ring exactly once at each hour of the day: once at one o'clock, once at two, and so on, but on different days of the week. Each of these $24$ bells may choose its weekday. Is there a choice that fits with adding?

This means the following. Let $s(x)$ be the hour of the week, from $0$ to $167$, at which the bell for the hour $x$ of the day rings. If one goes on from there by $s(y)$ hours, one should be at $s(x + y)$, where hours of the day are added modulo $24$ and hours of the week modulo $168$.

:::piece bells
:::

*Choose how many days pass between two bells, besides one hour. Then the $24$ bells are drawn.* For a week of seven days there is a good choice. Change the number of days in a week too.

:::try bells
Show that in a week of seven days one good choice is to let the bell ring every $49$ hours. Show that no other choice fits.
+++ A hint
If $s$ fits with adding, all is known as soon as one knows $s(1)$.
+++ Ours
If $s$ fits, then $s(x)$ is $x$ times $s(1)$. Here $s(1) = 1 + 24d$ with a number $d$ of days from $0$ to $6$. And $24 \cdot s(1)$ must be $s(0) = 0$ modulo $168 = 24 \cdot 7$. So $1 + 24d$ must be divisible by $7$. As $24 = 21 + 3$, this says $3d \equiv -1$, so $d = 2$. This gives $s(1) = 49$.

And $49$ does fit: $24 \cdot 49 = 168 \cdot 7$, so after $24$ bells all begins again. So $x \mapsto 49x$ depends only on $x$ modulo $24$, and $49x$ leaves the remainder $x$ modulo $24$.
:::

:::try sixdays
Show that in a week of six days there is no good choice. For which numbers $k$ of days in a week is there one?
+++ Ours
With $k$ days the condition is that $1 + 24d$ is divisible by $k$ for some $d$. This is possible exactly if $24$ and $k$ have no common divisor greater than $1$: if $q$ divides both, then it divides $24d$, and it would divide $1$. And if they have none, one can solve $24d \equiv -1$ modulo $k$. So $5$ and $7$ are possible, with a bell every $25$ and every $49$ hours. But $6$ and $8$ are not.
:::

We have found the good choice by trying. Could one have *calculated* it from a bad one? For this we need to know one thing about tables of errors.

## The test

Let us say in general what is going on. There is a group $G$, and in it a subgroup $A$ whose elements commute with all elements of $G$. We write $A$ with $+$. We look at the elements of $G$ only up to $A$, so at the cosets, which form a group $Q$. In each coset $x$ we choose an element $s(x)$. Then $s(x)s(y)$ and $s(xy)$ lie in the same coset, and so there is exactly one $f(x, y)$ in $A$ with
$$s(x)\,s(y) = f(x, y)\,s(xy) .$$
In the first example $G$ are the days and parts of days, $A$ the whole days and $Q$ the places. In the second one $G$ are the hours of the week, $A$ are the weekdays, always at the same hour, and $Q$ are the hours of the day.

:::try test
Compare $(s(x)s(y))s(z)$ with $s(x)(s(y)s(z))$. Which equation does the table $f$ have to satisfy?
+++ Ours
The first is $f(x, y)\,s(xy)\,s(z) = f(x, y)\,f(xy, z)\,s(xyz)$. The second is $s(x)\,f(y, z)\,s(yz)$, and because elements of $A$ commute with everything, it is $f(y, z)\,f(x, yz)\,s(xyz)$. So
$$f(x, y) + f(xy, z) = f(y, z) + f(x, yz) . \tag{1}$$
:::

If one chooses $c(x)\,s(x)$ instead, with any $c(x)$ in $A$, then the new table is
$$f(x, y) + c(x) + c(y) - c(xy) .$$
So we want to find numbers $c(x)$ that make this $0$.

:::read R:dev.grp.sections.cocycle.square-roots | What does a section fail by?
There square roots of points on a circle are chosen, and the two formulas are derived also for the case that elements of $A$ do not commute with those of $G$.
:::

## Ask everybody

Suppose that $Q$ has finitely many elements. Here is a way that needs no idea at all. For a given $x$, each $z$ in $Q$ has an opinion about how wrong $s(x)$ is, namely $f(x, z)$. Ask them all, and take the average.

:::law Ask everybody
Let $Q$ be a group with $n$ elements. Let $A$ be a commutative group in which each element can be divided by $n$ in exactly one way. If a table $f$ with values in $A$ satisfies (1), then
$$f(x, y) = S(x) + S(y) - S(xy), \qquad S(x) = \frac1n \sum_{z} f(x, z) .$$
So with $c(x) = -S(x)$ nothing is left behind.
:::

:::try everybody
Prove it.
+++ A hint
Add the equation (1) over all $z$ in $Q$. What does $yz$ run through?
+++ Ours
If $z$ runs through all of $Q$, then so does $yz$. So adding (1) over all $z$ gives
$$n f(x, y) + n S(xy) = n S(y) + n S(x) .$$
Divide by $n$.
:::

Try it on the bells. Let each bell ring on the first day of the week, $s(x) = x$ for $x = 0, \dots, 23$. Then $f(x, z)$ is one day if $x + z \geq 24$, and otherwise $0$.

:::try mean
Calculate $S(x)$ for the bells in a week of seven days. Which choice do you get?
+++ A hint
For how many $z$ is $x + z \geq 24$? And what is a twenty-fourth of a day, if days are counted modulo $7$?
+++ Ours
There are $x$ such $z$, from $24 - x$ to $23$. So $S(x)$ is $x$ times the twenty-fourth part of one day. Modulo $7$ we have $24 \cdot 5 = 120 \equiv 1$. So the twenty-fourth part of one day is *five days*, and $S(x) = 5x$. The correction is $c(x) = -5x \equiv 2x$ days. So the new choice is $x$ hours and $2x$ days, and this is $49x$ hours.
:::

So asking everybody gives the forty-nine hours by itself. The only thing one needs is that dividing makes sense. In a week of six days nobody can say what the twenty-fourth part of a day is.

:::try coprime
Let $A$ be a finite commutative group with $m$ elements, and let $m$ and $n$ have no common divisor greater than $1$. Show that each element of $A$ can be divided by $n$ in exactly one way. Show that in this case any two good choices are the same.
+++ A hint
There are whole numbers $u, v$ with $un + vm = 1$.
+++ Ours
For each $a$ in $A$ we have $ma = 0$, so $a = una + vma = n(ua)$. So $a$ can be divided by $n$. If $nb = nb'$, then $b = unb = unb' = b'$.

If $s$ and $c\,s$ both fit with multiplying, then $0 = c(x) + c(y) - c(xy)$, so $c$ is a homomorphism from $Q$ to $A$. So $n\,c(x) = c(x^n) = c(1) = 0$, and since division by $n$ has only one result, $c(x) = 0$.
:::

:::try onlyzero
Let $Q$ be a finite group. Show that the only homomorphism from $Q$ to the real numbers with addition is $0$. Conclude: if all values of $f$ are real numbers, then there is exactly one good choice.
+++ Ours
Real numbers can be divided by $n$ in exactly one way. So the last proof works word for word. Asking everybody shows that there is a good choice. And two good choices differ by a homomorphism from $Q$ to the real numbers, which is $0$.
:::

This is the beginning of a theorem of Issai Schur, which [holds even if $A$ does not commute with the rest](A:grp.extensions.schur-zassenhaus-abelian-kernel): if the numbers of elements are coprime, there is always a good choice.

:::answer 1
Once more, and perhaps in other words. **What does a choice leave behind, if it does not fit with adding?**
:::

# Signs
@ Is it bad if the table does not pass the test?

Let us now go the other way. Begin with a table of errors, and build something with it.

Take rows of zeros and ones, such as $x = (x_1, x_2)$, and add them place by place, with $1 + 1 = 0$. For each row $x$ let there be a unit $u_x$, and let
$$u_x\,u_y = \pm\, u_{x+y} .$$
The signs are free. We write them as $(-1)^{f(x, y)}$ with a table $f$ of zeros and ones, and the unit $u_0$ shall be the number $1$, so that $f(0, y) = f(x, 0) = 0$. With these units one can calculate as with numbers. A number is now a sum $a = \sum a_x u_x$ with real $a_x$, and products are multiplied out.

With rows of length one there are two units, $1$ and $u$, and $u\,u = \pm 1$. If one chooses the minus sign, these are the complex numbers. They can do something special: the length of a product is the product of the lengths. For rows of length two William Hamilton found such signs in 1843, after a long search:

$$f(x, y) = x_1y_1 + x_2y_2 + x_1y_2 .$$

:::try hamilton
Which signs do the squares of $u_{10}$, $u_{01}$ and $u_{11}$ get? Do $u_{10}$ and $u_{01}$ commute? Does this table satisfy the equation (1)?
+++ Ours
$f(10, 10) = 1$, $f(01, 01) = 1$, and $f(11, 11) = 1 + 1 + 1 = 1$ modulo $2$. So all three squares are $-1$.

$f(10, 01) = 1$ and $f(01, 10) = 0$. So $u_{10}u_{01} = -u_{11}$ and $u_{01}u_{10} = u_{11}$. They do not commute.

The table is additive in $x$ and in $y$. So both sides of (1) are $f(x, y) + f(x, z) + f(y, z)$, and the brackets do not matter. (These are the quaternions.)
:::

When does such a table have the special property that lengths are multiplied? Let $|a|^2 = \sum a_x^2$.

:::try lengths
Show that $|ab| = |a|\,|b|$ holds for all $a$ and $b$ if and only if
$$f(x, y) + f(x + d,\ y + d) + f(x,\ y + d) + f(x + d,\ y) = 1 \pmod 2 \tag{2}$$
for all rows $x, y$ and each row $d \neq 0$.
+++ A hint
In $|ab|^2$ many products $a_x a_{x'} b_y b_{y'}$ appear. In which squares does one of them occur?
+++ Ours
The part of $ab$ at $u_z$ is $\sum_{x + y = z} (-1)^{f(x, y)} a_x b_y$. In its square the squares $a_x^2b_y^2$ appear, and altogether these give $|a|^2|b|^2$. All the rest must cancel.

A mixed product $a_x a_{x'} b_y b_{y'}$ with $x \ne x'$ appears if $x + y = x' + y'$. Put $d = x + x'$. Then $x' = x + d$ and $y' = y + d$. It comes from the square for $z = x + y$, with the sign of $f(x, y) + f(x + d, y + d)$. And it comes from one other square, the one for $z = x + y + d$, as $a_xb_{y'} \cdot a_{x'}b_y$, with the sign of $f(x, y + d) + f(x + d, y)$. It does not appear anywhere else. So everything cancels exactly if these two signs are always opposite, and this is (2).
:::

What about eight units, with rows of length three? One would like to have both: brackets that do not matter, and lengths that are multiplied.

:::try both
Suppose that a table for rows of length $m$ satisfies (1) and (2). Show that $m \leq 2$.
+++ A hint
What does (2) say for $x = y = 0$? So what is the square of each unit? Do two different units commute?
+++ Another hint
If $x, y, z$ are three rows such that the seven sums are different from $0$, look at the square of $u_xu_yu_z$.
+++ Ours
For $x = y = 0$ the equation (2) says $f(d, d) = 1$. So each unit $u_d$ with $d \neq 0$ has the square $-1$.

Let $x$ and $y$ be different and not $0$. Then $u_xu_y = \pm u_{x+y}$ has the square $-1$ too. So $u_xu_yu_xu_y = -1 = u_x\,(u_yu_y)\,u_x \cdot (-1)$, where we used $u_xu_x = -1$ and $u_yu_y = -1$. So $u_yu_x = -u_xu_y$: two such units change the sign when they change places.

Now let $m \geq 3$, and take $x = 100\dots$, $y = 010\dots$ and $z = 001\dots$. The square of $u_xu_yu_z$ must be $-1$. But in $u_xu_yu_zu_xu_yu_z$ one can move the second $u_x$ past $u_z$ and $u_y$ to the front. This changes the sign twice, and so not at all. We get $u_xu_x \cdot u_yu_zu_yu_z = (-1)(-1) = 1$. This is a contradiction. All this calculating was allowed only because the brackets do not matter.
:::

So one has to give up something. John Graves, a friend of Hamilton's, gave up the brackets, and already in December 1843 he had eight units.

:::piece signs
:::

*Press three units one after the other.* You see the product with both brackets. Find three for which the brackets matter, and three for which they do not.

:::law Eight squares
Let $x = (x_1, x_2, x_3)$ and $y = (y_1, y_2, y_3)$, and
$$f(x, y) = \sum_{i \le j} x_iy_j + y_1x_2x_3 + x_1y_2x_3 + x_1x_2y_3 \pmod 2 .$$
With these signs $|ab| = |a|\,|b|$ holds for all $a$ and $b$ with eight real entries. The two bracketings of $u_x, u_y, u_z$ have different signs exactly if $0, x, y, z$ and their sums are eight different rows.
:::

:::try octonions
Prove the first part. Write $f = \beta + T$, where $\beta$ is the sum with $i \leq j$ and $T$ consists of the three other terms.
+++ A hint
$\beta$ is additive in $x$ and in $y$. What does $\beta$ contribute to the left side of (2)?
+++ Another hint
$T$ is additive in $y$ only. So its contribution to (2) is $T(x, d) + T(x + d, d)$.
+++ Ours
Since $\beta$ is additive in both places, it contributes $\beta(d, d)$ to (2). All other terms occur twice.

$T$ is additive in $y$. So $T(x, y) + T(x, y + d) = T(x, d)$, and $T(x + d, y) + T(x + d, y + d) = T(x + d, d)$. In
$$T(x + d,\ d) = d_1(x_2 + d_2)(x_3 + d_3) + d_2(x_1 + d_1)(x_3 + d_3) + d_3(x_1 + d_1)(x_2 + d_2)$$
the terms with two $x$ are those of $T(x, d)$. The terms with one $x$ occur in pairs: $d_1d_3x_2$ for example comes from the first bracket and from the last. What remains is $3\,d_1d_2d_3 = d_1d_2d_3$. So the left side of (2) is
$$d_1 + d_2 + d_3 + d_1d_2 + d_1d_3 + d_2d_3 + d_1d_2d_3 = 1 - (1 - d_1)(1 - d_2)(1 - d_3) \pmod 2 .$$
This is $1$ if at least one $d_i$ is $1$.
:::

:::try brackets
Prove the second part: how large is the difference of the two sides of (1)?
+++ A hint
$\beta$ contributes nothing. Use again that $T$ is additive in its second place.
+++ Ours
From $T(x, y) + T(x, y + z) = T(x, z)$ we see that the difference of the two sides of (1) is
$$T(x, z) + T(y, z) + T(x + y,\ z) .$$
The terms with two $x$ or two $y$ cancel. What is left is
$$z_1(x_2y_3 + x_3y_2) + z_2(x_1y_3 + x_3y_1) + z_3(x_1y_2 + x_2y_1) .$$
This is the determinant of the three rows, modulo $2$. It is $1$ exactly if no sum of some of the rows is $0$, and this means that the eight sums are all different.
:::

:::try two
Show that the brackets never matter if only two different units occur, as in $u_x(u_xu_y)$ and $(u_xu_y)u_x$. Conclude that $a(ab) = (aa)b$ holds for a unit $a = u_x$ and *every* $b$ with eight entries. So how does one divide by a unit?
+++ Ours
If two of the three rows are equal, then two of the eight sums are equal, and by the law both bracketings have the same sign. The same is true if one of the rows is $0$.

Every $b$ is a sum of multiples of units, and products are multiplied out. So $u_x(u_xb) = (u_xu_x)b$. For $x \neq 0$ this is $-b$. So one undoes the multiplication by $u_x$ if one multiplies by $-u_x$. Without this law on two units nobody would want to calculate with such numbers.
:::

So a table that does not pass the test need not be worthless. What is left over has been measured once more, and this second error is a well-known friend, the determinant.

What one gets is a formula without any units. If two whole numbers are each a sum of eight squares, one can calculate eight squares for their product. Carl Ferdinand Degen had found this formula already in 1818. With sixteen squares it is over: [such formulas exist only for $1$, $2$, $4$ and $8$](A:ring.clifford.hurwitz). Adolf Hurwitz proved this in 1898.

# Nearly
@ What if the mistakes stay small?

How many days are there in $n$ years? In our calendar each year has $365$ days. Each fourth year has one more, but not each hundredth, except that each four-hundredth does. Let $D(n)$ be the number of days in the first $n$ years of this calendar, so that
$$D(n) = 365\,n + \lfloor n/4 \rfloor - \lfloor n/100 \rfloor + \lfloor n/400 \rfloor .$$
Here $\lfloor t \rfloor$ is $t$ rounded down. If this were exactly additive, one year would be as long as the other. It is not, and cannot be, because no year may begin in the middle of a day. But the mistakes do not grow.

:::try calendar
Show that $D(m + n) - D(m) - D(n)$ always lies between $-1$ and $2$, for all whole numbers $m, n \ge 0$. Which number $\alpha$ has the property that $D(n) - \alpha n$ stays bounded?
+++ A hint
What can $\lfloor s + t \rfloor - \lfloor s \rfloor - \lfloor t \rfloor$ be?
+++ Ours
$\lfloor s + t \rfloor - \lfloor s \rfloor - \lfloor t \rfloor$ is $0$ or $1$. Two of the three roundings count with plus, and one with minus. So the error is between $0 - 1 + 0$ and $1 - 0 + 1$.

Without rounding one has $\alpha = 365 + \frac14 - \frac1{100} + \frac1{400} = 365.2425$, and $D(n)$ differs from $\alpha n$ by less than $2$. For any other number the difference would grow without bound.
:::

So behind the jumping numbers $D(n)$ there is one exact number, and it can be found from them. Is this always so?

Let $f$ be a map from a commutative group $G$ to the real numbers. It is *nearly additive* if there is a bound $\delta$ with
$$|f(x + y) - f(x) - f(y)| \leq \delta \quad \text{for all } x, y .$$
Nothing else is known. Perhaps the values have been measured badly, or somebody has added small mistakes on purpose.

:::piece steps
:::

*The points belong to a nearly additive rule with mistakes that somebody has hidden in it. The straight line uses only one value, the one at $2^k$.* Make $k$ larger.

Stanisław Ulam asked in 1940 whether near such a map there is always an exactly additive one. Donald Hyers gave the answer a year later.

:::law Something exact nearby
Let $G$ be a commutative group and $f: G \to \mathbb R$ with $|f(x + y) - f(x) - f(y)| \le \delta$ for all $x, y$. Then there is exactly one additive map $g: G \to \mathbb R$ for which $f - g$ is bounded. It is
$$g(x) = \lim_{k \to \infty} \frac{f(2^k x)}{2^k} ,$$
and $|f(x) - g(x)| \leq \delta$ for all $x$.
:::

:::try limit
Show that the limit exists, and that it differs from $f(x)$ by at most $\delta$.
+++ A hint
Compare $f(2x)$ with $2f(x)$. Then compare two neighbours in the sequence.
+++ Ours
With $y = x$ we have $|f(2x) - 2f(x)| \leq \delta$. Use this for $2^kx$ in place of $x$, and divide by $2^{k+1}$:
$$\left| \frac{f(2^{k+1}x)}{2^{k+1}} - \frac{f(2^kx)}{2^k} \right| \leq \frac{\delta}{2^{k+1}} .$$
So the steps of the sequence are at most $\frac\delta2, \frac\delta4, \frac\delta8, \dots$. Their sum is at most $\delta$. So the sequence has a limit, and it is at most $\delta$ away from the first member $f(x)$.
:::

:::try additive
Show that $g$ is additive, and that it is the only one. Where do you need that $G$ is commutative?
+++ A hint
Use the inequality for $2^kx$ and $2^ky$.
+++ Ours
Since $G$ is commutative, $2^k(x + y) = 2^kx + 2^ky$. So
$$\left| \frac{f(2^k(x + y))}{2^k} - \frac{f(2^kx)}{2^k} - \frac{f(2^ky)}{2^k} \right| \leq \frac{\delta}{2^k} ,$$
and in the limit $g(x + y) = g(x) + g(y)$. Without commuting, $x + y + x + y$ would not be $x + x + y + y$, and the first equation would fail.

If $h$ is another additive map with $f - h$ bounded, then $g - h$ is additive and bounded, by $M$ say. Then $n\,|g(x) - h(x)| = |g(nx) - h(nx)| \leq M$ for all $n$, so $g(x) = h(x)$.
:::

:::try floor
Each square of an endless sheet of squared paper has a whole number for its height: the square in column $m$ and row $n$ has the height $f(m, n)$. Somebody has built a sloping roof out of cubes, and made mistakes here and there. All that one knows is that $f$ is nearly additive with the bound $\delta$, where squares are added as pairs. Show that there is exactly one plane through the corner $(0, 0)$ that stays near the roof everywhere. How far away from it can the roof be?
+++ Ours
The pairs $(m, n)$ of whole numbers form a commutative group. So there is exactly one additive $g$ with $f - g$ bounded, and $|f - g| \leq \delta$. An additive $g$ satisfies $g(m, n) = m\,g(1, 0) + n\,g(0, 1)$. This is the height of a plane, $\alpha m + \beta n$. So the roof is nowhere more than $\delta$ above or below it.
:::

Compare this with asking everybody. There we took an average over all elements of a finite group. Here there are infinitely many, and we cannot ask them all. But one can ask $x, 2x, 3x, \dots$, and so many of them that a bounded mistake does not count any more.

:::try measure
Somebody tells you that a rule $f$ on the whole numbers is nearly additive with $\delta = 1$, and that $f(1000) = 1414$. What do you know about $f(1\,000\,000)$?
+++ Ours
There is a number $\alpha$ with $|f(n) - \alpha n| \leq 1$ for all $n$. So $1000\,\alpha$ lies between $1413$ and $1415$. So $1\,000\,000\,\alpha$ lies between $1\,413\,000$ and $1\,415\,000$, and $f(1\,000\,000)$ between $1\,412\,999$ and $1\,415\,001$.
:::

:::answer 2
You have seen mistakes that can be removed, mistakes that are useful, and mistakes that stay small. **What does a choice leave behind, if it does not fit with adding?**
:::

# Clicks
@ Can one make the numbers out of rules that nearly add?

A wheel turns, and a small pin on it makes a counter go on. After $n$ turns the counter shows a whole number $f(n)$. If the wheel has a circumference of $\sqrt2$ metres and the counter counts full metres, it shows $1, 2, 4, 5, 7, 8, 9, 11, \dots$ after $1, 2, 3, \dots$ turns. No single number in this list is $\sqrt2$. But the list as a whole knows everything about $\sqrt2$.

Turn this round. Forget that there are real numbers. Keep only the whole numbers, and the rules $f: \mathbb Z \to \mathbb Z$ that nearly add:
$$|f(m + n) - f(m) - f(n)| \leq \delta \quad \text{with some } \delta \text{ that may depend on } f .$$
Say that two rules are *the same number* if their difference is bounded. Can one calculate with these things as with real numbers?

:::try roottwo
For $n \geq 0$ let $f(n)$ be the largest whole number $m$ with $m^2 \leq 2n^2$, and let $f(-n) = -f(n)$. For this rule one needs only whole numbers. Show that it nearly adds. What is $f(f(n))$ for $n \geq 1$?
+++ A hint
You may use $\sqrt2$ in the proof: $f(n) = \lfloor \sqrt2\,n \rfloor$.
+++ Ours
For every $n$ we have $|f(n) - \sqrt2\,n| < 1$. So $f(m + n) - f(m) - f(n)$ is less than $3$ in absolute value.

Let $n \geq 1$. Since $\sqrt2$ is not a fraction, $\sqrt2\,n - 1 < f(n) < \sqrt2\,n$. So $f(f(n)) < \sqrt2\,f(n) < 2n$, and $f(f(n)) > \sqrt2\,f(n) - 1 > 2n - \sqrt2 - 1$. So $f(f(n))$ is $2n - 1$ or $2n - 2$.

So "do $f$, then $f$ again" is the same number as $n \mapsto 2n$. This is how one sees that $f$ is a root of $2$: one does it *twice*.
:::

:::piece clicks
:::

*Two rules, one after the other, in both orders.* Count a few steps upwards. How far apart can the two results be?

So multiplying is easy to explain. One does not calculate a table of products. One does one rule after the other. Two rules can be added as well: $(f + g)(n) = f(n) + g(n)$.

:::law A number is a rule that nearly adds
For each rule $f: \mathbb Z \to \mathbb Z$ that nearly adds there is exactly one real number $\alpha$ such that $f(n) - \alpha n$ is bounded. Each real number belongs to some rule, and two rules belong to the same number exactly if their difference is bounded. If $f$ belongs to $\alpha$ and $g$ to $\beta$, then $f + g$ belongs to $\alpha + \beta$, and $n \mapsto f(g(n))$ belongs to $\alpha\beta$.
:::

:::try slopes
Prove the law.
+++ A hint
An additive map from $\mathbb Z$ to $\mathbb R$ is $n \mapsto \alpha n$.
+++ Ours
By the law of Hyers there is exactly one additive $g: \mathbb Z \to \mathbb R$ for which $f - g$ is bounded, and $g(n) = \alpha n$ with $\alpha = g(1)$. A given $\alpha$ belongs to $n \mapsto \lfloor \alpha n \rfloor$, which nearly adds with $\delta = 1$. If $f$ and $f'$ belong to $\alpha$ and $\alpha'$, then $f(n) - f'(n)$ differs from $(\alpha - \alpha')n$ by a bounded number. So it is bounded exactly if $\alpha = \alpha'$.

Let $|f(n) - \alpha n| \leq C$ and $|g(n) - \beta n| \leq C'$ for all $n$. The sum is clear. And
$$|f(g(n)) - \alpha\beta n| \leq |f(g(n)) - \alpha\,g(n)| + |\alpha|\,|g(n) - \beta n| \leq C + |\alpha|\,C' .$$
In particular the rule $n \mapsto f(g(n))$ nearly adds, since it is near to an additive one.
:::

:::try order
Why does it not matter for the number in which order one does two rules? How far apart can $\lfloor \alpha \lfloor \beta n \rfloor \rfloor$ and $\lfloor \beta \lfloor \alpha n \rfloor \rfloor$ be, if $\alpha, \beta > 0$?
+++ Ours
Both belong to $\alpha\beta = \beta\alpha$.

With $\beta n - 1 < \lfloor \beta n \rfloor \leq \beta n$ one gets $\alpha\beta n - \alpha - 1 < \lfloor \alpha \lfloor \beta n \rfloor \rfloor \leq \alpha\beta n$. The other one lies between $\alpha\beta n - \beta - 1$ and $\alpha\beta n$. So they are less than $1 + \max(\alpha, \beta)$ apart.
:::

:::try divide
Let $f$ be a rule that belongs to $\alpha > 0$. Describe a rule that belongs to $\frac1\alpha$, without using $\alpha$.
+++ A hint
How many turns does the wheel need until the counter shows at least $n$?
+++ Ours
For $n \geq 0$ let $g(n)$ be the smallest $m \geq 0$ with $f(m) \geq n$, and let $g(-n) = -g(n)$ for $n > 0$. There is such an $m$, because $f(m)$ stays near $\alpha m$ and so becomes as large as one likes.

Let $|f(m) - \alpha m| \leq C$ for all $m$, and let $m = g(n)$. Then $n \leq f(m) \leq \alpha m + C$. If $m \geq 1$, then $m - 1$ was not enough, so $n > f(m - 1) \geq \alpha m - \alpha - C$. If $m = 0$, the second inequality $n \geq \alpha m - \alpha - C$ holds anyway. So $|\alpha\,g(n) - n| \leq C + \alpha$. Divide by $\alpha$: the rule $g$ stays near $\frac n\alpha$.
:::

So nobody needs to know beforehand what a real number is. One can *define* the real numbers in this way, as rules between whole numbers, up to bounded mistakes, and then prove all that one wants to know about them. This was noticed by Stephen Schanuel and has been found again by others. [Norbert A'Campo](https://arxiv.org/abs/math/0301015) called it a natural construction. It is also named [after Eudoxus](https://arxiv.org/abs/math/0405454), who in the fourth century before Christ compared two lengths by asking which multiples of the one exceed which multiples of the other.

In our chapters so far the mistakes were something that one would like to get rid of. Here everything is *made* of them. A rule without mistakes, $f(n) = an$ with whole $a$, is only a whole number. For all fractions, and for $\sqrt2$ and $\pi$, one needs the mistakes.

# Strange clocks
@ How fast is a clock that runs unevenly?

In February 1665 Christiaan Huygens lay ill in bed and looked at two pendulum clocks that hung next to each other. They were ticking exactly in time, in opposite directions. When he disturbed them, they came back to it within half an hour. He wrote of an odd kind of sympathy. Two things that go round, and that influence each other only a little, like to fall into step.

Let us describe a thing that goes round and is pushed by a second one. Look at it once a day, always at the same time. If it stands at $t$ today, it will stand at $F(t)$ tomorrow. Here we count full turns as well, so that $3.25$ means: three turns and a quarter. What happens does not depend on the number of full turns. So
$$F(t + 1) = F(t) + 1 .$$
Further let $F$ be continuous and increasing: one hand position does not overtake another. We call such an $F$ a *strange clock*. If $F(t) = t + \alpha$, it turns evenly, by $\alpha$ each day. But if it is slowed down at one place and pushed on at another, how fast is it?

:::try speed
Let $F$ and $G$ be two strange clocks. Show that
$$|F(G(0)) - F(0) - G(0)| < 1 .$$
Let $F^n$ mean to do $F$ $n$ times. Conclude that $F^{2^k}(0)/2^k$ has a limit.
+++ A hint
Let $G(0) = m + r$ with a whole number $m$ and $0 \le r < 1$. Between which numbers lies $F(r)$?
+++ Ours
$F(G(0)) = F(r) + m$, and as $F$ is increasing, $F(0) \leq F(r) < F(1) = F(0) + 1$. So $F(G(0)) - F(0) - G(0) = F(r) - F(0) - r$. Here $F(r) - F(0)$ and $r$ both lie between $0$ and $1$, without $1$. So the difference is less than $1$ in absolute value.

Let $f(n) = F^n(0)$ for $n \geq 1$. With $F^m$ and $F^n$ in place of $F$ and $G$ we have $|f(m + n) - f(m) - f(n)| < 1$. The first step in the proof of Hyers needs only this.
:::

So each strange clock has an average speed $\varrho(F)$, and again it is the one exact number near something that only nearly adds. By the same proof $|F^n(0) - n\,\varrho(F)| \leq 1$ for all $n \geq 1$: a strange clock with the speed $\varrho$ is never more than one turn away from an even one. Henri Poincaré found [this number](A:top.dynamics.rotation-number) in 1885.

:::try start
Show that it does not matter where the clock begins: $F^n(t)/n$ tends to $\varrho(F)$ for each $t$.
+++ Ours
Let $m \leq t < m + 1$ with a whole number $m$. Since $F^n$ is increasing, $F^n(0) + m \leq F^n(t) < F^n(0) + m + 1$. Divide by $n$. The numbers $\frac mn$ and $\frac{m+1}n$ tend to $0$, and $F^n(0)/n$ tends to $\varrho(F)$ because $|F^n(0) - n\varrho(F)| \leq 1$.
:::

:::piece clocks
:::

*The clock is $F(t) = t + \Omega + \frac{k}{2\pi}\sin 2\pi t$. The curve shows the average speed for each $\Omega$.* For $k = 0$ it turns evenly, and the speed is $\Omega$. What happens if $k$ becomes larger?

The curve [gets steps](A:top.circle-maps.arnold). On each step the speed stays the same, although one turns the knob $\Omega$. And the steps are at fractions.

:::law In step
Let $F$ be a strange clock, $p$ a whole number and $q \geq 1$. Then $\varrho(F) = \frac pq$ if and only if there is a position $t$ with $F^q(t) = t + p$: from there the clock makes exactly $p$ turns in $q$ days, again and again.
:::

:::try step
Prove the law.
+++ A hint
One direction is easy. For the other, look at $G(t) = F^q(t) - p$. What speed does it have? What if $G(t) = t$ never happens?
+++ Another hint
$G(t) - t$ is continuous, and it has the same value at $t$ and $t + 1$. So it has a smallest and a largest value.
+++ Ours
If $F^q(t) = t + p$, then $F^{qn}(t) = t + np$. Divided by $qn$ this tends to $\frac pq$.

Now let $\varrho(F) = \frac pq$. The map $G(t) = F^q(t) - p$ is a strange clock too, with $G^n(t) = F^{qn}(t) - np$. So its speed is $q \cdot \frac pq - p = 0$. Suppose that $G(t) \neq t$ for all $t$. Since $G(t) - t$ is continuous, it is always positive or always negative. Let it be positive. It has a smallest value $\mu > 0$, because it repeats after $1$. So with each step $G$ goes on by at least $\mu$, and $G^n(0) \geq n\mu$. So the speed would be at least $\mu$, and not $0$. If it is always negative, one argues in the same way.
:::

:::try lock
Let $0 < k < 1$. For which $\Omega$ does the clock in the picture have the speed $0$?
+++ A hint
When does $F(t) = t$ have a solution?
+++ Ours
By the law the speed is $0$ exactly if $F(t) = t$ for some $t$, so if $\Omega + \frac k{2\pi}\sin 2\pi t = 0$. This has a solution exactly for $|\Omega| \leq \frac k{2\pi}$. So it is a whole interval. If one turns the knob only a little, the clock stays in step. ($F$ is increasing, since its derivative $1 + k\cos 2\pi t$ is positive.)
:::

In this way one can think of the clocks of Huygens, and of cells of the heart that beat together. The step does not come from an exact coincidence. It is stable, because a small change of the speeds is swallowed by the mistakes.

Does the speed fit with doing one clock after the other? If one of them turns evenly, yes. In general we know only that it is nearly so.

:::try standstill
Find two strange clocks $F$ and $G$ that both have the average speed $0$, while doing first $G$ and then $F$ has the speed $1$.
+++ A hint
$F$ may leave $0$ where it is, and $G$ may leave $\frac12$ where it is. Let each of them push forward strongly everywhere else.
+++ Ours
Let $G$ leave $\frac12$ where it is, and so $-\frac12$ too, and let $G(-0.1) = 0.4$. Let $F$ leave $0$ and $1$ where they are, and let $F(0.4) = 0.9$. Between these points let both go along straight lines, and continue by $F(t + 1) = F(t) + 1$. Both are continuous and increasing. Both have a position that stays, so their speed is $0$.

But $F(G(-0.1)) = 0.9 = -0.1 + 1$. So by the law the speed of both together is $1$.
:::

So here the mistakes are not to be blamed on rounding. Two clocks of which each stands still on average run together. What is new here? For the first time the order matters: $F$ after $G$ is not $G$ after $F$.

# Words
@ Is there always something exact nearby?

Take two letters $a$ and $b$ and their opposites $a^{-1}$ and $b^{-1}$. A word is a row of these letters in which no letter stands next to its opposite. Two words are multiplied by writing them one after the other and taking out neighbours such as $aa^{-1}$, until there are none left. This group does not commute: $ab$ and $ba$ are different words.

Which maps $g$ from the words to the real numbers are additive, $g(uv) = g(u) + g(v)$? One can choose $g(a)$ and $g(b)$, and then all is settled: count how often $a$ occurs, where $a^{-1}$ counts as $-1$, and the same for $b$. Such a map does not notice in which order the letters come.

Robert Brooks counted something else in 1980. Let
$h(w)$ be the number of places in $w$ where $ab$ stands, minus the number of places where $b^{-1}a^{-1}$ stands.

:::piece words
:::

*Press letters to make two words. Places with $ab$ are marked in one colour, and places with $b^{-1}a^{-1}$ in the other.* How wrong can $h(u) + h(v)$ be?

:::try fork
Show that $h(u^{-1}) = -h(u)$, and that $|h(uv) - h(u) - h(v)| \leq 1$ for all words $u$ and $v$.
+++ A hint
Write $u = u'c$ and $v = c^{-1}v'$, where $c$ is the part that is taken out. Which pairs of neighbours are in $u$, in $v$ and in $uv = u'v'$?
+++ Another hint
At the place where $u'$, $c$ and $v'$ meet, three different letters lead away from one point.
+++ Ours
To read a word from behind with opposite letters turns $ab$ into $b^{-1}a^{-1}$ and the other way round. So $h(u^{-1}) = -h(u)$.

The pairs inside $u'$ and inside $v'$ are counted on both sides. Those inside $c$ and inside $c^{-1}$ cancel, by the first part. Three pairs of neighbours are left: the last letter of $u'$ with the first of $c$, the last of $c^{-1}$ with the first of $v'$, and the last of $u'$ with the first of $v'$. (If one of the three parts is empty, only one pair is left, or none.)

Let $p$ be the opposite of the last letter of $u'$, and let $q$ and $r$ be the first letters of $c$ and of $v'$. These three letters are different, because nothing more can be taken out. The three pairs are $p^{-1}q$, $q^{-1}r$ and $p^{-1}r$. A pair $s^{-1}t$ is counted in $h$ only if it is $ab$, so $s = a^{-1}$ and $t = b$, or if it is $b^{-1}a^{-1}$, so $s = b$ and $t = a^{-1}$. So it is counted only if the two letters are $a^{-1}$ and $b$. Among three different letters there is at most one such pair. So at most one of the three pairs counts, and it contributes $1$ or $-1$.
:::

So $h$ is nearly additive, as good as the best rounding. What is the exact map near it?

:::law Nothing nearby
There is no additive map $g$ from the words in $a$ and $b$ to the real numbers for which $h - g$ is bounded.
:::

*Proof.* In $a^n$ there is neither $ab$ nor $b^{-1}a^{-1}$, so $h(a^n) = 0$ for all $n$. If $h - g$ were bounded, then $n\,g(a) = g(a^n)$ would be bounded, so $g(a) = 0$. In the same way $g(b) = 0$. So $g$ would be $0$ everywhere, and $h$ would be bounded. But $h((ab)^n) = n$. ∎

All mistakes are at most $1$, and yet one cannot get rid of them, not even if one allows real numbers. In which step does the method of Hyers fail?

:::try where
Let $H(w) = \lim h(w^{2^k})/2^k$. Does this limit exist? Calculate $H(a)$, $H(b)$ and $H(ab)$.
+++ Ours
The limit exists for each $w$, for in this step one compares only $w$ with $ww$. And $|H(w) - h(w)| \leq 1$. But $H(a) = H(b) = 0$ and $H(ab) = 1$, so $H$ is not additive. The step that fails is the second one, where one needs that $(ab)^{2^k}$ is the same as $a^{2^k}b^{2^k}$.
:::

And asking everybody? In the whole numbers one can ask those from $1$ to $N$. If everybody moves on by one, the group of people asked is almost the same as before, and so the average does not change much. Among the words this is not so. Whichever finite set of words one asks, if it is moved by $a$ or by $b$, then a good part of it is replaced by others. So it is impossible to agree upon an average.

## What nearly adding is good for

For two elements $u, v$ of a group let $[u, v] = uvu^{-1}v^{-1}$. This is $1$ exactly if $u$ and $v$ commute. Every additive map to the real numbers gives $0$ on it. So with additive maps one learns nothing about products of such elements. With $h$ one does.

:::try cheaper
One would think that for $[a, b]^3$ one needs three such brackets. But test this:
$$[a, b]^3 = [\,aba^{-1},\ b^{-1}aba^{-2}\,]\;[\,b^{-1}ab,\ b^2\,] .$$
+++ A hint
Write capitals $A$ and $B$ for the opposite letters. The left side is $abABabABabAB$.
+++ Ours
With $u = abA$ and $v = BabAA$ we have $u^{-1} = aBA$ and $v^{-1} = aaBAb$. So
$$uvu^{-1}v^{-1} = abA \cdot BabAA \cdot aBA \cdot aaBAb = abABabAB \cdot aBAb ,$$
because in the middle $AA \cdot a$ becomes $A$, and $BA \cdot aa$ becomes $Ba$.

With $u = Bab$ and $v = bb$ we get $Bab \cdot bb \cdot BAb \cdot BB = BabbAB$.

Together: $abABabAB \cdot aBAb \cdot BabbAB$. Here $aBAb \cdot BabbAB$ becomes $aB \cdot bbAB$ and then $abAB$. So the product is $abABabABabAB$.
:::

So three can be had for the price of two! Can one perhaps get *all* powers of $[a, b]$ for a fixed price?

:::law No fixed price
If $[a, b]^n$ is a product of $k$ elements of the form $[u, v]$, then $k \geq \frac{n + 1}{4}$.
:::

:::try price
Prove it with the map $h$.
+++ A hint
How large can $h$ be on one element $[u, v]$? And on a product of $k$ of them?
+++ Ours
$uvu^{-1}v^{-1}$ is a product of four words, and $h(u) + h(v) + h(u^{-1}) + h(v^{-1}) = 0$. To put four words together one needs three steps, and in each one makes a mistake of at most $1$. So $|h([u, v])| \leq 3$. For a product of $k$ such elements there are $k - 1$ steps more. So $|h| \leq 3k + (k - 1) = 4k - 1$.

On the other hand $[a, b]^n = abAB\,abAB \cdots abAB$. Here $ab$ occurs $n$ times, and $BA$ never. So $h([a, b]^n) = n$. So $n \leq 4k - 1$.
:::

A mistake that is never larger than $1$ has shown us that something grows without bound. In fact one needs exactly $\lfloor n/2 \rfloor + 1$ elements $[u, v]$, as Marc Culler found in 1981. For $n = 3$ these are two.

:::answer 3
One last time. **What does a choice leave behind, if it does not fit with adding?**
:::

# Your turn
@ What is left, and whose fault is it?

Each of these needs something from what has been said, and a little more.

## Four problems

:::try asymmetry
Let $Q$ be commutative, and let $f$ be the table of errors of some choice, as in the equation $s(x)\,s(y) = f(x, y)\,s(xy)$, where elements of $A$ commute with everything. Show that no other choice changes the difference $f(x, y) - f(y, x)$. What does this difference say about $G$? Use it to show that for quaternions no choice of signs makes the units commute.
+++ Ours
Another choice adds $c(x) + c(y) - c(xy)$ to $f(x, y)$, and $c(y) + c(x) - c(yx)$ to $f(y, x)$. Since $xy = yx$ these are equal, and the difference stays.

We have $s(x)s(y) = f(x, y)\,s(xy)$ and $s(y)s(x) = f(y, x)\,s(xy)$. So the difference says by how much $s(x)$ and $s(y)$ fail to commute. It is $0$ for all $x, y$ exactly if $G$ is commutative.

To replace units $u_x$ by $\pm u_x$ is another choice. In Hamilton's table $f(10, 01) - f(01, 10) = 1$, and so this remains.
:::

:::try together
Let $F$ and $G$ be two strange clocks for which the order does not matter, $F(G(t)) = G(F(t))$ for all $t$. Show that now the speeds can be added: first $G$ and then $F$ has the speed $\varrho(F) + \varrho(G)$.
+++ Ours
Let $K$ be "first $G$, then $F$". Since the order does not matter, $K^n$ is first $G^n$ and then $F^n$. So
$$|K^n(0) - F^n(0) - G^n(0)| < 1 .$$
Divide by $n$ and let $n$ grow. So it is the same as with Hyers: if things commute, then what nearly adds has something exact nearby.
:::

:::try conjugate
Let $G$ be any group and $f: G \to \mathbb R$ nearly additive, $|f(xy) - f(x) - f(y)| \leq \delta$. Suppose in addition that $f(x^n) = n\,f(x)$ for all $x$ and all $n \geq 1$. Show that $f(yxy^{-1}) = f(x)$.
+++ A hint
What is $(yxy^{-1})^n$?
+++ Ours
$(yxy^{-1})^n = yx^ny^{-1}$. So
$$n\,f(yxy^{-1}) = f(yx^ny^{-1}),$$
and this differs from $f(y) + n\,f(x) + f(y^{-1})$ by at most $2\delta$. So $n\,|f(yxy^{-1}) - f(x)|$ stays below a bound that does not depend on $n$. So it is $0$.

So a map that nearly adds and behaves well on powers cannot tell apart two things that differ only by the point of view.
:::

:::try nearlymultiply
Now let $f$ be a map from a group $G$ to the real numbers that nearly *multiplies*:
$$|f(xy) - f(x)f(y)| \leq \delta \quad \text{for all } x, y .$$
Show that $f$ is bounded or multiplies exactly.
+++ A hint
If $f$ is not bounded, there are $x_1, x_2, \dots$ with $|f(x_k)| \to \infty$. Divide by $f(x_k)$.
+++ Ours
Let $f$ be unbounded, and $|f(x_k)| \to \infty$. From $|f(x_ky) - f(x_k)f(y)| \leq \delta$ one gets, for every $y$,
$$f(y) = \lim_{k \to \infty} \frac{f(x_ky)}{f(x_k)} .$$
Use this for $yz$. Here $f(x_kyz)$ differs from $f(x_ky)f(z)$ by at most $\delta$, and divided by $f(x_k)$ this vanishes in the limit. So
$$f(yz) = \lim_{k \to \infty} \frac{f(x_ky)\,f(z)}{f(x_k)} = f(y)f(z) .$$
This was found by John Baker, John Lawrence and Frank Zorzitto in 1979. Small mistakes in adding can hide. In multiplying they cannot, if the values become large.
:::

## Still open

**How much is left?** The quaternion units with their signs form a group with $8$ elements, made from a group with $4$ elements and a table of signs. Every group with $2^k$ elements arises in this way from one with $2^{k-1}$ elements. So one can ask how many groups with $2^k$ elements there are. For $1024$ elements the number is known since 2002, with a correction in 2022: $49\,487\,367\,289$. [For $2048$ elements](https://groupprops.subwiki.org/wiki/Groups_of_order_2048) nobody has counted them exactly. One knows that there are more than $1\,774\,274\,116\,992\,170$.

**The price of a word.** For a word $w$ in which each letter occurs as often as its opposite, let $c_n$ be the smallest number of elements $[u, v]$ whose product is $w^n$. Then $c_n/n$ has a limit, the long-term price for one $w$. For $w = [a, b]$ it is $\frac12$. Danny Calegari showed that it is always a fraction, and by a theorem of Andrew Duncan and James Howie it is never between $0$ and $\frac12$. But which fractions occur? Computers show gaps between $\frac12$ and $\frac34$, the first one from $\frac12$ to $\frac7{12}$, and [nobody has explained them](https://sites.utexas.edu/geometry-lab/2024/11/28/our-work/).

:::ours
It leaves behind a table: for each two things the difference between what one should get and what one gets. This table is not chosen freely. If brackets do not matter, it has to satisfy one equation, and if one chooses anew, it changes in a way that one can write down.

So one can ask what in it is our own fault. Where the date line lies is our choice, but that a day is lost on the way round is not. If there are only finitely many things and one can divide, then all of it was our fault, and the average of all opinions removes it. If the mistakes are bounded and the order does not matter, something exact stands nearby, and the mistakes are what is left when one rounds it.

But often there is nothing exact nearby. Then the table is not a mistake at all. It is a property of the thing itself, and sometimes the best that one knows about it. It distinguishes the quaternions from the numbers that commute. Among the words it shows that a price must grow. And the real numbers can be made of nothing else than rules with bounded mistakes.
:::

:::found
- Why Pigafetta lost a day, and why nobody can choose the calendars so that this does not happen
- A bell that rings every $49$ hours, found by trying and then by asking everybody
- The equation that every table of errors satisfies if brackets do not matter
- Signs for four units and for eight, and what one must give up for the eight
- Near every nearly additive rule on a commutative group there is exactly one additive rule
- The real numbers as rules between whole numbers
- The average speed of a clock that runs unevenly, and why such clocks fall into step
- A count on words that is wrong by at most one and cannot be repaired
:::
