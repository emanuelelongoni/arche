title: Red numbers, blue numbers
question: What shape do the prime ideals of a ring make?
design: spectrum
needs: prime factors, fractions, polynomials and rational functions in one variable, rings and ideals; the reading dev.ring.points.first.what-is-a-value helps
colour: #3b3bb3
form: chapters

# Red numbers, blue numbers
@ In how many ways can one colour the whole numbers?

Colour every whole number red or blue, also the negative ones. Three rules have to be obeyed.

- The number $0$ is red, and $1$ is blue.
- The sum and the difference of two red numbers are red.
- A product is red if one of its factors is red, and only then.

Is there any such colouring? One is found quickly: $0$ is red, and everything else is blue. And then? If one paints $6$ red, the third rule speaks up at once. For $6 = 2 \cdot 3$, so one of the two factors has to be red.

:::piece colour
:::

*Tap the numbers that should be red, until nothing is wrong any more. How many ways do you find?*

:::try all
Find all colourings that obey the rules.
+++ A hint
Suppose that there is a red number other than $0$. What can you say about the smallest positive one?
+++ Another hint
Divide with remainder.
+++ Ours
If some number other than $0$ is red, then so is a positive one, since with $a$ also $0 - a$ is red. Let $p$ be the smallest positive red number. It is not $1$. If $p = ab$ with smaller positive $a$ and $b$, then one of these would be red, and $p$ would not be the smallest. So $p$ is a prime number.

All multiples of $p$ are red. And if $n$ is red, let $r$ be its remainder on division by $p$. Then $r = n - qp$ is red too. Since $r$ is smaller than $p$, it is $0$. So exactly the multiples of $p$ are red.

Conversely, for every prime $p$ this colouring obeys the rules. That a product of two numbers is a multiple of $p$ only if one of them is, is just what distinguishes primes.
:::

:::law The colourings of the whole numbers
There is one colouring in which only $0$ is red. Besides that there is exactly one for every prime number $p$: red are the multiples of $p$.
:::

The rules do not mention prime numbers. Still the prime numbers came out, each of them once, and one more colouring that one might call the quiet one.

These rules can be used wherever one can add and multiply, so in every ring in which $ab = ba$. The set of red elements is called a **prime ideal**. We shall go on speaking of colourings. You can think of a colouring as a place. The elements of the ring are functions, and red means: *zero here*. That a product is zero only if a factor is, and that the sum of two zeros is zero, is how values behave at a place.

:::read R:dev.ring.points.first.what-is-a-value | What is the value of a ring element at a point?
:::

:::try field
How many colourings are there for the fractions? And for the clock with $12$ hours?
+++ A hint
If $a$ has an inverse, $a \cdot \frac1a = 1$ is blue.
+++ Ours
A number with an inverse is blue, for if it were red, $1$ would be too. Every fraction other than $0$ has an inverse. So there is only the quiet colouring.

On the clock with $12$ hours, $12 = 0$ is red, and $12 = 2 \cdot 2 \cdot 3$. So $2$ or $3$ is red. Not both, since $3 - 2 = 1$. If $2$ is red, all even numbers are, and no odd one, since otherwise $1$ would be red. If $3$ is red, it is the multiples of $3$. Both obey the rules. So there are two. The quiet colouring does not count here: if only $0$ were red, then $3 \cdot 4 = 0$ would be a red product of two blue numbers.
:::

# One inside the other
@ How can one draw all colourings at once?

Two colourings of the same ring can be related. If everything that is red in the first is red in the second too, let us say that the first lies **below** the second. Draw a dot for each colouring, and a line upwards from the lower one to the higher one.

For the whole numbers the quiet colouring lies below all others. And of the others none lies below another one: the multiples of $3$ are not all multiples of $5$. So one gets a single dot below, and above it a dot for each prime number. *This is the shape of the whole numbers.*

What other shapes are there? One can change the shape by allowing denominators. If one allows a number as a denominator, it becomes blue for ever.

:::try odd
Take only the fractions with an odd denominator, such as $\frac47$ or $5$ or $-\frac{2}{15}$. Which colourings are there? Draw the shape.
+++ Ours
The sum and the product of two such fractions are again such fractions. Every odd number now has an inverse. So every prime number except $2$ is blue.

A fraction $\frac ab$ with an odd $b$ is red exactly if $a$ is, as $\frac1b$ has an inverse. So the colouring is known if one knows it for whole numbers, and there only the quiet one and the one with $2$ are possible. Both occur. The quiet one lies below. The shape consists of two dots with a line.
:::

So there are two shapes with two dots: with a line, as just now, and without a line, as for the clock with $12$ hours. There are no others, for two different colourings cannot lie below each other in both directions.

With three dots there are five. All of them obey the one thing that is clear: if $P$ lies below $Q$ and $Q$ below $R$, then $P$ lies below $R$.

:::piece shapes
:::

*Go through the five shapes, and tap the dots. For the last one the ring is still missing.*

:::try fork
Show that the fractions whose denominators are divisible neither by $2$ nor by $3$ have the shape of a fork: one dot below, two above.
+++ Ours
As before, the colouring is known if one knows it for whole numbers. All primes except $2$ and $3$ have an inverse and are blue. So there remain the quiet colouring, the multiples of $2$ and the multiples of $3$. The first lies below the other two, and of these neither lies below the other.
:::

To put two shapes side by side is easy too. Take all pairs $(a, b)$ with $a$ from one ring and $b$ from another, and calculate with each half by itself.

:::try pairs
Show: in every colouring of the pairs exactly one of $(1, 0)$ and $(0, 1)$ is red. What does the shape look like?
+++ A hint
What is $(1, 0) \cdot (0, 1)$, and what is $(1, 0) + (0, 1)$?
+++ Ours
The product is $(0, 0)$, so one of them is red. The sum is $(1, 1)$, the one of this ring, and so not both are.

Let $(0, 1)$ be red. Then all $(0, b) = (0, b) \cdot (0, 1)$ are red. So whether $(a, b)$ is red depends only on $a$, and this gives a colouring of the first ring. In the other case one gets a colouring of the second. So the shape is the shape of the first ring beside the shape of the second, without any line between them.
:::

The fourth shape, the roof, has two dots below and one above. There two rings are not put side by side but *fastened together*.

:::try roof
Take pairs $(a, b)$ of fractions with odd denominators, but only those in which both are even or both are odd. (An even fraction is one with an even numerator.) Find the three colourings.
+++ A hint
What are $(2, 0) \cdot (0, 2)$ and $(2, 0)$ and $(1, 0)$?
+++ Ours
The pair $(1, 0)$ is not allowed. But $(2, 0)$ and $(0, 2)$ are, and their product is $(0, 0)$. So one of them is red, or both are.

*Only $(0, 2)$ is red.* Then every $(0, b)$ is red, since $(0, b) \cdot (2, 0) = (0, 0)$ and $(2, 0)$ is blue. Suppose that a pair $(a, b)$ with $a \ne 0$ is red too. Then $(a, b)(2, 0) = (2a, 0)$ is red. Here $2a = 2^mu$ with $m \ge 1$, where $u$ is an odd number divided by an odd one. So $(u, u)$ has an inverse in the ring, and $(2^m, 0) = (2, 0)^m$ is red. Then $(2, 0)$ would be red. So red are exactly the pairs with $a = 0$.

*Only $(2, 0)$ is red.* In the same way red are exactly the pairs with $b = 0$.

*Both are red.* Then $(2, 2)$ is red, and all pairs of even numbers, as $(a, b) = (2, 0)(\frac a2, \frac a2) + (0, 2)(\frac b2, \frac b2)$. A pair of two odd numbers has an inverse, and is blue.

The first two lie below the third, and neither below the other.
:::

:::answer 0
**What shape do the prime ideals of a ring make?** You know four shapes with three dots. What do you guess: is there a ring for every shape that one can draw with finitely many dots?
:::

# Lines and stations
@ Can one build a ring for a given drawing?

Think of the map of a railway. There are lines and there are stations. At a station several lines may meet. Each line is a dot below, each station a dot above, and a line goes from the one to the other if the train stops there. The roof was a station with two lines, the fork a line with two stations.

Now a ring for the whole map. We number the stations $1, 2, 3, \dots$ To each line belongs a variable $x$. An element of the ring gives to each line a rational function of $x$, that is a quotient of two polynomials with fractions as coefficients. There are two conditions. *If the line stops at station $s$, its function has a value for $x = s$*, so the denominator is not zero there. *And all lines that stop at $s$ have the same value there.*

:::piece network
:::

*Tap the links between lines (below) and stations (above), to open and close them. Under each line you see the function that one element of the ring has there. The values at the stations agree.*

:::law Lines and stations
Let finitely many lines and stations be given, at least one line, and let every station have at least one line. In the ring of this map there is exactly one colouring for each line, in which those elements are red whose function on this line is $0$, and exactly one for each station, in which those elements are red that have the value $0$ there. A line lies below the stations at which it stops. There are no other relations.
:::

To prove it one needs only one fact about functions: on each line one can prescribe the values at all its stations, and there is a polynomial that has them.

:::try values
Show from this: if one prescribes a value for every station, there is an element of the ring that has these values. And if one prescribes a function for one line, with values at its stations, there is an element of the ring that has this function there.
+++ Ours
*First.* For each line choose a polynomial that has the prescribed values at its stations. By construction all lines that meet in a station have the same value there. So these polynomials together are an element of the ring.

*Second.* The given function has values at the stations of its line. At the other stations prescribe anything, say $0$. For every other line take a polynomial with these values.
:::

:::try prove
Prove the law. For a line $m$ let $a_m$ be the element that is $0$ on all other lines, and on $m$ is the product of all $x - s$, for the stations $s$ of the line. (Without stations it is $1$.)
+++ A hint
What is the product $a_ma_n$ for different lines?
+++ Another hint
If all $a_m$ are red, show that everything that vanishes at all stations is red.
+++ Ours
The element $a_m$ has the value $0$ at all stations, also seen from the other lines. So it belongs to the ring. Let a colouring be given.

*First case: some $a_m$ is blue.* If $f$ is zero on the line $m$, then $f a_m = 0$. So $f$ is red. Is anything else red? Let $g$ be red and not zero on $m$. There write $g = u \cdot h$, where $h$ is a product of factors $x - s$ with stations $s$ of the line, and $u$ has a value other than $0$ at all of them. Choose a polynomial $h'$ such that $hh'$ is a power of the product of all $x - s$. Let $b$ be $\frac{a_mh'}u$ on the line $m$, and $0$ on all others. It belongs to the ring, because it has the value $0$ at all stations. And $gb$ is a power of $a_m$. So $a_m$ would be red. Hence exactly the elements are red that vanish on $m$.

*Second case: all $a_m$ are red.* Let $f$ have the value $0$ at all stations. Then on each line $m$ it is $a_m$ times a function $g_m$ that has values at the stations. Extend $g_m$ to an element $G_m$ of the ring. Then $f = \sum a_mG_m$ is red. So the colour of an element depends only on its values at the stations, and all lists of values occur. Let $e_s$ be an element that is $1$ at $s$ and $0$ at the other stations. The products $e_se_t$ are red, and so is $1 - \sum e_s$. So not all $e_s$ are red, and exactly one is blue, say $e_s$. An element with the value $0$ at $s$ is red, because multiplied by $e_s$ it vanishes at all stations. And if an element has a value $c \ne 0$ at $s$, then subtracting the constant $c$ leaves something red, so it is blue.

Conversely all these colourings obey the rules, since they say "zero on a line" and "zero at a station", and a product of two rational functions is $0$ only if one of them is. If $m$ stops at $s$, then what is $0$ on $m$ has the value $0$ at $s$. If not, there is an element that is $0$ on $m$ and $1$ at $s$. An element can be $0$ on one line and not on another, and $0$ at a station without vanishing on a line. So there are no other relations.
:::

So every drawing with two floors can be built. The map is arbitrary. Lines may cross as they like, and there may be parts that have nothing to do with each other.

:::try together
When is the ring of a map in one piece, and when does it [come apart as a product](A:ring.split.product) of two rings that are not zero?
+++ A hint
Look for elements with $e \cdot e = e$.
+++ Ours
Let $e^2 = e$. On each line $e$ is a rational function with $e(e - 1) = 0$, so it is the constant $0$ or the constant $1$. Lines that meet have the same constant. So $e$ has the same value on all lines that one can reach from each other by changing trains. If the whole map hangs together, only $0$ and $1$ are left, and the ring is in one piece. If not, let $e$ be $1$ on one connected part and $0$ on the rest. Then the ring comes apart.
:::

The drawing knows whether one can travel from everywhere to everywhere. And the ring knows it too, without having seen the drawing.

# Never only a few between
@ What happens on the third floor?

With two floors all is possible. Now three. The smallest example is the tower: three colourings, each below the next, and nothing else. We have no ring for it yet.

Let us first look where three floors occur by themselves. In the ring of the polynomials in $x$ and $y$ the quiet colouring is below. In a second one the multiples of $y$ are red, the polynomials that vanish on the axis $y = 0$. In a third one the polynomials with the value $0$ at $(0, 0)$ are red. Is the second the only one between the first and the third?

:::try curves
Find infinitely many colourings between the quiet one and the one that belongs to the point $(0, 0)$.
+++ Ours
Take any line through the point, $y = cx$, and colour the polynomials red that vanish on it. They vanish at $(0, 0)$ too. If a product vanishes on the line, then $f(t, ct)g(t, ct)$ is the zero polynomial in $t$, so one of the factors is. There are as many such lines as numbers $c$.
:::

So between the floors there is a crowd. Is that always so? Nearly. It depends on a property of the ring. Most rings that one meets have it: *every ideal is generated by finitely many elements*, or in other words, among any conditions of the kind "this shall be zero" finitely many say everything. Such rings are called Noetherian.

:::law Never only a few
Let $R$ be a commutative ring in which every ideal is generated by finitely many elements. If a colouring $P$ lies below $Q$ and $Q$ below $M$, all three different, then there are infinitely many colourings between $P$ and $M$.
:::

The proof has two ingredients. One is [a theorem of Wolfgang Krull](A:ring.dimension.height). Let $a$ be an element of such a ring, and let $M$ be a colouring in which $a$ is red, such that $a$ is blue in every colouring below $M$. Then there are never two different ones, one below the other, below $M$. In short: *one equation goes down by one floor at most.* The other one is small, and we do it here.

:::try avoid
Let $Q_1, \dots, Q_n$ be colourings, and $M$ another one that does not lie below any of them. Show that there is an element that is red in $M$ and blue in all $Q_i$.
+++ A hint
Suppose that it is wrong, and take as few $Q_i$ as possible.
+++ Another hint
Then for each $i$ there is an element that is red in $M$, red in $Q_i$ and blue in all the others.
+++ Ours
Suppose that every element that is red in $M$ is red in one of the $Q_i$, and that $n$ is as small as possible. Then $n \ge 2$, because for $n = 1$ the colouring $M$ would lie below $Q_1$. Without $Q_i$ the statement is wrong. So for each $i$ there is an $a_i$ that is red in $M$ and blue in all $Q_j$ with $j \ne i$. It must be red in $Q_i$.

Now take $b = a_1 + a_2a_3 \cdots a_n$. It is red in $M$. In $Q_1$ the first summand is red and the second blue, as a product of blue elements. So $b$ is blue. In $Q_j$ with $j \ge 2$ the first is blue and the second red. So $b$ is blue again. Hence $b$ is blue everywhere, against our assumption.
:::

:::try crowd
Now prove the law.
+++ A hint
Suppose that there are only finitely many between $P$ and $M$. Choose an element that is red in $M$ and blue in all of them, and in $P$.
+++ Ours
Suppose that only $Q_1, \dots, Q_n$ lie between, with $Q$ among them. $M$ lies below none of them and not below $P$. So there is an $a$ that is red in $M$ and blue in $P$ and in all $Q_i$.

Now treat all elements that are red in $P$ as $0$. The colourings of the new ring are those colourings of $R$ above which $P$ lies, and its ideals are still generated by finitely many elements. In it $a$ is red in $M$, and blue in all colourings below $M$, for these are just $P$ and the $Q_i$. By Krull's theorem there are then no two different ones, one below the other, below $M$. But $P$ and $Q$ are two.
:::

So in such a ring a shape with finitely many dots can have only two floors. And the maps of lines and stations have all shapes with two floors. That fits almost too well. Does the ring of a map have the property?

:::try ends
Show that in the ring $R$ of a map every ideal $I$ is generated by finitely many elements. Let $A$ be the larger ring in which the functions need not agree at the stations. You may use that in $A$ every ideal is generated by finitely many elements, in fact by one.
+++ A hint
Let $J$ be the set of all elements of $A$ with the value $0$ at all stations, seen from every line. It lies in $R$ and is an ideal in both rings.
+++ Another hint
Look at $JI$, the sums of products of an element of $J$ and one of $I$. Show that it is an ideal of $A$ too. How much larger is $I$?
+++ Ours
Every element of $A$ is a sum of elements $r_me_m$, where $r_m$ lies in $R$ and $e_m$ is $1$ on the line $m$ and $0$ on the others. This is so because every function on $m$ can be extended to an element of $R$. So what is generated by finitely many elements over $A$ is also generated by finitely many over $R$: one multiplies them by all $e_m$.

$JI$ is an ideal of $A$: for $a$ in $A$, $j$ in $J$ and $i$ in $I$ we have $a(ji) = (aj)i$, and $aj$ lies in $J$. So $JI$ is generated by finitely many elements over $A$, and hence over $R$.

Let $I'$ be the ideal of $A$ that is generated by $I$. Then $JI' = JI$, since $J$ is an ideal of $A$. If one treats the elements of $JI'$ as zero, $I'$ becomes a vector space over the fractions of finite dimension: it has finitely many generators over $A$, and modulo $J$ only the values at the stations count, seen from each line. $I$ lies between $JI$ and $I'$. So finitely many elements of $I$, together with $JI$, generate $I$.
:::

:::law Exactly two floors
A shape with finitely many dots belongs to a commutative ring in which every ideal is generated by finitely many elements if and only if it has no three dots one above the other.
:::

Irving Kaplansky had asked which shapes belong to such rings. It is remarkable how late the answer for finite shapes was written down: Xin Li did it in [a preprint of October 2026](https://arxiv.org/abs/2610.33675), and the curves through prescribed points that are used there are cousins of our railway.

And the tower? It needs a ring of another kind, one in which something can be halved without end.

:::try tower
Take the rational functions $f$ with fractions as coefficients that have a value at $0$, and whose value $f(0)$ has an odd denominator. Show that this ring has exactly three colourings, one above the other.
+++ A hint
$x$ is a multiple of $2$, for $\frac x2$ belongs to the ring. So is $\frac x4$, and so on.
+++ Another hint
Distinguish whether $2$ is red or blue.
+++ Ours
An element $f$ has an inverse in the ring exactly if $f(0)$ is an odd number divided by an odd one. If $f(0)$ is even or $0$, then $\frac f2$ belongs to the ring, and $f = 2 \cdot \frac f2$.

*If $2$ is red*, all $f$ with $f(0)$ even are red, and all others have an inverse. This is one colouring.

*If $2$ is blue*, every $f$ with $f(0) \ne 0$ is blue, since it is a power of $2$ times something with an inverse. Either only $0$ is red, or there is a red $f \ne 0$, and then $f(0) = 0$. Let $h$ be any element with $h(0) = 0$. For large $i$ the function $\frac{h^i}f$ has the value $0$ at $0$. So it belongs to the ring, and $h^i = f \cdot \frac{h^i}f$ is red. Hence $h$ is red. So red are exactly the $h$ with $h(0) = 0$.

These three obey the rules: "is $0$", "has the value $0$ at $0$", "has an even value at $0$".
:::

In this ring $x$ is like something infinitely small. It is divisible by $2$ as often as one likes, and is not $0$. The ideal of all $h$ with $h(0) = 0$ contains $x, \frac x2, \frac x4, \dots$ and is not generated by finitely many of its elements. So there is no contradiction to the law.

In general, without any condition on the ring, *every* shape with finitely many dots belongs to some commutative ring. This follows from a theorem of Melvin Hochster [of 1969](https://doi.org/10.1090/S0002-9947-1969-0251026-X), which describes the shapes of all rings, also the infinite ones.

:::answer 1
**What shape do the prime ideals of a ring make?** Three floors are harder than two. Say in your own words why "only one between" is so rare.
:::

# Counting floors without colours
@ Can one count the floors without looking at a single colouring?

The plane has more floors than the line: point, curve, everything. The number of floors above the lowest one is called the **dimension** of the ring. For polynomials in two variables it should be $2$. But how would one prove that there is no tower with four colourings? One does not know all colourings.

There is a way to see the floors in the calculating itself. Let us begin with a puzzle about whole numbers. Somebody names two positive numbers $x$ and $y$. You have to find whole numbers $m \ge 0$ and $b$ such that
$$y^m(1 + by) \quad\text{is a multiple of } x.$$

:::piece collapse
:::

*Find $m$ and $b$ for each pair.*

:::try always
Show that it is always possible.
+++ A hint
Take away from $x$ everything that it has in common with powers of $y$.
+++ Ours
Write $x = uv$, where all prime factors of $u$ divide $y$, and no prime factor of $v$ does. Then $u$ divides $y^m$ for large $m$. And $y$ and $v$ have no common divisor. So on the clock with $v$ hours $y$ has an inverse, and there is a $b$ with $by = -1$ there. So $v$ divides $1 + by$.
:::

So for any two whole numbers $x$ and $y$ there are $m$, $n$, $a$, $b$ with
$$x^n\bigl(y^m(1 + by) + ax\bigr) = 0.$$
For $x \ne 0$ one takes $n = 0$ and the right $a$, for $x = 0$ one takes $n = 1$. We say that $x, y$ **collapse**. In general let $x_0, x_1, \dots, x_k$ be elements of a commutative ring. They collapse if there are elements $a_0, \dots, a_k$ and exponents $n_0, \dots, n_k \ge 0$ with
$$x_0^{n_0}\bigl(x_1^{n_1}\bigl(\cdots(x_k^{n_k}(1 + a_kx_k) + \cdots) + a_1x_1\bigr) + a_0x_0\bigr) = 0.$$

:::law Floors and equations
Let $R$ be a commutative ring and $k \ge 0$. There are no $k + 2$ colourings $P_0, P_1, \dots, P_{k + 1}$, each below the next and all different, if and only if any $k + 1$ elements $x_0, \dots, x_k$ of $R$ collapse.
:::

Thierry Coquand and Henri Lombardi found [such a description](https://doi.org/10.1080/00029890.2005.11920258). The right side does not mention any colouring. It speaks of elements and equations only.

:::try climb
Show one half: if there is a tower $P_0, \dots, P_{k + 1}$, then there are elements that do not collapse.
+++ A hint
Choose $x_i$ blue in $P_i$ and red in $P_{i + 1}$.
+++ Ours
Choose the $x_i$ as in the hint. Suppose that they collapse. In $P_0$ the whole product is red, as it is $0$, and $x_0$ is blue. So the bracket $x_1^{n_1}(\cdots) + a_0x_0$ is red in $P_0$. Then it is red in $P_1$ too. There $x_0$ is red, so $x_1^{n_1}(\cdots)$ is red. And $x_1$ is blue there. So we can go on, one floor higher each time. At last $1 + a_kx_k$ is red in $P_k$, so also in $P_{k + 1}$. There $x_k$ is red, hence $1$ is red. That is impossible.
:::

:::try build
The other half: if $x_0, \dots, x_k$ do not collapse, there is a tower. You may use [that one can find a colouring](A:ring.spec.separation) in which a given ideal is red and a given set $S$ is blue, provided that the two have nothing in common, that $1$ lies in $S$ and that products of elements of $S$ lie in $S$.
+++ A hint
Let $S_k$ be the set of all $x_k^n(1 + ax_k)$, and $S_i$ the set of all $x_i^n(s + ax_i)$ with $s$ in $S_{i + 1}$.
+++ Ours
Products of elements of $S_i$ lie in $S_i$. For $x^n(s + ax) \cdot x^m(t + bx) = x^{n + m}(st + cx)$ with $c = at + bs + abx$, and $st$ lies in $S_{i + 1}$. And $1$ lies in each of them. That the $x_i$ do not collapse means that $0$ is not in $S_0$.

So there is a colouring $P_0$ in which $S_0$ is blue. In it $x_0$ is blue, as $x_0 = x_0^1(1 + 0)$ lies in $S_0$. Now look at the ideal of all $p + ax_0$ with $p$ red in $P_0$. It contains no element $s$ of $S_1$. For if $s = p + ax_0$, then $s - ax_0$ would be red in $P_0$, but it lies in $S_0$. So there is a colouring $P_1$ in which all this is red, and $S_1$ is blue. It lies above $P_0$ and is different, since $x_0$ is red in it.

We go on up to $P_k$, in which $S_k$ is blue. So $x_k$ is blue there, and no $1 + ax_k$ is red. So the ideal of all $p + ax_k$ with $p$ red in $P_k$ does not contain $1$. Hence there is a colouring $P_{k + 1}$ in which it is red.
:::

Now to polynomials. For two polynomials in one variable, such as $f = t^2$ and $g = t^3 + t$, there is always an equation between them, a polynomial $F(u, v)$, not zero, with $F(f, g) = 0$. And for three polynomials in two variables too. They cannot be independent of each other, since there is not enough room.

:::try room
Let $f_0, \dots, f_k$ be $k + 1$ polynomials in $k$ variables over a field. Show that there is a polynomial $F \ne 0$ in $k + 1$ variables with $F(f_0, \dots, f_k) = 0$.
+++ A hint
How many monomials $f_0^{e_0} \cdots f_k^{e_k}$ are there with exponents up to $N$? In how large a space do they lie?
+++ Ours
Let all $f_i$ have degree at most $d$, with $d \ge 1$. There are $(N + 1)^{k + 1}$ products $f_0^{e_0} \cdots f_k^{e_k}$ with all exponents at most $N$. They have degree at most $D = (k + 1)dN$. The polynomials in $k$ variables with degree at most $D$ form a space of dimension at most $(D + 1)^k$. This is at most $C(N + 1)^k$ with a number $C$ that does not depend on $N$. If $N + 1 > C$, there are more products than dimensions. So there is a relation between them with coefficients that are not all $0$, and this is $F$.
:::

:::try lowest
Conclude that $k + 1$ polynomials in $k$ variables over a field always collapse. So the ring of these polynomials has the dimension $k$.
+++ A hint
Order the terms of $F$ like words in a dictionary: first come those with the smallest exponent of the first variable, among these the ones with the smallest exponent of the second, and so on. Look at the first word.
+++ Another hint
Every other term either contains $f_0$ more often, or contains it equally often and $f_1$ more often, and so on.
+++ Ours
Let $f_0^{n_0}f_1^{n_1} \cdots f_k^{n_k}$ be the first term in this order with a coefficient other than $0$. We may make the coefficient $1$. Each other term is a multiple of $f_0^{n_0 + 1}$, or of $f_0^{n_0}f_1^{n_1 + 1}$, or ..., or of $f_0^{n_0} \cdots f_{k - 1}^{n_{k - 1}}f_k^{n_k + 1}$. Collect them in this way and factor out. Then the equation $F(f_0, \dots, f_k) = 0$ becomes
$$f_0^{n_0}\bigl(f_1^{n_1}\bigl(\cdots(f_k^{n_k}(1 + a_kf_k) + \cdots) + a_1f_1\bigr) + a_0f_0\bigr) = 0.$$
This is a collapse. So there is no tower with $k + 2$ colourings. And there is one with $k + 1$: in $P_i$ those polynomials are red that become $0$ if one puts $x_1 = \dots = x_i = 0$.
:::

That a plane has two dimensions thus follows from counting monomials. Nobody had to know which curves there are.

# A colouring that nobody made
@ Do all colourings come from something that one can see?

So far we have looked only at what lies below what. That is not all there is to the shape. Consider endless sequences of fractions, $(f_1, f_2, f_3, \dots)$, but only those that are constant from some place on. Add and multiply them place by place.

Some colourings are clear: for each $n$ one can call a sequence red if $f_n = 0$. None of them lies below another one. So is this a row of lonely dots?

:::piece tail
:::

*Tap the places. The last circle on the right is the value that the sequence has from some place on.*

:::try ghost
There is one more colouring. Find it, and show that then you have them all.
+++ A hint
Let $e_n$ be the sequence with a $1$ at the place $n$ and $0$ everywhere else. What is $e_ne_m$?
+++ Ours
Call a sequence red if it is $0$ from some place on. This obeys the rules, because the value that a sequence has in the end is added and multiplied like a number.

Let any colouring be given. If some $e_n$ is blue, then every $f$ with $f_n = 0$ is red, since $f e_n = 0$. If $f_n \ne 0$, then $f - f_n$ (one subtracts the constant) is red, and the constant has an inverse, so $f$ is blue. So it is the colouring for the place $n$. If all $e_n$ are red, every sequence that is $0$ in the end is a finite sum of multiples of them, so it is red. And if $f$ has the value $c \ne 0$ in the end, $f - c$ is red and $f$ is blue. So it is the new one.
:::

One has not put this place there. It lies at the end of the row, where there is none. The colouring "at the end" is not below or above any other. But it is not lonely: *a sequence that is red at the end is red at all but finitely many places.* And a sequence that is red at infinitely many places is red at the end. So the dots of the row come closer and closer to the last one. That is a nearness which the lines between the dots do not show.

:::law The place at the end
In the ring of the sequences of fractions that are constant from some place on, the colourings are exactly those of the places $1, 2, 3, \dots$ and the one of the end. An element that is red at infinitely many places is red at the end. But for each single place there is an element that is red there and blue at all others and at the end.
:::

:::read R:dev.ring.points.functions.a-space-from-its-ring | Can a space be found again in its ring of functions?
:::

What happens if one allows *all* sequences, also those that never settle? Then something uncanny happens. Let the sequences consist of zeros and ones only, and calculate on the clock with two hours. So each sequence is a yes-no question to the places.

:::try large
Let a colouring of all sequences of $0$ and $1$ be given. Call a set of places *large* if the sequence that is $1$ on it and $0$ elsewhere is blue. Translate the rules into rules for large sets.
+++ A hint
What are the product of two sequences and the sequence $1 - f$?
+++ Ours
The product of two sequences is $1$ where both are. So *the intersection of two large sets is large*, and if the intersection is large, both are.

Since $f(1 - f) = 0$ one of $f$ and $1 - f$ is red. Since their sum is $1$, not both are. So *of a set and its complement exactly one is large*. The empty set is not large.

So a colouring is a decision about all sets, as in an election in which there is always a clear result.
:::

For each place there is such a decision: a set is large if it contains this place. But there must be others. For the sequences that are $1$ at only finitely many places are an ideal that does not contain $1$. So [there is a colouring](A:ring.spec.separation) in which they are all red. In it no single place counts for anything, and each finite set is small. Still it must decide whether the even numbers or the odd ones are large. Nobody has ever described such a decision completely. That it exists follows from a principle that says nothing about how to find it.

:::try many
Show that there are even infinitely many colourings of this kind.
+++ A hint
Divide the places into infinitely many infinite sets.
+++ Ours
Divide the places into infinite sets $M_1, M_2, \dots$, for instance so that $M_i$ contains the numbers that are divisible by $2^{i - 1}$ and not by $2^i$. For a fixed $i$ take the ideal of all sequences that are $1$ on $M_i$ at only finitely many places. It does not contain the constant $1$. So there is a colouring in which it is red. In it the sequence that is $1$ outside $M_i$ and $0$ on $M_i$ is red, so $M_i$ is large. Two sets that have nothing in common cannot both be large. So the colourings for different $i$ are different, and in each of them finite sets are small.
:::

So a shape can contain dots that are certain to be there, and that no one can point to.

:::answer 2
**What shape do the prime ideals of a ring make?** So far the shape was a drawing with dots and lines. What would you add now?
:::

# The same shape
@ How much of the ring can be read off the shape?

The whole numbers have the shape: one dot below, and above it an endless row. Now take the polynomials over the clock with two hours, such as $x^3 + x + 1$. There are no numbers here other than $0$ and $1$.

:::try twins
Which shape does this ring have? Compare it with the whole numbers.
+++ A hint
Division with remainder works here too, with the degree instead of the size.
+++ Ours
As with the numbers: either only $0$ is red, or there is a red polynomial of smallest degree, and it cannot be a product of two of smaller degree. Then exactly its multiples are red. So there is one colouring below, and above it one for each irreducible polynomial.

There are infinitely many of these. For let $q_1, \dots, q_r$ be some of them, with $x$ among them. Then $q_1 \cdots q_r + 1$ is not constant, so it has an irreducible factor, and that is none of the $q_i$. And there are only finitely many polynomials of each degree, so one can put them all in a row, like the prime numbers.

So both shapes have one dot below and a countable row above. They are the same.
:::

In one of the rings $1 + 1 = 0$, and in the other one can count for ever. The shape does not see this. It also does not see which primes are large and which are small, since one can exchange any two dots in the upper row.

:::try forget
Find two more changes of a ring that do not change its shape at all.
+++ A hint
Which colouring does a field have? And what about an element whose square is $0$?
+++ Ours
*Another field.* Every field has only the quiet colouring, whether it has two elements or as many as the line has points.

*Elements that are zero in the end.* If $a \cdot a = 0$, then $a$ is red in every colouring. So if one treats all elements with a power equal to $0$ as zero, no colouring is lost. The clocks with $2$, $4$, $8$ and $16$ hours all have a single dot. (A new one does not arise either, for a colouring of the smaller ring gives one of the larger.)
:::

So the shape is a rough picture. But with more floors it gets sharper. Compare the polynomials in $x$ and $y$ with coefficients on the clock with two hours, and those with fractions as coefficients. Both have a dot below, an endless row of curves, and above that an endless row of points. Each curve has infinitely many points, and two different curves have only finitely many in common. Are these shapes the same?

They are not. Roger Wiegand proved [that the first one is the same as the shape of the polynomials in one variable with whole coefficients](https://arxiv.org/abs/2102.03492), and that the one with fractions is different from both. The difference lies in a question about curves. Given a curve and a point on it, is there always a second curve that meets the first in this point and nowhere else? On the clock with two hours there is. With fractions sometimes there is none. So the shape knows something about how curves can meet, and through that something about numbers.

:::try alone
An easy case: let the first curve be the line $y = 0$, and $(c, 0)$ a point on it. Find a second curve that meets it only there. Then do the same for the circle $x^2 + y^2 = 1$ and the point $(1, 0)$.
+++ Ours
For the line take $x = c$.

For the circle take the tangent $x = 1$. On it $1 + y^2 = 1$, so $y^2 = 0$ and $y = 0$. It meets the circle only in $(1, 0)$.
:::

For curves of degree three the matter becomes serious. There a tangent usually meets the curve in one more point, and what happens depends on whether a certain walk on the curve returns to its beginning.

# Your turn
@ Four problems and two open questions

:::try clocks
**Lonely dots.** Show that the clock with $n$ hours, $n \ge 2$, has one colouring for each prime number that divides $n$, and that none lies below another. Which shapes do *all* finite commutative rings have?
+++ A hint
In a finite ring, look at the powers of a blue element $a$: two of them are equal.
+++ Ours
In a colouring of the clock $n = 0$ is red. So one of the prime factors $p$ of $n$ is red, and all its multiples. If another number were red that is no multiple of $p$, then $1$ would be red too, as a sum of multiples of the two. So red are exactly the multiples of $p$. Conversely this colouring obeys the rules, for each prime $p$ that divides $n$. Since a multiple of $p$ need not be a multiple of $q$, none lies below another.

Now let $R$ be any finite commutative ring, and $a$ blue in some colouring $P$. Two powers are equal, $a^i = a^{i + j}$ with $j \ge 1$. So $a^i(1 - a^j) = 0$, and since $a$ is blue, $1 - a^j$ is red in $P$. Then it is red in every colouring above $P$, and $a$ cannot be red there, as otherwise $1$ would be. So nothing above $P$ has more red elements than $P$. Hence every finite ring has only lonely dots, finitely many. (The ring with the single element $0 = 1$ has none.)
:::

:::try four
**Four dots.** There are $16$ shapes with four dots. Which of them belong to a ring in which every ideal is generated by finitely many elements? Count them.
+++ A hint
These are the railway maps with four dots: sort them by the number of stations.
+++ Ours
They are the ones without three dots one above the other. A dot without any line counts as a line of the railway without a station.

*No station:* four lonely dots, $1$ shape.

*One station:* three other dots, of which one, two or three are lines that stop there. That makes $3$.

*Two stations:* two dots below, and each station has at least one line. Call the lines $a$ and $b$. Each station has the lines $a$, $b$ or both. Up to names there are: both stations $a$ only. One $a$, the other $b$. One $a$, the other both. Both stations both. That makes $4$.

*Three stations:* one line that stops at all three. $1$ shape.

Together there are $9$. The other seven have three or four floors.
:::

:::try roofless
**A tower without a roof.** Show that in every commutative ring the following holds: if $P_1, P_2, P_3, \dots$ are colourings, each below the next, then there is a colouring that lies above all of them. So the endless tower $1 < 2 < 3 < \dots$ without anything above it is not the shape of a ring.
+++ A hint
When should an element be red in the new one?
+++ Ours
Call $a$ red if it is red in some $P_n$. Then it is red in all later ones.

$0$ is red. $1$ is blue in each $P_n$, so blue. If $a$ and $b$ are red, then both are red in some $P_n$ with a large $n$, so their sum and difference are too. If $a$ is red, $ab$ is. If $ab$ is red, it is red in some $P_n$, and there $a$ or $b$ is red. So this is a colouring, and by construction it lies above all $P_n$.

(In the same way the elements that are red in *all* of a falling sequence of colourings give a colouring below it. For if $a$ is blue in $P_n$ and $b$ in $P_m$, then both are blue in the lower one of the two, and hence $ab$ is.)
:::

:::try floors
**As many floors as you like.** Find for every $n \ge 1$ a ring whose shape is a tower of $n$ dots and nothing else.
+++ A hint
Repeat the trick with the infinitely small $x$.
+++ Ours
Let $T_1$ be the field of the fractions: one dot. Suppose that $T_n$ is a ring with a tower of $n$ dots, which lies in a field $K$ such that for every $c \ne 0$ in $K$ the element $c$ or $\frac1c$ lies in $T_n$. Let $T_{n + 1}$ consist of the rational functions $f$ over $K$ that have a value at $0$, with $f(0)$ in $T_n$. It lies in the field $K(x)$, and it has the same property: for $f \ne 0$ one of $f$ and $\frac1f$ has a value at $0$. If this is $0$, it lies in $T_{n + 1}$. If it is $c \ne 0$, then $c$ or $\frac1c$ lies in $T_n$.

Let $N$ be the set of all $f$ with $f(0) = 0$. The quiet colouring is one. Let $P$ be another one, and let $f \ne 0$ be red in it. Then every element of $N$ is red. For if $h$ lies in $N$, then for large $i$ the function $\frac{h^i}f$ has the value $0$ at $0$, so it lies in the ring, and $h^i = f \cdot \frac{h^i}f$ is red. So $P$ is given by the colour of the values $f(0)$, and that is a colouring of $T_n$. Conversely each of the $n$ colourings of $T_n$ gives one, and they form a tower. The quiet one lies below it and is different, as $x$ is blue in it. So there are $n + 1$ dots in a tower.
:::

## Still open

**Which shapes have the good rings?** For rings in which every ideal is generated by finitely many elements we know the finite shapes, and [all shapes with two floors](https://arxiv.org/abs/2610.33675). With three floors the question is open. Some conditions are clear, such as the crowd between the floors. Roger and Sylvia Wiegand conjectured conditions that should be enough for a large class. By the preprint of October 2026 they are not.

**Always the same shape?** Take a ring without divisors of zero that is generated by finitely many elements and has exactly three floors, like the polynomials in one variable with whole coefficients. Does it always have *the same* shape as these? Wiegand conjectured it. For many such rings [it has been proved](https://arxiv.org/abs/2102.03492), and we have found no proof for all.

:::answer 3
**What shape do the prime ideals of a ring make?** Answer for the last time. What does the shape show, what does it conceal, and which shapes are there?
:::

:::ours
**Our answer.** A prime ideal is a way to colour the elements red and blue, so that red behaves like "zero at this place". All colourings of a ring together make a drawing. One lies below another if it has fewer red elements. For the whole numbers this is one dot with an endless row above it, a dot for each prime number.

With finitely many dots and two floors every drawing occurs. One builds the ring from functions on lines that agree at the stations. With a third floor something else begins. In a ring whose ideals have finitely many generators there are then always infinitely many colourings between the lowest and the highest of three. A tower with nothing beside it needs elements that are divisible without end.

How many floors there are can be seen in equations between elements, without any colouring. That is how one proves that the polynomials in $k$ variables have the dimension $k$.

The drawing is not everything. In a ring of sequences there is a dot at the end of the row, which no line joins to the others, and to which they come close. And there can be dots that nobody can describe.

The shape forgets much. It does not tell how large the primes are, or whether one can count without end. But with three floors it knows how curves meet.
:::

:::found
- The prime numbers, from three rules about two colours
- A ring for every railway map
- Why between three floors there is either a crowd or something that can be halved without end
- A puzzle with powers that measures dimension
- A place at the end of an endless row
- Two rings with the same shape, in one of which $1 + 1 = 0$
:::
