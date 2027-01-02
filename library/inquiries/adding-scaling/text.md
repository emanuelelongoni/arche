title: Adding in disguise
question: What can be added and scaled?
design: adding-scaling
needs: calculating modulo a prime, the equation of a circle, derivatives and integrals, logarithm, commutative group, field, equivalence relation
colour: #00574b
form: chapters

# The square
@ What may one do with a magic square?

In a *magic square* the three rows, the three columns and the two diagonals all have the same sum. The best known one was already drawn in old China:
$$\begin{array}{|c|c|c|}\hline 8 & 1 & 6\\ \hline 3 & 5 & 7\\ \hline 4 & 9 & 2\\ \hline\end{array}$$
Here each of the eight sums is $15$. We allow any numbers in the nine cells, also negative ones and fractions, and the same number may stand in several cells.

Take this square, the same square after a quarter turn, and a square with $1$ in every cell. Multiply each of the three by a number, and add them cell by cell.

:::piece mix
:::

*Move the three numbers.* Whatever you do, the sums agree. *Can you make the square on the right?*

:::try whymagic
Why does the result stay magic? And would it also work with a square in which the eight *products* agree?
+++ Ours
Write down what "magic" says about the nine numbers. It says that some sums of cells are equal to others, for example: the first row minus the second row is $0$. If two squares obey this, then so does their sum, because the differences are added too, and $0 + 0 = 0$. If one multiplies all cells by $r$, the difference becomes $r \cdot 0 = 0$.

With products it does not work. In the square
$$\begin{array}{|c|c|c|}\hline 2 & \frac12 & 1\\ \hline \frac12 & 1 & 2\\ \hline 1 & 2 & \frac12\\ \hline\end{array}$$
all eight products are $1$, and in the square of ones too. Add the two. Now each row has the product $3 \cdot \frac32 \cdot 2 = 9$, but the diagonal of the three ones has become $2 \cdot 2 \cdot 2 = 8$.
:::

So there is no end of magic squares. But how many are there really? How many of the nine numbers may one choose?

:::try middle
Show that in each magic square the number in the middle is a third of the sum.
+++ A hint
Four of the eight lines go through the middle.
+++ Ours
Let $s$ be the sum and $e$ the number in the middle. Add the four lines through the middle. This gives $4s$. In it every cell has been counted once, and the middle three times more. All nine cells together are three rows, so $3s$. Hence $4s = 3s + 3e$, and $s = 3e$.
:::

:::try three
Let $e$ stand in the middle, $e + a$ in the first corner and $e + b$ in the second corner of the first row. Find all other cells.
+++ Ours
Every line has the sum $3e$. So opposite cells have the sum $2e$, and the first row fixes its middle cell:
$$\begin{array}{|c|c|c|}\hline e+a & e-a-b & e+b\\ \hline e-a+b & e & e+a-b\\ \hline e-b & e+a+b & e-a\\ \hline\end{array}$$
The left column gives $e - a + b$ below $e + a$. Conversely, all eight lines of this square have the sum $3e$, whatever $e$, $a$ and $b$ are. So one may choose three numbers freely, and everything else follows.
:::

This is a complete survey. The square belongs to the three numbers $(e, a, b)$, and if one adds squares, one adds these numbers. With this in hand an old puzzle solves itself.

:::try eight
Show that there are exactly eight magic squares with the numbers from $1$ to $9$, each used once.
+++ A hint
The sum of all nine numbers is $45$. So what is $e$? And which numbers must $\pm a$, $\pm b$, $\pm(a+b)$, $\pm(a-b)$ be?
+++ Another hint
The largest of $|a|$, $|b|$, $|a+b|$, $|a-b|$ is $|a| + |b|$.
+++ Ours
Three rows have the sum $45$, so $s = 15$ and $e = 5$. The other cells are $5 \pm a$, $5 \pm b$, $5 \pm (a + b)$, $5 \pm (a - b)$, and they must be $1, 2, 3, 4, 6, 7, 8, 9$. So the four numbers $|a|, |b|, |a+b|, |a-b|$ are $1, 2, 3, 4$ in some order.

One of the last two is $|a| + |b|$ and the other one $\bigl||a| - |b|\bigr|$. The first is the largest of the four, so $|a| + |b| = 4$. Since $|a|$ and $|b|$ are different, they are $1$ and $3$, and the remaining number is $2$, as it should be. There are two ways to share out $1$ and $3$, and two signs for each of $a$ and $b$. That makes eight squares. They are the old Chinese square, turned and reflected.
:::

Two operations were enough for all this: adding, and multiplying by a number. "The sum is $15$" would have been no good condition, by the way. Two squares with the sum $15$ give one with the sum $30$. Only conditions of the form "this is equal to that", in which no fixed number stands by itself, are kept by both operations.

:::answer 0
A first answer, however rough. **What can be added and scaled?**
:::

# In disguise
@ What may one call adding?

A shop takes off $20$ percent, and then at the till another $30$ percent. Together this is not $50$ percent. Of the price $0.8$ remain, and of this $0.7$, so $0.56$. Together one saves $44$ percent. If $x$ and $y$ are the two discounts as parts of $1$, then the total is
$$x \oplus y = 1 - (1 - x)(1 - y) = x + y - xy .$$
Is this still adding? One can do it in any order, and $0$ does nothing.

Here is another rule. If you walk forwards in a moving train, your speed is added to that of the train. But this is not exactly true. Measure speeds as parts of the speed of light, so that they lie between $-1$ and $1$. According to the theory of relativity one has to calculate
$$x \oplus y = \frac{x + y}{1 + xy} .$$
For a train the difference is far too small to notice. But [half the speed of light and half the speed of light](A:geo.spacetime.eg-twins) give only $\frac{1}{1 + \frac14} = \frac45$ of it. No sum ever reaches $1$.

For ordinary adding one can use two rulers: slide the zero of the upper one to $x$, and below its $y$ one reads $x + y$. Can one do the same for these rules?

:::piece rule
:::

*Slide the upper ruler.* Its marks are no longer evenly spaced. But they are the same marks on both rulers, and the result is right.

:::try halfspeed
A speed that gives $\frac45$ if it is taken twice is $\frac12$. Which discount gives $36$ percent if it is taken twice? Which "discount" cancels one of $20$ percent? And which speed, taken twice, gives $\frac35$?
+++ Ours
Twice $x$ leaves $(1-x)^2$ of the price. From $(1 - x)^2 = 0.64$ comes $x = 0.2$. To cancel $20$ percent one needs $0.8(1 - y) = 1$, so $y = -0.25$. That is a price rise of $25$ percent. For the speed, $\frac{2x}{1 + x^2} = \frac35$ means $3x^2 - 10x + 3 = 0$, and the solution below $1$ is $x = \frac13$.
:::

So for both rules one can take halves and opposites. That is no accident, and neither are the rulers. The following law says: whoever invents a smooth rule for combining two numbers, with nothing in mind but that brackets do not matter, has invented nothing but adding.

:::law Every smooth rule is adding in disguise
Let $I$ be an open interval that contains $0$, and let $x \oplus y$ be a number in $I$ for all $x, y$ in $I$, with
$$(x \oplus y) \oplus z = x \oplus (y \oplus z), \qquad x \oplus 0 = x = 0 \oplus x .$$
For each $x$ let $x \oplus y$ have a derivative with respect to $y$, and let its value at $y = 0$, which we call $p(x)$, be positive and continuous in $x$. Then
$$\varphi(x) = \int_0^x \frac{ds}{p(s)}$$
maps $I$ one to one onto the set of all real numbers, and $\varphi(x \oplus y) = \varphi(x) + \varphi(y)$.
:::

:::try whatp
Calculate $p$ and $\varphi$ for discounts and for speeds.
+++ Ours
For discounts the derivative of $x + y - xy$ with respect to $y$ is $1 - x$, so $p(x) = 1 - x$ and $\varphi(x) = -\log(1 - x)$, for all $x < 1$.

For speeds the derivative of $\frac{x+y}{1+xy}$ with respect to $y$ is $\frac{(1 + xy) - (x+y)x}{(1+xy)^2}$, and for $y = 0$ this is $p(x) = 1 - x^2$. So $\varphi(x) = \frac12\log\frac{1+x}{1-x}$, for $-1 < x < 1$.
:::

What is the idea of $p$? If one combines $x$ with a tiny number $h$, the result is about $x + p(x)h$. So the step $h$, which has the length $h$ at $0$, has the length $p(x)h$ at $x$. If we want it to have the same length everywhere, we have to divide by $p(x)$. That is exactly what $\varphi$ does.

:::try disguise
Prove $\varphi(x \oplus y) = \varphi(x) + \varphi(y)$. Fix $x$, and compare the derivatives of both sides with respect to $y$.
+++ A hint
You need the derivative of $x \oplus y$ at a place $y$ where it is not $0$. Only one law can tell you something about it: the one with the brackets.
+++ Another hint
Take the derivative of $(x \oplus y) \oplus z = x \oplus (y \oplus z)$ with respect to $z$, at $z = 0$.
+++ Ours
Let $q(y)$ be the derivative of $x \oplus y$ at the place $y$. On the left side of the law with the brackets, the derivative with respect to $z$ at $z = 0$ is $p(x \oplus y)$, by the definition of $p$. On the right side it is, by the chain rule, $q(y \oplus 0)\,p(y) = q(y)\,p(y)$. So
$$q(y)\,p(y) = p(x \oplus y) .$$
Now $\varphi$ has the derivative $\frac1p$. So the derivative of $\varphi(x \oplus y)$ with respect to $y$ is $\frac{q(y)}{p(x \oplus y)} = \frac1{p(y)}$, and that is the derivative of $\varphi(y)$. The two functions $\varphi(x \oplus y)$ and $\varphi(y)$ differ by a constant, and for $y = 0$ one sees that it is $\varphi(x)$.
:::

:::try whole
It remains to show that $\varphi$ takes each real value exactly once. How can one be sure that $I$ is large enough for this?
+++ A hint
The values of $\varphi$ form an interval $J$ around $0$. What happens to a number of $J$ if one combines its place with itself?
+++ Ours
Since $\frac1p$ is positive, $\varphi$ is strictly increasing. So no value is taken twice, and the values form an open interval $J$ that contains $0$. If $\varphi(x) = u$, then $\varphi(x \oplus x) = 2u$. So with $u$ also $2u$, $4u$, $8u$ and so on lie in $J$. Since $J$ contains positive and negative numbers, it has no end on either side.
:::

Look at $\varphi(x \oplus y) = \varphi(x) + \varphi(y)$ again. Nobody had demanded $x \oplus y = y \oplus x$. But the sum on the right side does not depend on the order, and $\varphi$ takes no value twice. So it follows from the brackets alone.

And something else has come for free. Real numbers can also be multiplied by any real number $r$. So define $r \odot x$ as the place with $\varphi(r \odot x) = r\,\varphi(x)$. Then there is half a discount, and $\sqrt2$ times a speed, and all rules that one is used to hold: $r \odot (x \oplus y) = (r \odot x) \oplus (r \odot y)$, and $(r + s) \odot x = (r \odot x) \oplus (s \odot x)$, and $(rs) \odot x = r \odot (s \odot x)$, and $1 \odot x = x$.

:::read R:dev.lin.spaces.laws.adding-and-scaling | What do columns, functions and sequences have in common?
There these few laws are put on a list, and one sees what can be proved from them alone. A set with such an adding and scaling is called a *vector space*.
:::

:::found
- Three numbers describe each magic square, and one adds squares by adding these numbers
- A smooth rule in which brackets do not matter is adding on a ruler with other marks
- Such a rule can be scaled by all real numbers, so there is half a discount and a third of a speed
:::

# Which clocks can be scaled
@ By which numbers can one multiply?

For discounts all real numbers were allowed as factors. Is this always so? On a clock one can add: five hours after ten o'clock it is three o'clock. Is there half of an hour hand's way?

:::piece clock
:::

*Choose how many hours the clock has, and by how much one goes on each time.* From $12$ one always goes on by the same number of hours. When does one come back, and which hours have been visited by then?

Let us ask it in general. Let $A$ be a set in which one can add, with a zero and with opposites, and in which neither brackets nor the order matter. In other words, $A$ is a commutative group. And let $A$ have more than one element. We look for numbers by which $A$ can be scaled. In these numbers one should be able to divide, except by zero. So they form a field $K$: the real numbers, the fractions, or the numbers modulo a prime. And the four rules from above are to hold.

Then $2 \odot a = (1 + 1) \odot a = a + a$. The scaling by whole numbers is not free. It is repeated adding.

:::try twelve
Show that a clock with twelve hours cannot be scaled by any field.
+++ A hint
Twelve times the hour $1$ is $0$. In a field, what does this say about the number $1 + 1 + \dots + 1$ with twelve ones?
+++ Another hint
In a field a product is zero only if a factor is.
+++ Ours
Let $n$ in $K$ be the sum of $n$ ones. Then $n \odot a$ is $a$ added $n$ times. So $12 \odot 1 = 0$ on the clock. If $12$ were not zero in $K$, one could divide by it, and $1 = \frac1{12} \odot (12 \odot 1) = 0$, which is wrong. So $12 = 0$ in $K$, that is $2 \cdot 2 \cdot 3 = 0$, and one of the factors $2$ or $3$ is zero in $K$. But then $1 + 1$ or $1 + 1 + 1$ would be zero on the clock, and this is not so either.
:::

:::try whichclocks
Which clocks can be scaled by a field?
+++ Ours
If the number $n$ of hours is a prime $p$, take the numbers modulo $p$ and multiply as usual. They form a field.

If $n$ is not a prime, $n = kl$ with $k, l$ between $1$ and $n$, then the argument with $12$ says that $k = 0$ or $l = 0$ in $K$. But $k$ hours after $12$ o'clock it is not $12$ again. So only clocks with a prime number of hours can be scaled. (A clock with one hour has only one element, and there every scaling is right and useless.)
:::

Now the general answer. There are exactly two ways in which a commutative group can be scaled, and in each of them one has no choice.

:::law What can be scaled by a field
Let $A$ be a commutative group with more than one element. It can be scaled by some field exactly if one of the following holds.
1. There is a prime $p$ with $\underbrace{a + \dots + a}_{p} = 0$ for all $a$ in $A$. Then the numbers modulo $p$ scale $A$, in exactly one way.
2. For each whole number $n \geq 1$ and each $a$ in $A$ there is exactly one $b$ in $A$ with $\underbrace{b + \dots + b}_{n} = a$. Then the fractions scale $A$, in exactly one way.
:::

:::try criterion
Prove it.
+++ A hint
In $K$ look at $1$, $1 + 1$, $1 + 1 + 1$ and so on. Either $0$ appears among them, or not.
+++ Another hint
If $0$ appears, let $p$ be the smallest number of ones that gives $0$. Why is it a prime?
+++ Ours
*Suppose that a field $K$ scales $A$.* If some sum of ones is $0$ in $K$, let $p$ be the smallest number of ones for which this happens. If $p = kl$ with smaller $k$ and $l$, the product $k \cdot l$ would be $0$ in $K$ and one of the factors too, against the choice of $p$. And $p \neq 1$, because $1 \neq 0$ in a field. So $p$ is a prime, and $a$ added $p$ times is $p \odot a = 0$. This is the first case. If no sum of ones is $0$, then for each $n \geq 1$ one can divide by $n$. From $n \odot b = a$ it follows that $b = \frac1n \odot a$, and this $b$ is indeed one. This is the second case.

*Conversely,* let the first condition hold. If $k$ and $l$ differ by a multiple of $p$, then $a$ added $k$ times and $a$ added $l$ times are equal. So one may define $k \odot a$ for numbers modulo $p$ as repeated adding, and the rules hold. In the second case let $\frac mn \odot a$ be the $m$-fold of the one $b$ whose $n$-fold is $a$. If one writes $\frac{mk}{nk}$ instead, one gets the same: the $n$-fold of $k \odot c$ is $a$, if $c$ is the one whose $nk$-fold is $a$, so $k \odot c = b$. The rules follow by multiplying with the denominators, since two elements with the same $n$-fold are equal.

*No choice.* Whole numbers must act by repeated adding, and $\frac1n \odot a$ must be an element whose $n$-fold is $a$. There is only one.
:::

"No choice" is said of the smallest fields only. A larger field can scale the same group in many ways.

:::try complex
The complex numbers contain the real ones. Let the plane of the pairs $(x, y)$ be scaled by real numbers as usual. Find two different ways of scaling it by complex numbers that agree with this.
+++ A hint
One only has to say what $i$ does. Let it be a linear map $J$ of the plane. What must hold for $J \circ J$?
+++ Ours
Put $(s + ti) \odot v = sv + tJ(v)$. For $(rs) \odot v = r \odot (s \odot v)$ one needs $J(J(v)) = -v$, and this is enough. The usual choice is the quarter turn $J(x, y) = (-y, x)$. But $J(x, y) = \left(-2y, \frac x2\right)$ does it too, since applying it twice gives $\left(-2 \cdot \frac x2, \frac{-2y}2\right) = (-x, -y)$. With the second choice $i \odot (1, 0) = \left(0, \frac12\right)$, with the first it is $(0, 1)$.
:::

Prices with finitely many decimals, such as $2.50$ or $0.125$, can be added. One can take the half of each and the tenth part. But a third of $1$ is not a price of this kind. So they satisfy neither condition, and there is no field for them, though they looked like good candidates.

And in the first case there is a surprise if $A$ is finite.

:::try powers
Let $A$ be finite and scaled by the numbers modulo $p$. Show that the number of elements of $A$ is a power of $p$.
+++ A hint
Begin with the set $\{0\}$, and make it larger step by step. If $v$ is missing, add all $w + kv$.
+++ Ours
Let $W$ be a part of $A$ that contains $0$ and is closed under adding and scaling. If $v$ does not belong to $W$, take all $w + kv$ with $w$ in $W$ and $k$ modulo $p$. This part is closed again. And it has exactly $p$ times as many elements as $W$. For if $w + kv = w' + k'v$ with $k \neq k'$, one could divide by $k - k'$, and $v$ would be $\frac1{k - k'}\odot(w' - w)$, so it would belong to $W$. Begin with $W = \{0\}$, which has $1 = p^0$ element. In each step the number is multiplied by $p$, until nothing is missing.
:::

:::answer 1
**What can be added and scaled?** You have seen squares, discounts, speeds and clocks. On what does it depend by which numbers one can multiply?
:::

# A rope in three colours
@ Can one prove by adding that a knot is a knot?

Take a rope, tie a knot in it, and glue the ends together. Can the knot be undone without cutting the rope? If one has tried for an hour in vain, nothing has been proved.

Lay the rope on the table and draw it. Where it runs under itself, the line is broken. So the drawing consists of *arcs*, each from one gap to the next. Now give each arc one of the numbers $0, 1, 2$, which we show as three colours. There is a single rule: *at each crossing, the three arcs that meet there have either all the same colour or three different ones.*

:::piece knot
:::

*Press an arc to change its colour.* A crossing at which the rule is broken has a ring. One colour for the whole rope is always allowed. Two of the drawings look almost the same. One of them can also be coloured with three colours, and the other one cannot.

:::try rulesum
Show that three numbers $x, y, z$ modulo $3$ are all equal or all different exactly if $x + y + z = 0$ modulo $3$.
+++ Ours
If all are equal, the sum is $3x = 0$. If all are different, it is $0 + 1 + 2 = 3 = 0$. If exactly two are equal, say $x = y \neq z$, the sum is $2x + z = z - x \neq 0$ modulo $3$.
:::

So the rule is a condition of the good kind, a sum that has to be zero. *Two colourings can be added*, arc by arc, and the result is a colouring again. (The piece does it for you.) They form a space over the numbers modulo $3$, and by what we have just seen their number is a power of $3$. It is at least $3$, because of the three colourings with a single colour.

For the knot with three crossings, the trefoil, there are three arcs, and at each crossing all three of them meet. So there is only one condition, $x + y + z = 0$. One may choose $x$ and $y$ freely, and there are $9$ colourings. For a circle without crossings there are $3$.

But this is a statement on drawings. If one moves the rope, the drawing changes. How does one get from drawings to ropes? In 1926 and 1927 James Alexander with Garland Briggs, and Kurt Reidemeister, [showed](https://en.wikipedia.org/wiki/Reidemeister_move) that all motions of a rope can be seen in the drawing as a chain of only three kinds of steps, apart from bending the lines without touching the crossings:

1. a loop is twisted into a line, or taken out;
2. a line is pushed under a line beside it, with two new crossings, or pulled back;
3. a line that runs below a crossing of two others is pushed to the other side of this crossing.

:::try moves
Show that none of the three steps changes the number of colourings. For this it is best to write the rule as $z = 2x - y$: *the arc below becomes $2x - y$ when it has passed under an arc with the colour $x$.* Why is this the same rule?
+++ A hint
In each step, only a few arcs in the middle are new. Do the colours outside determine them?
+++ Another hint
For the third step: a line with the colour $c$ passes first under $b$ and then under $a$. Or, after the step, first under $a$ and then under the other part of the line $b$, which has itself passed under $a$.
+++ Ours
Modulo $3$ we have $-2 = 1$, so $x + y + z = 0$ is the same as $z = 2x - y$.

*First step.* At the crossing of a loop the arc above and one of the arcs below are the same. So $z = 2x - x = x$. Both ends of the line have the same colour, just as if there were no loop.

*Second step.* The line $y$ passes under $x$ and becomes $2x - y$. Then it passes under $x$ again and becomes $2x - (2x - y) = y$. Outside nothing has changed, and the new arc in the middle has the only colour that it can have.

*Third step.* The line $a$ lies on top, $b$ below it, $c$ at the bottom. Below $a$, the line $b$ becomes $2a - b$. On the one way $c$ passes first under $b$ and then under $a$, and becomes
$$2a - (2b - c) = 2a - 2b + c .$$
On the other way it passes first under $a$ and then under the arc $2a - b$. It becomes
$$2(2a - b) - (2a - c) = 2a - 2b + c .$$
So the colours outside are the same, and in the middle there is again only one possibility.
:::

:::law The number of colourings
Two drawings that are connected by a chain of these steps have [equally many colourings](A:top.knots.colouring). No chain leads from the trefoil to a circle, since the one has $9$ colourings and the other $3$.
:::

Nothing was tried out, and no motion of a rope was followed. It was enough to count the solutions of an equation in a small world in which one can add and scale.

:::try chain
Tie $k$ trefoils into the same rope, one after the other. How many colourings are there? How many different knots does this give?
+++ A hint
Cut the drawing of the trefoil open at one place. The rope comes in with the colour $x$ and leaves with a colour $x'$. What are the three conditions?
+++ Ours
Each arc of the trefoil begins at one crossing, runs above a second one and ends at the third. Cut one arc behind the crossing that it runs above. Its first part keeps the name $x$ and takes part in two crossings, and its last part $x'$ takes part in one. With the other two arcs $y$ and $z$ the conditions are $x + y + z = 0$, twice, and $x' + y + z = 0$. Hence $x' = x$. So the rope leaves the knot with the colour with which it came in, and within the knot one has a free choice among three values of $y$, and then $z = -x - y$.

So with $k$ trefoils there are $3 \cdot 3^k = 3^{k+1}$ colourings. For different $k$ these numbers are different. No two of these knots can be changed into each other, and there are infinitely many different knots.
:::

The drawing with four crossings has only the $3$ dull colourings. Is it no knot, or do we not see it?

:::try eightknot
The proof with the three steps used the rule $z = 2x - y$ only. So it also works modulo $5$, with five colours. Colour the drawing with four crossings in this way.
+++ A hint
Choose the numbers modulo $5$ in the piece. Give one arc $0$ and a neighbouring one $1$, and calculate on.
+++ Ours
There are $25$ colourings, $5$ of them with one colour only. If two arcs have different colours, then all four have. A circle has only $5$. So this one is a knot. It is called the *figure eight*. And it cannot be changed into a trefoil, because the trefoil has $9$ colourings modulo $3$ and the figure eight only $3$.
:::

Can every knot be recognised in this way, with a suitable prime? No. Wind a rope round a ring so that it goes round it three times the one way and five times the other. For each prime $p$ this drawing has only the $p$ colourings with a single colour, and yet it is a knot. To see that, one needs finer measurements. The adding tells the truth, but not the whole truth.

# Adding circles
@ What comes out if one adds two circles?

A circle is a set of points, and one cannot add two of them. But a circle has an equation. A point $P = (x, y)$ lies on the circle with the centre $(u, v)$ and the radius $r$ exactly if
$$c(P) = (x - u)^2 + (y - v)^2 - r^2 = x^2 + y^2 - 2ux - 2vy + d$$
is zero, where $d = u^2 + v^2 - r^2$. And equations can be added.

:::piece circles
:::

*Pull the centres of the three circles.* If two circles cross, the line through their common points is drawn. What do you notice about the three lines? What if two of the circles do not cross at all?

:::try difference
Let $c_1$ and $c_2$ belong to two circles with different centres. Which points satisfy $c_1(P) - c_2(P) = 0$?
+++ Ours
In the difference $x^2 + y^2$ is gone, and $-2(u_1 - u_2)x - 2(v_1 - v_2)y + d_1 - d_2 = 0$ is left. Since the centres are different, this is the equation of a line. If a point lies on both circles, both parts are zero, and so is the difference. So if the circles cross in two points, it is the line through these.

But the line is there in any case, even if the circles do not meet. It consists of the points for which $c_1$ and $c_2$ have the same value.
:::

:::try threelines
Now three circles, with centres that do not lie on one line. Show that the three lines $c_1 = c_2$, $c_2 = c_3$ and $c_3 = c_1$ meet in one point.
+++ A hint
Add the three differences.
+++ Ours
$$(c_1 - c_2) + (c_2 - c_3) + (c_3 - c_1) = 0 ,$$
for all points $P$. So where two of the brackets are zero, the third one is zero too. The first two lines are perpendicular to the connections of the centres $1, 2$ and $2, 3$. These have different directions, so the two lines meet in a point. The third one goes through it.
:::

:::law Three common chords
If three circles have centres that do not lie on one line, and each two of them cross in two points, then the three lines through the common points meet in one point.
:::

No common point had to be calculated, and no root was drawn. Only the bracket was read: whoever adds something that is always zero has not lost anything.

:::try through
The circles $x^2 + y^2 = 5$ and $x^2 + y^2 - 4x = 1$ cross in two points. Find the circle that goes through these two points and through $(0, 0)$, *without* calculating the two points.
+++ A hint
If $P$ lies on both circles, then also $s\,c_1(P) + t\,c_2(P) = 0$, for all numbers $s$ and $t$. You may still choose $s$ and $t$.
+++ Ours
At $(0, 0)$ we have $c_1 = -5$ and $c_2 = -1$. So $c_1 - 5c_2$ is zero there, and it is zero at the two common points. It is $-4x^2 - 4y^2 + 20x$. Divide by $-4$: the circle is $x^2 + y^2 - 5x = 0$.

(The common points are $(1, 2)$ and $(1, -2)$, and one can check it: $1 + 4 - 5 = 0$.)
:::

The golden point of the piece has another gift. What does the value $c(P)$ mean if it is not zero? Let $P$ lie outside the circle, and lay a tangent from $P$ to it. The tangent is perpendicular to the radius, so by Pythagoras the square of its length is $|P - M|^2 - r^2$, where $M$ is the centre. That is just $c(P)$.

:::try perpendicular
Suppose that the common point $P$ of the three lines lies outside the three circles. Show that there is exactly one circle with the centre $P$ that crosses all three circles at right angles.
+++ A hint
Two circles cross at right angles if at a common point the radius of the one lies on the tangent of the other.
+++ Ours
At $P$ all three circles have the same value $c_1(P) = c_2(P) = c_3(P) = q$, and $q > 0$, since $P$ lies outside. So all tangents from $P$ to the three circles have the length $\sqrt q$. The circle round $P$ with this radius goes through all the points at which these tangents touch. At such a point its radius is the tangent, so the circles cross at right angles.

Conversely, a circle round $P$ with the radius $R$ that crosses the first circle at right angles has a radius that is a tangent of that circle. So $R^2 = q$.
:::

All expressions $k(x^2 + y^2) + lx + my + n$ together form a space. In it there are the circles, if one does not mind a factor $k$, and the lines are there too, with $k = 0$. A line is what appears if two circles cancel each other in part. That it is easier to think about all of these at once than about the circles alone, happens again and again. *What one wants to know is a set that cannot be added. But it lies in a space, and there one can calculate.*

:::found
- When a commutative group can be scaled, and by which numbers
- Colourings of a drawing can be added, and their number tells knots apart
- Circles cannot be added, but their equations can, and so three chords meet in one point
:::

# Two lights that look alike
@ When do two different things look the same?

The yellow of a banana on a screen is not the yellow of the banana. The screen has only three kinds of tiny lamps, red, green and blue, and none of them shines yellow. If one lets both lights go through a prism, one sees at once that they are quite different. The eye does not see it.

Hermann Grassmann studied this [in 1853](https://en.wikipedia.org/wiki/Grassmann%27s_laws_(color_science)). A light is described by how much of each pure colour it contains. So lights can be added, by shining them on the same place of a wall, and multiplied by a positive number, by making them brighter. Write $u \sim v$ if the lights $u$ and $v$ look the same. What Grassmann found amounts to this, as long as the lights are neither too weak nor too dazzling:

*If $u \sim u'$ and $v \sim v'$, then $u + v \sim u' + v'$. And if one makes $u$ and $u'$ brighter by the same factor, they still look the same.*

It sounds harmless. But it means that one can calculate with what one sees, though what one sees is only a part of what is there.

:::try alike
Let $V$ be a vector space, and let $\sim$ be an equivalence relation on $V$ with these two properties, the second one for all numbers $r$: from $u \sim u'$ and $v \sim v'$ follows $u + v \sim u' + v'$ and $ru \sim ru'$. Let $W$ be the set of all $w$ with $w \sim 0$. Show that $W$ is closed under adding and scaling, and that $u \sim u'$ holds exactly if $u - u'$ belongs to $W$.
+++ Ours
If $w \sim 0$ and $w' \sim 0$, then $w + w' \sim 0 + 0 = 0$ and $rw \sim r0 = 0$. So $W$ is closed, and $0$ belongs to it.

If $u \sim u'$, add $-u' \sim -u'$: this gives $u - u' \sim 0$. Conversely, if $u - u' \sim 0$, add $u' \sim u'$ and get $u \sim u'$.
:::

:::law What looks alike
An equivalence relation on a vector space that respects adding and scaling is given by one subspace $W$, the set of what cannot be told from zero. All that looks like $u$ is $u + W$, that is, $u$ and everything that one gets from it by adding something invisible.
:::

The invisible things are strange here. No real light is invisible, apart from complete darkness. The elements of $W$ are *differences* of lights: the light of the screen minus the light of the banana. Some of their amounts are negative. One needs them for calculating, and the law works only because one admits them.

The classes $u + W$ can be added themselves, and scaled: one adds two of their elements, and by Grassmann's rule it does not matter which. They form a space again, the *quotient* $V/W$. For lights its elements have an old name. *A colour is a class of lights that look the same.* [This construction works for each subspace](A:lin.spaces.quotient-operations) of each space.

How large is the space of the colours? The space of the lights has no end, since there are infinitely many pure colours. For the colours one can measure it.

:::piece eye
:::

*On the right side three lamps shine on the wall. Match the light on the left.* The first ones are easy. The last one resists.

:::try negative
With the blue-green light, even without the red lamp the right side is still too pale. The rule for matching is $u \sim r R + gG + bB$, and $r$ would have to be negative. There are no negative lamps. What can one do with real lamps?
+++ A hint
In an equation one brings a negative number to the other side.
+++ Ours
Shine the red lamp on the *left* side, on the light that is to be measured. If now $u + 0.4\,R \sim gG + bB$, then in the space of the colours $u = -0.4\,R + gG + bB$. The minus sign is a lamp on the other side of the wall.
:::

This is how it was done. In the [1920s](https://en.wikipedia.org/wiki/CIE_1931_color_space) William David Wright with ten people and John Guild with seven measured in this way how much of three lamps matches each pure colour. For the colours between blue and green the red lamp had to be put on the other side. With this trick three lamps were always enough. So the space of the colours has three dimensions, and all the standards for screens and printers rest on these tables. It also explains why your screen cannot show the last light. It has no lamp for the other side.

:::try fourlights
Let the space of the colours have three dimensions, so that each colour is given by three numbers. Take any four lights, no matter which. Show that one can choose two different mixtures of them that look the same.
+++ A hint
How many equations must the numbers $r_1, r_2, r_3, r_4$ satisfy for $r_1u_1 + r_2u_2 + r_3u_3 + r_4u_4$ to be invisible?
+++ Another hint
Three linear equations with the right side zero and four unknowns have a solution that is not zero in all places.
+++ Ours
Each of the three numbers that make the colour gives one equation, with the right side $0$. Three such equations with four unknowns have a solution $(r_1, r_2, r_3, r_4)$ in which not all are zero. So $r_1u_1 + \dots + r_4u_4$ belongs to $W$. Leave the parts with positive $r_i$ on the one side and bring those with negative $r_i$ to the other. Then two mixtures look alike, and no light is used in both. If all $r_i$ had the same sign, a mixture of real lights would look like darkness, and that does not happen with lights that one can see.
:::

So it could be proved that there are three numbers and not four, long before anybody had found the three kinds of cells in the eye. One only had to match lights.

:::try one
A light $u$ is given, and somebody has found one light $v$ that looks the same. How does one find all others? Compare with the following: all functions whose derivative is $\cos x$ are $\sin x + c$.
+++ Ours
One needs only the invisible: all lights that look like $u$ are $v + w$ with $w$ in $W$, as long as no amount becomes negative.

Taking the derivative is also blind to something, namely to the constants. Let $W$ be the set of the constant functions. Then "all functions with the derivative $\cos x$" is $\sin x + W$. The $c$ that one always has to write at an integral says that the integral of a function is not a function. It is a class, an element of a quotient.
:::

:::read R:dev.lin.spaces.solutions.one-and-all | What does one solution of a linear equation tell about all the others?
The same thought for equations: one solution and everything that the equation does not notice. Lists of numbers are the example there.
:::

:::answer 2
**What can be added and scaled?** Colours, equations, colourings of a rope. What do they have in common with numbers, and what not?
:::

# How much room
@ How much of a space can rules take away?

A shopkeeper wants to fix the prices of his seven kinds of fruit, in whole cents. He has a list of the thousand baskets that people usually buy, all different. He would like no two of them to cost the same. Then one look at the till would tell him what has been sold. Is there such a price list?

Let the prices be $x_1, \dots, x_7$. Two baskets cost the same if some equation holds, for example $2x_1 + x_3 = 3x_2 + x_5$. This is a condition of the good kind, and the price lists that satisfy it form a subspace of the space of all lists. So the question is: *can finitely many subspaces fill a whole space?* None of them is the whole space, because the baskets are different.

:::piece cover
:::

*Here the numbers are calculated modulo $p$, and the plane has $p^2$ points. Each line through zero is a subspace.* How many lines do you need to cover all points?

:::try lines
Show that in the plane modulo $p$ one needs exactly $p + 1$ lines through zero. Then show that in every finite space over the numbers modulo $p$, one needs at least $p + 1$ subspaces that are not the whole space.
+++ A hint
How many points besides zero lie on a line? How many points besides zero can lie on a smaller subspace at most?
+++ Ours
A line has $p - 1$ points besides $0$, and two different lines through $0$ have only $0$ in common. The plane has $p^2 - 1 = (p-1)(p+1)$ points besides $0$. So one needs all $p + 1$ lines.

In general let the space have $p^n$ elements. A subspace that is not the whole space has at most $p^{n-1}$, since its size is a power of $p$ as well. All of them contain $0$. So $p$ subspaces have together at most $1 + p\,(p^{n-1} - 1) = p^n - p + 1$ elements. This is less than $p^n$. So $p$ are not enough.
:::

The larger $p$ is, the more subspaces are needed. For the fractions or the real numbers finitely many should never be enough. But there one cannot count points. One has to find a point that lies on none of the subspaces.

:::try avoid
Let finitely many equations $a_1x_1 + \dots + a_nx_n = 0$ be given, in each of them not all $a_i$ zero. Find a list of whole numbers that satisfies none of them.
+++ A hint
Do not look in the whole space. Look on a curve that meets each of these subspaces only a few times.
+++ Another hint
Try $(1, t, t^2, \dots, t^{n-1})$.
+++ Ours
For the list $(1, t, t^2, \dots, t^{n-1})$ the equation says $a_1 + a_2t + \dots + a_nt^{n-1} = 0$. This is a polynomial in $t$ that is not zero, so it has at most $n - 1$ roots. With $m$ equations at most $m(n-1)$ numbers $t$ are bad. Among the numbers $1, 2, \dots, m(n-1) + 1$ one is good.
:::

:::law Finitely many are not enough
A vector space over a field with infinitely many elements is not the union of finitely many subspaces, unless one of them is the whole space.
:::

:::try finitely
The last task has shown it for lists. Prove it for any space.
+++ A hint
Take away superfluous subspaces, until each one is needed. Then there is a $u$ that lies only in the first one, and a $v$ that does not lie in the first one. Look at the points $u + tv$ or $v + tu$.
+++ Ours
Suppose that the space is the union of $W_1, \dots, W_m$, none of them the whole space. Leave out those that are not needed. At least two remain. So there is a $u$ that lies in $W_1$ and in no other, and a $v$ that does not lie in $W_1$. The points $v + tu$ with $t$ in $K$ are infinitely many. None of them lies in $W_1$, for with $tu$ also $v$ would lie there. So two of them, for $t \neq t'$, lie in the same $W_j$ with $j \neq 1$. Then their difference $(t - t')u$ lies there, and so does $u$. But $u$ lies only in $W_1$.
:::

So the shopkeeper can do it. With a thousand baskets there are $499\,500$ pairs, and the powers of a suitable $t$ are prices that keep them all apart. The proof does not promise cheap fruit.

There are two lessons in it. A space is roomy: finitely many rules of the good kind can never use it up, if there are enough numbers. And a union of subspaces is as a rule no subspace. One can add two things that are allowed for different reasons, and the sum is allowed for no reason.

# Your turn
@ Where is something added that nobody calls adding?

## Four problems

:::try fourcorners
**A larger square.** In a magic square with four rows and four columns all rows, all columns and both diagonals have the sum $s$. Show that the four corners also have the sum $s$. Which other four cells?
+++ A hint
Look for a combination of rows, columns and diagonals in which everything cancels but the corners.
+++ Ours
Add the two diagonals, the first row and the last row. That is $4s$. In it each corner is counted twice, each of the four middle cells once, and the two middle cells of the first and of the last row once. The last eight are exactly the two middle columns, with the sum $2s$. So twice the corners is $4s - 2s = 2s$.

Then the four cells in the middle have the sum $s$ too, since the two diagonals are the corners and the middle, together $2s$.
:::

:::try tangent
**A rule that is no rule.** For $x \oplus y = \frac{x + y}{1 - xy}$ brackets do not matter, and $0$ does nothing. Calculate $p$ and $\varphi$. The values of $\varphi$ do not go beyond every bound. Why is this no contradiction?
+++ A hint
In the law we have assumed that $x \oplus y$ exists for all $x$ and $y$ in the interval.
+++ Ours
The derivative with respect to $y$ at $y = 0$ is $p(x) = 1 + x^2$, and so $\varphi(x) = \arctan x$, with values between $-\frac\pi2$ and $\frac\pi2$. The rule is the one for the tangent of a sum of two angles. But for $xy = 1$ it gives nothing, so there is no interval around $0$ in which it always works: from $x > 0$ one gets by repeated adding beyond each bound, and then, after the pole, to negative numbers. The law says that this must happen. An interval on which such a rule always works has no end on the ruler.

What is added here lives on a circle, not on a line. There halves are not unique: two angles have the same double.
:::

:::try roundclock
**Neighbours.** At each of the twelve hours of a clock stands a number. For each hour $h$ let $d_h = 2x_h - x_{h-1} - x_{h+1}$ be how much twice the number is above the sum of its neighbours. For which lists $d$ are there numbers $x$? How many?
+++ A hint
Do it in two steps. First find the differences $y_h = x_h - x_{h-1}$ from $d_h = y_h - y_{h+1}$.
+++ Another hint
On a round way all differences together have the sum zero. This holds for the $y$ as well as for the $d$.
+++ Ours
All $d_h$ together have the sum $0$, since each $x_h$ appears with $2$ and twice with $-1$. So this is necessary. Now let the sum of the $d_h$ be $0$.

Choose $y_1$ and calculate $y_{h+1} = y_h - d_h$ round the clock. One arrives at $y_1$ again, because the sum of the $d_h$ is $0$. So there is one solution $y$, and all others are $y + c$ with a constant $c$.

Next we need $x_h - x_{h-1} = y_h$. For this the sum of the $y_h$ must be $0$. Of the lists $y + c$ exactly one has this property, with $c$ the negative of the mean. Then one chooses $x_{12}$ and calculates on.

So there are solutions exactly if the sum of the $d_h$ is zero, and one solution gives all by adding constants. Twice the same thought: *one, and all that is not noticed.* In the first step the freedom was needed for the second one.
:::

:::try fiveknot
**A knot with five crossings.** Two strands are twisted round each other five times, and then the ends are joined, so that one gets a single rope that winds twice round a ring. For which primes $p$ does this knot have more than the $p$ dull colourings?
+++ A hint
Follow the two strands. If at one crossing the colours are $a$ above and $b$ below, which colours are there at the next one?
+++ Ours
Let two arcs with the colours $x_0$ and $x_1$ enter the twist. At each crossing a new arc begins, $x_{k+1} = 2x_k - x_{k-1}$. So the differences stay the same: $x_{k+1} - x_k = x_k - x_{k-1} = d$. The colours are $x_0, x_0 + d, x_0 + 2d, \dots$ After five crossings one must arrive at the beginning again, so $x_5 = x_0$ and $x_6 = x_1$. Both say that $5d = 0$ modulo $p$. For $p = 5$ this always holds, and there are $25$ colourings. For all other primes $d = 0$, and only the dull ones are left.

So this knot is neither undone nor a trefoil. With seven crossings in place of five one gets a knot for the prime $7$, and in this way a new one for each odd prime.
:::

## Still open

**Nine squares.** Is there a magic square with nine different *square numbers*? People have asked this since the eighteenth century. The space of all magic squares is known completely. It has three dimensions, and we have written it down in a few lines. But square numbers cannot be added: $1 + 1$ is not one. So the space does not help to find among its points one with nine squares. In [a paper of September 2026](https://arxiv.org/abs/2609.09351) Asher Auel and Benjamin Singer still call the question open. They study the surface on which the solutions would have to lie. Claims that it is impossible have been published, but none has been accepted.

:::piece squares
:::

*This one has seven squares.* Andrew Bremner found it, and nobody knows a different one with seven, apart from those that one gets by turning it, reflecting it and multiplying it by a square.

**Is it a knot?** One can write a program that decides for each drawing whether the rope can be undone. This has been known since Wolfgang Haken's work of 1961. But is there a program that is always quick, so that the time grows only like a power of the number of crossings? [This is not known](https://en.wikipedia.org/wiki/Unknotting_problem). The colourings can be counted quickly, because one only has to solve linear equations. But they do not see every knot.

:::answer 3
**What can be added and scaled?** Answer for the last time. Say what one must be able to do, what is proved by it at once for all examples, and what one does with things that cannot be added.
:::

:::ours
**Our answer.** Whatever has an adding in which neither brackets nor order matter, with a zero and opposites, and a scaling by the numbers of a field that fits with it. What the things are does not matter. They can be squares, speeds, colourings or colours. A rule on an open interval that has a zero, that is smooth in the sense of our law and in which brackets do not matter, is always the usual adding on another ruler.

The numbers cannot be chosen freely. A commutative group with more than one element can be scaled only if either a prime $p$ makes everything zero or one can divide by every whole number in exactly one way. Then the numbers modulo $p$ or the fractions scale it, in exactly one way.

Within a space, conditions that say "this combination is zero" cut out a subspace. If one solution of an equation with another right side is known, all are known: one adds what the equation does not notice. And if one decides not to notice a subspace any more, one gets a space again.

Many things cannot be added: circles, square numbers, knots, things that are allowed for different reasons. But often one finds a space near them, of the equations or of the colourings. There one adds, and brings the answer back.
:::

:::found
- All magic squares with three rows, and why there are eight with the numbers from $1$ to $9$
- Smooth rules without brackets are adding in disguise
- Which commutative groups can be scaled, and by what
- Colourings that prove that a trefoil cannot be undone by the three steps
- Three common chords in one point, by adding equations
- Colours as classes of lights, and the lamp with a minus sign
- Finitely many smaller subspaces never fill a space over an infinite field
:::
