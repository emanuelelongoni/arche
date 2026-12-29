title: Four pins
question: What does a choice of basis let one say, and what does it hide?
design: basis
needs: coordinates in the plane, polynomials, fractions and irrational numbers; continuity in the sixth chapter
colour: #205493
form: chapters

# Four pins
@ What do four points know about a curve?

Here is a curve, and here are four pins. The curve begins at the first pin and ends at the last one. It does not go through the other two. And yet it obeys them.

:::piece pins
:::

*Pull the pins.* Make an arch, then an S, then a loop. After a minute your hand knows what to do, though nobody has told you a rule. The letters that you are reading may well be stored in this way: many fonts are drawn with such curves, and nothing is kept of a letter but its pins.

What is the rule? Think of a time $t$ that runs from $0$ to $1$, and of a point that travels along the curve. With "Show the threads" you see how its place is found. On the thread from the first pin $P_0$ to the second pin $P_1$ mark the point that has done the part $t$ of the way. Do the same on the threads from $P_1$ to $P_2$ and from $P_2$ to $P_3$. This gives three points. Join them by two threads and mark the part $t$ on each. This gives two points. Join these, and mark the part $t$ once more. That is the point at the time $t$.

:::try construct
Write the place at the time $t$ as a sum of multiples of $P_0$, $P_1$, $P_2$ and $P_3$. (A point is a pair of numbers, and one calculates with the two numbers separately.)
+++ A hint
The point that has done the part $t$ of the way from $P$ to $Q$ is $(1-t)P + tQ$. Put $s = 1 - t$, to have less to write.
+++ Ours
The first three points are $sP_0 + tP_1$, $\;sP_1 + tP_2$ and $sP_2 + tP_3$. The next two are
$$s^2P_0 + 2stP_1 + t^2P_2 \quad\text{and}\quad s^2P_1 + 2stP_2 + t^2P_3 .$$
And the last one is
$$s^3P_0 + 3s^2t\,P_1 + 3st^2P_2 + t^3P_3 .$$
The numbers in front are the terms of $(s + t)^3$, and $s + t = 1$. So they are never negative for $0 \le t \le 1$, and their sum is $1$.
:::

:::try inside
Stretch a rubber band around the four pins. Can the curve ever leave the region inside the band?
+++ Ours
No. In the construction one marks points on threads, then points on threads between these points, and so on. A region inside a rubber band contains with any two points the whole thread between them. So one never gets out. (If all pins lie on one line, the region is a piece of this line, and the curve stays on it.)
:::

## The same curve, other numbers

Look at one of the two coordinates, for instance how far to the right the travelling point is. By the formula it is a polynomial in $t$ of degree at most $3$:
$$p(t) = p_0(1-t)^3 + 3p_1(1-t)^2t + 3p_2(1-t)t^2 + p_3t^3 ,$$
where $p_0, \dots, p_3$ belong to the pins. At school the same polynomial would be written as
$$p(t) = a + bt + ct^2 + dt^3 .$$
These are two names for one thing. Which curves have we caught with the pins, and does one curve perhaps have two sets of pins?

:::try translate
Show that every polynomial $a + bt + ct^2 + dt^3$ belongs to exactly one choice of $p_0, p_1, p_2, p_3$. Find the pins of $p(t) = t$ and of $p(t) = t^2$.
+++ A hint
Multiply out, and compare the numbers in front of $1$, $t$, $t^2$ and $t^3$. Begin with the equation in which there is only one unknown.
+++ Ours
Multiplying out gives
$$\begin{aligned} a &= p_0,\\ b &= 3p_1 - 3p_0,\\ c &= 3p_2 - 6p_1 + 3p_0,\\ d &= p_3 - 3p_2 + 3p_1 - p_0 . \end{aligned}$$
Read from above, each line contains exactly one new unknown, and it can be solved for it: $p_0 = a$, then $p_1 = a + \frac b3$, then $p_2 = a + \frac{2b}3 + \frac c3$, and $p_3 = a + b + c + d$. So there is one solution and only one.

For $p(t) = t$ the pins are $0, \frac13, \frac23, 1$. For $p(t) = t^2$ they are $0, 0, \frac13, 1$.
:::

So both names say everything. A machine can turn the one into the other without loss. But they do not say it equally loudly.

From $a, b, c, d$ one reads at once how the journey *begins*: at $a$, with the speed $b$. That the curve stays in some region, or where it ends, one does not see. From the pins one sees both ends, both directions at the ends, and a region that contains the curve. A person who draws cars wants the second name. That is where it was invented: Paul de Casteljau found the construction with the threads in 1959 at Citroën, and Pierre Bézier, at Renault, used such curves and made them known. A person who wants to know what happens shortly after the beginning takes the first name.

## Three times at once

:::try halves
Cut the curve at $t = \frac12$. Each half is again a curve of this kind. Guess from the picture with the threads which four pins belong to the first half.
+++ A hint
Put $t = \frac12$ in the piece, and look at the points on the threads that lie on the side of $P_0$.
+++ Ours
The pins of the first half are $P_0$, the middle of $P_0P_1$, the second point that is found on the way (the middle of two middles), and the point of the curve itself. All of them are already in the picture. Why it is so will be clear in a moment.
:::

This is how a computer finds out whether two curves cross. If their rubber bands do not touch, the curves do not cross. If they touch, cut both curves in halves and ask again. The bands become small very quickly.

To see why the halves have these pins, one needs a third name for the same polynomial. Take $t^2$, and write $\frac{uv + uw + vw}3$ in its place, with three different times $u, v, w$. If all three are $t$, this is $t^2$. In the same way put $\frac{u + v + w}3$ in the place of $t$, put $uvw$ in the place of $t^3$, and leave $1$ alone. So every $p$ of degree at most $3$ becomes a function $F(u, v, w)$ of three times, with $F(t, t, t) = p(t)$. It does not matter in which order the times are written. And in each single time $F$ is of the form "number plus number times $u$". So if $u$ lies in the middle of two times, $F$ lies in the middle of the two values.

:::try blossom
Show that the pins are $F(0,0,0)$, $F(0,0,1)$, $F(0,1,1)$ and $F(1,1,1)$. Then find the pins of the first half.
+++ A hint
Follow the threads. What is $F(0, 0, t)$, if one knows $F(0, 0, 0)$ and $F(0, 0, 1)$?
+++ Another hint
The first half is $q(s) = p\left(\frac s2\right)$. Its function of three times is $F\left(\frac u2, \frac v2, \frac w2\right)$.
+++ Ours
As $F$ is of degree one in its last time, $F(0,0,t) = (1-t)\,F(0,0,0) + t\,F(0,0,1)$. That is the part $t$ on the first thread. In the same way one gets $F(0, t, 1)$ and $F(t, 1, 1)$ on the other two, and from these $F(0, t, t)$ and $F(t, t, 1)$, and from these $F(t,t,t) = p(t)$. This is precisely the construction with the threads. So the four numbers are pins of $p$, and there is only one choice of pins.

For $q$ the pins are therefore $F(0,0,0)$, $F(0, 0, \frac12)$, $F(0, \frac12, \frac12)$ and $F(\frac12, \frac12, \frac12)$. These are the points on the threads for $t = \frac12$, on the side of $P_0$.
:::

So a pin is not a vague influence on a curve. It is the curve itself, asked at three times of which some are $0$ and the others $1$.

Let us say what a name is. We have some things that can be added and multiplied by numbers: polynomials, arrows, lists. We choose some of them, $b_1, b_2, \dots$ A *name* of a thing $v$ consists of numbers $c_1, c_2, \dots$ with $v = c_1b_1 + c_2b_2 + \cdots$, and only finitely many of the numbers are different from $0$.

:::law Basis
The chosen things form a *basis* if everything has exactly one name. The numbers of the name are called *coordinates*.
:::

Both $1, t, t^2, t^3$ and the four products $(1-t)^3$, $3(1-t)^2t$, $3(1-t)t^2$, $t^3$ are bases of the same space, the polynomials of degree at most $3$.

:::answer 0
A first answer, however rough. **What does a choice of basis let one say, and what does it hide?**
:::

# The next number
@ Which name tells what comes next?

Mark some points on a circle and join each to each by a straight line. Into how many regions is the disc cut? The points shall be placed so that no three lines meet in one point inside.

With $1$ point there is $1$ region. With $2$ points there are $2$, with $3$ points $4$, with $4$ points $8$, and with $5$ points $16$. Draw it with six points and count.

There are $31$. No region has been forgotten.

:::piece triangle
:::

*In the upper row stand the values $a_0, a_1, a_2, \dots$, and below each two neighbours stands their difference.* The numbers on the left edge can be changed, and all others follow from them. Choose "Regions", and look at the left edge. Then choose "Doubling".

:::try edge
Why does the left edge decide everything? Write $a_n$ with the numbers $c_0, c_1, c_2, \dots$ of the left edge.
+++ A hint
Each number is the sum of its left neighbour and of the number below the two. Let there first be a single $1$ on the left edge, and everything else on it $0$.
+++ Another hint
Pascal's triangle has the rule $\binom{n+1}k = \binom nk + \binom n{k-1}$.
+++ Ours
Each number is its left neighbour plus the number below the two. So from the left edge one can fill in everything, column by column.

If only $c_k = 1$, the upper row is $\binom0k, \binom1k, \binom2k, \dots$ For the differences of this row are $\binom{n+1}k - \binom nk = \binom n{k-1}$, the row for $k - 1$. After $k$ steps one comes to the row $\binom n0 = 1, 1, 1, \dots$, and below it there are only zeros. The left edge consists of $\binom0k, \binom0{k-1}, \dots, \binom00$, and only the last of these is not $0$. Now add up over all $k$:
$$a_n = c_0\tbinom n0 + c_1\tbinom n1 + c_2\tbinom n2 + \cdots$$
For a fixed $n$ this is a finite sum, since $\binom nk = 0$ for $k > n$.
:::

The regions have the left edge $1, 1, 1, 1, 1, 0, 0, \dots$, and the powers of two have $1, 1, 1, 1, 1, 1, \dots$ without end. (The first value $a_0$ belongs to *one* point.) So the two rows *must* agree in the first five places, and they part at the sixth. In this name one sees exactly how much the beginning of a row knows, and from where on it knows nothing.

:::try regions
Prove that $n \geq 1$ points give $1 + \binom n2 + \binom n4$ regions, and that this is the row with the left edge $1, 1, 1, 1, 1, 0, \dots$
+++ A hint
Draw the lines one after the other. How many regions does a new line add?
+++ Ours
A new line runs through the disc and crosses some older lines. Each crossing cuts it into one piece more, and each of its pieces cuts a region in two. So the line adds $1$ for itself and $1$ for each crossing on it. No three lines meet in one point, so each crossing is counted once, with the later of its two lines. So at the end there are
$$1 + (\text{lines}) + (\text{crossings})$$
regions. There are $\binom n2$ lines. A crossing belongs to four points on the circle, the ends of its two lines, and any four points give exactly one crossing. So there are $\binom n4$ crossings.

By Pascal's rule $\binom n2 = \binom{n-1}1 + \binom{n-1}2$ and $\binom n4 = \binom{n-1}3 + \binom{n-1}4$. With $m = n - 1$ the sum is $\binom m0 + \binom m1 + \binom m2 + \binom m3 + \binom m4$.
:::

## Hidden whole numbers

The products $\binom xk = \frac{x(x-1)\cdots(x-k+1)}{k!}$ make sense for every number $x$. They are polynomials, and $\binom xk$ has the degree $k$. So $\binom x0, \binom x1, \dots, \binom xd$ is a basis of the polynomials of degree at most $d$. To find the name of a polynomial, choose the number in front of $\binom xd$ so that the highest power is right, subtract, and go on with a smaller degree. At every step there is one possibility only.

Look at the polynomial
$$p(x) = \tfrac1{24}x^4 - \tfrac14x^3 + \tfrac{23}{24}x^2 - \tfrac34x + 1 .$$
Is $p(x)$ a whole number whenever $x$ is one? With these coefficients nobody would think so. But it is $1 + \binom x2 + \binom x4$, the number of regions.

:::try whole
Show: a polynomial $p$ has whole values at *all* whole numbers, negative ones too, exactly if its coordinates $c_k$ in the basis $\binom xk$ are whole.
+++ A hint
How does one calculate $c_k$ from $p(0), p(1), p(2), \dots$?
+++ Another hint
For the other direction one needs that $\binom xk$ is whole also for negative whole $x$. Take the minus signs out of $\frac{(-m)(-m-1)\cdots(-m-k+1)}{k!}$.
+++ Ours
The $c_k$ are the left edge of the triangle of the values $p(0), p(1), p(2), \dots$ They are made from these values by subtracting. So if the values are whole, the $c_k$ are.

Conversely let all $c_k$ be whole. For whole $x \ge 0$ the number $\binom xk$ is whole, since it counts something. For $x = -m$ with $m \ge 1$ it is
$$(-1)^k\,\frac{m(m+1)\cdots(m+k-1)}{k!} = (-1)^k\binom{m+k-1}k ,$$
which is whole as well. So $p(x)$ is whole.
:::

One gets a present with it. The proof used only $p(0), \dots, p(d)$, if $d$ is the degree. So *if a polynomial of degree at most $d$ has whole values at $0, 1, \dots, d$, it has whole values at every whole number.* In the powers $1, x, x^2, \dots$ this is hidden behind fractions that happen to cancel each other. In the other basis there is nothing to prove.

One name shows the shape, another the beginning, a third the whole numbers. All of them tell the whole truth about the polynomial, and nevertheless one has to choose, for not everything can be seen from one side.

:::read R:dev.lin.bases.basis.one-name | When does a family give every vector exactly one name?
Open it if you want to test such lists quickly, for arrows, polynomials and sequences, or to see what goes wrong when a name is not unique.
:::

# A ramp made of waves
@ Has every real number a name?

A function is *periodic* if it repeats itself: there is a number $s \ne 0$, a *period*, with $f(x + s) = f(x)$ for all $x$. The sine is periodic, and so is the hour that a clock shows.

The function $f(x) = x$ is not periodic. It is a ramp, and it goes up for ever. *Can one get a ramp by adding two periodic functions?*

:::try bounded
Show that it is impossible with continuous functions.
+++ Ours
A continuous periodic function with the period $s$ takes all its values already on the interval from $0$ to $|s|$, and there it is bounded. The sum of two bounded functions is bounded. The ramp is not.
:::

So the case seems to be closed. One needs a mad idea to open it again. Nobody has said that the functions must be continuous.

Begin in a small world. Let $K$ be the set of all numbers $x = a + b\sqrt2$ with *fractions* $a$ and $b$. Each number of $K$ has only one such name: from $a + b\sqrt2 = a' + b'\sqrt2$ with $b \ne b'$ it would follow that $\sqrt2 = \frac{a - a'}{b' - b}$ is a fraction. So $1, \sqrt2$ is a basis of $K$, if the *fractions* are the numbers with which one multiplies. And now one may define
$$p(a + b\sqrt2) = a, \qquad q(a + b\sqrt2) = b\sqrt2 .$$

:::try kramp
What are $p(x + \sqrt2)$, $q(x + 1)$ and $p(x) + q(x)$?
+++ Ours
If $x$ grows by $\sqrt2$, then $b$ grows by $1$ and $a$ stays. So $p(x + \sqrt2) = p(x)$. If $x$ grows by $1$, only $a$ changes. So $q(x + 1) = q(x)$. And $p(x) + q(x) = a + b\sqrt2 = x$. On $K$ the ramp is the sum of two periodic functions, with the periods $\sqrt2$ and $1$.
:::

:::piece ramp
:::

*Each dot stands over a number $x = a + b\sqrt2$, at the height $p(x) = a$.* More dots appear if larger denominators are allowed. The large dot is yours, and it moves by the buttons. Try to bring it close to $x = 0$, not further than $\frac1{10}$, and at the same time to a height of at least $7$.

There are such places everywhere. The function $p$ is given by a short rule, and its graph is dust that comes as near as one likes to every place of the plane.

## All numbers

And the other real numbers, $\sqrt3$ and $\pi$? They are not in $K$. We need a basis for *all* real numbers that begins with $1$ and $\sqrt2$, where one multiplies only by fractions.

:::law Every space has a basis
In every space, however large, there is a basis. And every choice of things that is *independent*, so that nothing has two names in it, can be completed to a basis.
:::

Take what you have. If everything has a name, you are done. If not, add something that has none. The old names stay unique, for if the new thing occurred in one of two names of the same thing with a different number than in the other, one could solve for it, and it would have had a name before. Go on. In a space where finitely many steps are enough, this is a proof. For the real numbers with fractions one never comes to an end in this way, not even after all steps $1, 2, 3, \dots$ [Then one needs the axiom of choice](A:lin.coords.between), and the proof gives a basis without showing one. Nobody can tell you what name $\pi$ has in it.

:::read R:dev.lin.bases.existence.always-a-basis | Why is there always a basis?
There the last step is done with care, and you see at which place the basis is only promised and not found.
:::

But *that* there is one is enough. Let $p(x)$ be the share of $1$ in the name of $x$, and $q(x) = x - p(x)$ all the rest. Adding $\sqrt2$ to $x$ does not change the share of $1$. Adding $1$ does not change the rest.

:::law A ramp from two waves
There are two periodic functions $p$ and $q$ on the real line with $p(x) + q(x) = x$ for every real number $x$.
:::

:::try square
And the parabola $x^2$? Show that it is *not* a sum of two periodic functions, however wild they are allowed to be.
+++ A hint
Let $f$ have the period $s$ and $g$ the period $t$. What do $f$ and $g$ do to the four places $x$, $x + s$, $x + t$ and $x + s + t$?
+++ Ours
Let $h = f + g$, and look at
$$h(x + s + t) - h(x + s) - h(x + t) + h(x) .$$
For $f$ in the place of $h$ the first and the third term cancel, and so do the second and the fourth, because $f(y + s) = f(y)$. For $g$ the first and the second cancel, and the third and the fourth. So for $h$ the result is $0$. For $x^2$ it is
$$(x+s+t)^2 - (x+s)^2 - (x+t)^2 + x^2 = 2st ,$$
and this is not $0$.
:::

:::try three
But three are enough. Find three periodic functions with the sum $x^2$.
+++ A hint
Begin a basis with three numbers. Three that can be used are $\ln 2$, $\ln 3$ and $\ln 5$. Why is a relation $a\ln 2 + b\ln 3 + c\ln 5 = 0$ with fractions possible only for $a = b = c = 0$?
+++ Another hint
Write $x = A + B + C$, where $A$ is the part with $\ln 2$, $B$ the part with $\ln 3$, and $C$ all the rest. Square it. Each of the products contains at most two of the three letters.
+++ Ours
*Independent.* Multiply a relation by a common denominator, so that $a, b, c$ are whole. Then $2^a3^b5^c = 1$. Bring the negative powers to the other side. A whole number is a product of primes in only one way, so $a = b = c = 0$.

*The functions.* Complete $\ln 2, \ln 3, \ln 5$ to a basis, and write $x = A(x) + B(x) + C(x)$ as in the hint. If $x$ grows by $\ln 2$, only $A$ changes. If it grows by $\ln 3$, only $B$ does, and if it grows by $\ln 5$, only $C$. Now
$$\begin{aligned} x^2 = {} & (A^2 + 2AB + B^2)\\ & + (C^2 + 2AC)\\ & + 2BC . \end{aligned}$$
The first bracket does not contain $C$, so it has the period $\ln 5$. The second does not contain $B$ and has the period $\ln 3$. The last term does not contain $A$ and has the period $\ln 2$.
:::

You see how it goes on. In $x^n = (A_0 + A_1 + \dots + A_n)^n$ each product has only $n$ factors, so at least one of the $n + 1$ letters is missing in it, and it is periodic. And with $n$ periodic functions one can take $n$ differences as we did above. They turn a sum of $n$ periodic functions into $0$, but $x^n$ into $n!$ times the product of the periods.

:::law Powers from waves
For each $n \geq 1$ the function $x^n$ is a sum of $n + 1$ periodic functions, and not of $n$.
:::

A statement about waves, and in the proof one has only counted letters. Nobody has seen the functions. What we have used of the basis is that every number has a name, that it has only one, and that names can be added.

:::answer 1
**What does a choice of basis let one say, and what does it hide?** You have used bases that one can write down, and one that nobody can write down. What did they have in common?
:::

# Areas that are none
@ What may one demand of a map?

With the share of $1$ we have made a map out of nothing but a basis. Let us look at what was possible there. A map $f$ is called *linear* if $f(v + w) = f(v) + f(w)$ and $f(cv) = c\,f(v)$ for all numbers $c$ that one allows.

:::try free
Let $b_1, b_2, \dots$ be a basis. Show that one may *prescribe* the values of a linear map on it, in any way whatever, and that then the whole map is known. Why does the same fail for a list in which something has two names?
+++ Ours
Let $w_1, w_2, \dots$ be the wished values. If $f$ is linear, then $v = c_1b_1 + c_2b_2 + \cdots$ has to go to $c_1w_1 + c_2w_2 + \cdots$ So there is at most one such map. And this rule *is* a map, because each $v$ has a name and has only one, and it is linear, because names are added and multiplied number by number.

If something had two names, the rule would perhaps give two values. For instance $b_3 = b_1 + b_2$ forces $w_3 = w_1 + w_2$, and one could not wish freely any more.
:::

:::law Free on a basis
A linear map may have any values on a basis, and they decide it.
:::

This freedom is a tool. If one wants to show that something is impossible, one may invent a map that makes it look absurd. A rectangle is to be cut into finitely many squares, with sides parallel to its own. The squares may have different sizes. If the sides are $7$ and $5$, that is easy, for instance with $35$ equal squares. But what if the sides are $\sqrt2$ and $1$? There are many ways to begin.

:::piece strange
:::

*Cut off the largest square that fits, again and again.* With $\frac75$ it ends after a few steps. With $\sqrt2$ it does not end: after each two squares there remains a rectangle of the same shape as before. But this is only one plan. Perhaps a clever one succeeds, with a thousand squares in a pattern that nobody has thought of.

Below the picture the piece adds up two kinds of area. The first is the usual one. The second one is mad.

:::try mad
Let $f$ be a linear map from the real numbers to the real numbers, where one multiplies only by fractions, with $f(1) = 1$ and $f(\sqrt2) = -1$. Give a rectangle with the sides $w$ and $h$ the *mad area* $f(w)\,f(h)$. What is the mad area of the whole rectangle with the sides $\sqrt2$ and $1$, and what can one say about the mad area of a square?
+++ Ours
The whole rectangle has $f(\sqrt2)\,f(1) = -1$. A square with the side $s$ has $f(s)^2 \geq 0$. This holds whatever $s$ is, and nobody has to know $f(s)$.
:::

:::try dehn
Show that the mad areas of the pieces add up to the mad area of the whole, whenever a rectangle is cut into finitely many rectangles with sides parallel to its own. What follows for $\sqrt2$ and $1$?
+++ A hint
Suppose first that all cuts go through from one side to the other, like the lines on squared paper with columns of different widths.
+++ Another hint
If a cut does not go through, lengthen it.
+++ Ours
*Cuts that go through.* Let the columns have the widths $w_1, \dots, w_m$ and the rows the heights $h_1, \dots, h_n$. As $f$ is linear, $f(w_1 + \dots + w_m) = f(w_1) + \dots + f(w_m)$, and the same for the heights. So the mad area of the whole is $\bigl(\sum f(w_i)\bigr)\bigl(\sum f(h_j)\bigr)$, and multiplied out this is the sum of the mad areas of all small pieces.

*Any cuts.* Lengthen all cuts until they go through. Then the whole rectangle is divided into small pieces by cuts that go through, and so is each of the original pieces. By the first part both the mad area of the whole and the sum of the mad areas of the original pieces are the sum over all small ones.

*What follows.* If the rectangle with the sides $\sqrt2$ and $1$ were cut into squares, $-1$ would be a sum of numbers that are not negative. So it is impossible, with any number of squares and any plan.
:::

:::law Rectangles made of squares (Dehn)
If a rectangle can be cut into finitely many squares with sides parallel to its own, then the ratio of its sides is a fraction.
:::

For if the ratio $r$ of the sides is no fraction, one can take the short side as the unit. Then $1$ and $r$ are independent, and one may demand $f(1) = 1$ and $f(r) = -1$. Max Dehn proved this theorem in 1903, in a more laborious way.

:::try nochoice
Is the axiom of choice needed for this proof? There is a map $f$ on *all* real numbers in it.
+++ Ours
No. If somebody shows a cutting, there are only finitely many widths and heights in it. We need $f$ only on the sums of these and their multiples by fractions. There one gets a basis that begins with $1$ and $r$ in finitely many steps: go through the list of the widths and heights, and add each number that has no name yet.
:::

The mad area is an area in the only sense that was needed: the parts add up to the whole. It sees nothing of the size. It sees the number $\sqrt2$, which the usual area cannot tell from the fractions close to it. We could demand it, because $1$ and $\sqrt2$ do not know about each other.

:::read R:dev.lin.bases.maps.any-values | What may a linear map do on a basis?
Open it if you want to see how one reads from the images of a basis whether a map loses something, or leaves something out.
:::

# Two keys for one grid
@ Are all bases equally good?

Take two arrows in the plane, not on one line, and all places that one reaches with whole numbers of steps along them, forwards and backwards. These places form a *grid*. The two arrows are its basis, where now only *whole* numbers are allowed in the names.

A grid has many bases. The grid of all pairs of whole numbers has the basis $(1, 0), (0, 1)$. But $(3, 2), (4, 3)$ is a basis of it too, for $(1, 0) = 3\,(3, 2) - 2\,(4, 3)$ and $(0, 1) = 3\,(4, 3) - 4\,(3, 2)$.

:::try samegrid
Let $v, w$ be a basis of a grid, and let $v' = av + bw$ and $w' = cv + dw$ with whole numbers. Show that $v', w'$ is a basis of the same grid exactly if $ad - bc$ is $1$ or $-1$.
+++ A hint
Calculate $dv' - bw'$ and $aw' - cv'$. For the other direction: if one can go there and back with whole numbers, what do the two tables say about the areas?
+++ Ours
We have $dv' - bw' = (ad - bc)\,v$ and $aw' - cv' = (ad - bc)\,w$. If $ad - bc = \pm1$, then $v$ and $w$ are reached from $v'$ and $w'$ with whole numbers, so everything is. And $v', w'$ do not lie on one line, or else $v$ and $w$ would.

Conversely, the parallelogram on $v', w'$ has $|ad - bc|$ times the area of the one on $v, w$. If both are bases of the grid, one can also go back with whole numbers. So the area on $v, w$ is a whole number times the one on $v', w'$ as well. The product of the two whole numbers is $1$, so both are $1$.
:::

So as far as the grid is concerned, all these pairs are equally good. Now give them something to do. A point lies somewhere in the plane, not on the grid. *Which place of the grid is nearest to it?*

:::piece grid
:::

*The thick point can be pulled.* There is an obvious plan: find the coordinates of the point in a basis, round both to whole numbers, and go there. The piece does this with the short pair of arrows and with the long pair. Pull the point around, and compare.

:::try rounding
With the short pair, which are perpendicular to each other, rounding always gives the nearest place. Why? And what goes wrong with the long pair?
+++ A hint
If you round, the error is $xv + yw$ with $|x|, |y| \leq \frac12$. In which region do these errors lie?
+++ Ours
Let the arrows $v$ and $w$ be perpendicular. The distance from the point to the place with the coordinates $m, n$ has the square $(x - m)^2|v|^2 + (y - n)^2|w|^2$, by Pythagoras. The two terms can be made small separately, and rounding does it.

With the long pair the errors fill a parallelogram that is as large in area as with the short pair, but long and thin. In its ends one is far away from the place to which one goes, and other places of the grid are nearer. The coordinates change quickly there: a small step across the thin direction changes both by a lot.
:::

The two pairs are like two keys. With both one can write down every place of the grid. But only one of them opens the lock. And one can make a real lock of this.

I choose a pair of short, nearly perpendicular arrows and tell nobody. From it I make a long, crooked pair with the same grid, and publish it. If you want to send me a secret message, turn it into a place of the grid, using the published pair. Then move away from it a little, by a random error $e$, and send me the point where you are. Everybody may listen.

:::try secret
How do I read the message? How small must your error be, so that I never make a mistake?
+++ A hint
Write the error in my basis, $e = xv + yw$.
+++ Ours
I write your point in my short basis and round. Your point is the place $mv + nw$ plus $e = xv + yw$. So its coordinates are $m + x$ and $n + y$. If $|x|$ and $|y|$ are smaller than $\frac12$, rounding gives $m$ and $n$. As my arrows are nearly perpendicular and none is much shorter than the other, this is so for all errors up to nearly half the length of the shorter arrow. Somebody who rounds in the published basis gets a wrong place nearly always, if the arrows there are long and crooked enough.
:::

In the plane this lock is a toy, for anybody can find short arrows from long ones. *Use the buttons under the grid*: they add one arrow of the long pair to the other or take it away, and the grid remains the same.

:::try shorten
Always take away from the longer arrow the whole multiple of the shorter one that makes it as short as possible, and stop when it does not become shorter. Show that then the shorter of the two is a *shortest* arrow of the whole grid (apart from the arrow $0$).
+++ A hint
At the end let $|v| \le |w|$. Why is $2|v \cdot w| \leq |v|^2$? Here $v \cdot w$ is the sum of the products of the coordinates.
+++ Another hint
Calculate $|av + bw|^2$ for whole numbers $a, b$, and use $|w| \geq |v|$.
+++ Ours
It comes to an end, because the arrows become shorter and there are only finitely many places of a grid within a given distance. At the end neither $w - v$ nor $w + v$ is shorter than $w$. From $|w \pm v|^2 = |w|^2 \pm 2\,v \cdot w + |v|^2 \geq |w|^2$ it follows that $2|v \cdot w| \leq |v|^2$. So for whole numbers $a$ and $b$
$$\begin{aligned} |av + bw|^2 &= a^2|v|^2 + 2ab\,v \cdot w + b^2|w|^2\\ &\geq (a^2 - |ab| + b^2)\,|v|^2 . \end{aligned}$$
The bracket is a whole number. It is $(|a| - |b|)^2 + |ab|$, so it is $0$ only if $a = b = 0$. Otherwise it is at least $1$, and $|av + bw| \geq |v|$.
:::

Joseph-Louis Lagrange and Carl Friedrich Gauss knew this way of calculating. With more than two arrows it does not work so well. In a space with five hundred dimensions nobody knows a quick way to find even nearly the shortest arrow of a grid from a crooked basis. The new locks of the internet live on that: the standard ML-KEM of 2024, which is meant to withstand the quantum computers of the future as well, rests on a problem about such grids. (The lock is built differently there. What is the same is that one hides the error, and that a good basis would find it.)

So a basis is not only a way to say something. *It can be a possession.* Two people look at the same grid, both can name every place of it, and one of them knows something that the other one cannot find out.

:::answer 2
**What does a choice of basis let one say, and what does it hide?** Think of the two keys, of the pins and of the waves. For what does it matter which basis one has?
:::

# Left and right
@ Can one basis be moved into any other?

Now we give up the grid and take all real numbers again. In the plane any two arrows that do not lie on one line are a basis. Take one of them, and move it slowly into another. At each moment the two arrows shall be a basis. So they must never fall onto one line.

:::piece hands
:::

*Pull the arrows $a$ and $b$ to the places of the pale ones, without letting them fall onto one line.* There are three tasks. Do all three work?

:::try twohands
Which of the tasks can be done, and which cannot? Give a reason that excludes all attempts at once.
+++ A hint
Look at the area of the parallelogram on $a$ and $b$, with a sign: positive if one comes from $a$ to $b$ by a turn to the left, of less than half a turn, and negative otherwise.
+++ Ours
To turn both arrows round is easy: turn the whole plane by half a turn. The slanting pair can be reached as well. But $a$ and $b$ cannot be exchanged. The signed area $a_1b_2 - a_2b_1$ changes continuously while the arrows move. At the beginning it is positive, at the end it would be negative. So in between it was $0$, and at this moment the arrows lay on one line.
:::

So there are at least two sorts of bases of the plane, and in space it is the same with the signed volume: two gloves. Are there more than two sorts?

:::try slides
Show that in the space with $n \ge 1$ dimensions there are exactly two sorts. More precisely: every basis can be moved into $e_1, \dots, e_n$ or into $-e_1, e_2, \dots, e_n$, where $e_i$ has a $1$ in the place $i$ and otherwise zeros.
+++ A hint
A *slide* adds a multiple of one arrow to another one. One can do it slowly. Why does the list stay a basis all the time?
+++ Another hint
With slides one can bring the basis to the form $\lambda_1e_1, \dots, \lambda_ne_n$. Two arrows can also be exchanged by slides if one allows a sign. What does one do with two minus signs?
+++ Ours
*Slides.* If one replaces $b_i$ by $b_i + s\,c\,b_j$ with $j \neq i$ and lets $s$ grow from $0$ to $1$, one has a basis at each moment, for one can take $s\,c\,b_j$ away again. Three slides bring $b_i, b_j$ to $b_i, \,b_j + b_i$, then to $-b_j,\, b_j + b_i$, then to $-b_j,\, b_i$. So two arrows can be exchanged if one of them gets a minus sign.

*To the axes.* Some $b_i$ has a first coordinate that is not $0$, since otherwise nothing could reach $e_1$. Bring it to the first place by an exchange. With slides take multiples of it away from the others, until their first coordinates are $0$. Do the same with the second coordinate and the arrows from the second place on, and so on. Now the arrow number $i$ has zeros before the place $i$ and something other than $0$ in it. Begin with the last arrow, which is a multiple of $e_n$, and clear the last coordinate of all others by slides, then the last but one, and so on. The result is $\lambda_1e_1, \dots, \lambda_ne_n$ with no $\lambda_i = 0$.

*To the end.* Let each $\lambda_i$ move to $1$ or $-1$, without passing $0$. If there are two minus signs, turn the plane of the two arrows by half a turn. So at most one minus sign remains, and by another half turn it can be brought to the first place: turn $e_1, -e_i$ by half a turn.

The two last bases cannot be moved into each other, because the signed volume of the one is $1$ and of the other $-1$.
:::

:::law Two sorts of bases
The bases of a real space with $n \geq 1$ dimensions, written in a fixed order, fall into exactly two sorts. Within one sort each can be moved into each other through bases, and never from one sort into the other.
:::

So with each basis one makes an additional choice of which one usually does not think: right or left. There is nothing in the space that prefers one of the two. You cannot explain in a letter to somebody in a far world, using only words like "arrow", "add" and "twice", which of your hands you call the right one. One must show something.

:::try complex
Is there such a choice too if *complex* numbers are the numbers with which one multiplies? Show that all bases can be moved into each other then.
+++ A hint
Let the bases be the columns of the tables $A$ and $B$. The straight way $A + z(B - A)$ may go through a table whose columns are no basis. For how many $z$ can that happen, if $z$ may be any complex number?
+++ Ours
The determinant of $A + z(B - A)$ is a polynomial in $z$. At $z = 0$ and at $z = 1$ it is not $0$, because $A$ and $B$ are bases. So it has only finitely many zeros. In the plane of the numbers $z$ one can go from $0$ to $1$ on a way that avoids finitely many points. Along this way all lists of columns are bases.
:::

On the real line there is no way round a point, and one either stops at it or passes through. In the plane one walks round it. That is the whole difference.

## A choice for all at once

Every straight line through the origin has a basis. Take any arrow on it, other than $0$. Now choose an arrow on *each* line through the origin in the plane, and choose them so that neighbouring lines have neighbouring arrows.

:::try turnline
Turn a line slowly through the origin, and take the arrow along. Show that no choice is continuous for all lines at once.
+++ A hint
After half a turn the line is the same line again.
+++ Ours
Let the line have the angle $\varphi$, and let the chosen arrow on it be $r(\varphi)\,(\cos\varphi, \sin\varphi)$. If the arrow depends continuously on the line, then $r(\varphi)$ is continuous. It is never $0$, so it keeps its sign from $\varphi = 0$ to $\varphi = 180°$. But the lines for $0°$ and for $180°$ are the same line, so the arrows should be the same. At $0°$ the arrow is $r(0)\,(1, 0)$, at $180°$ it is $-r(180°)\,(1, 0)$. So $r(0) = -r(180°)$, and the sign has changed. This is a contradiction.
:::

Each line alone has plenty of bases. It is only that nobody can choose for all of them together. If one cuts all these lines to pieces of the same length and lays them side by side, in the order in which they turn, one gets a band whose end is glued to its beginning upside down. It is the twisted paper ring.

# What all names agree on
@ What can be said without any basis?

A photograph of a flat drawing, taken from the side and from very far away, is the same drawing in another basis. What survives?

:::piece stays
:::

*Pull the tips of the two arrows.* They are the basis, and the whole drawing goes with them. Five things are measured in it. Which numbers change, and which do not?

:::try survive
Which of these make sense in a space of which one knows only that things can be added and multiplied by numbers? The middle between two places. A right angle. "Twice as long." "Parallel." The ratio of two areas in the plane. The curve that belongs to four pins.
+++ Ours
*The middle* of $P$ and $Q$ is $\frac12P + \frac12Q$. That is said with adding and multiplying, so every linear map respects it. *Parallel* means that one arrow is a multiple of the other one, and this makes sense too. *"Twice as long"* makes sense for two parallel arrows, $v = \pm2w$, and for others it does not: the basis can be pulled so that the one becomes longer and the other one shorter. A *right angle* does not survive. The *ratio of two areas* does, because all areas are multiplied by the same number. And the *curve of the pins* does, because it is made by dividing threads: whether one moves the pins first and then draws, or draws first and then moves the curve, the result is the same.
:::

This is why the pins are so useful in practice. To turn, stretch or slant a letter, the computer moves its pins and nothing else.

## Tables

A linear map from a space to itself becomes a table of numbers as soon as one has a basis. In the column $j$ stands the name of the image of $b_j$. In another basis the same map has another table. If the table is $A$ in the first basis, and the columns of the table $P$ are the new basis vectors, written in the old basis, then the new table is $P^{-1}AP$: translate the new names into old ones, apply the map, translate back. So one map has infinitely many tables, unless they all agree.

:::try scalar
Which maps have *the same* table in every basis? Take real numbers and $n \geq 1$ dimensions.
+++ A hint
Try the change of basis that replaces $b_i$ by $2b_i$ and leaves the others alone. What does it do to the entry $a_{ij}$ with $j \neq i$?
+++ Ours
Only the maps that multiply everything by one fixed number $c$. They have this property, for $P^{-1}(c\,1)P = c\,1$, where $1$ is the table that changes nothing.

Conversely let the table be the same always. If one replaces $b_i$ by $2b_i$, the entry $a_{ij}$ is divided by $2$, for $j \neq i$. As it stays the same, it is $0$. So only the diagonal is left. If one exchanges $b_i$ and $b_j$, the entries $a_{ii}$ and $a_{jj}$ change places. So they are equal.
:::

So nearly every table hides something, namely the basis in which it was written, and shows it together with the map. How does one separate the two? One looks for numbers which are calculated from the table and come out the same in every basis. The simplest is the *trace*, the sum of the diagonal.

:::try trace
Show that $P^{-1}AP$ and $A$ have the same trace. Then show that the trace is, apart from a factor, the *only* number that depends linearly on the table and is the same in every basis.
+++ A hint
For the first part compare the traces of $BC$ and $CB$. For the second let $t$ be such a rule, and let $E_{ij}$ be the table with a single $1$, in the row $i$ and the column $j$. Use the two changes of basis from the last task.
+++ Ours
The trace of $BC$ is the sum of all $b_{ij}c_{ji}$, and the trace of $CB$ is the same sum. So $P^{-1}(AP)$ and $(AP)P^{-1} = A$ have the same trace.

Now let $t$ be linear and the same for $A$ and $P^{-1}AP$. For $i \neq j$ replace $b_i$ by $2b_i$. Then $E_{ij}$ becomes $\frac12E_{ij}$. So $t(E_{ij}) = \frac12t(E_{ij})$, and $t(E_{ij}) = 0$. If one exchanges $b_i$ and $b_j$, then $E_{ii}$ becomes $E_{jj}$, so all $t(E_{ii})$ are the same number $k$. As $A = \sum a_{ij}E_{ij}$, we get $t(A) = k\,(a_{11} + \dots + a_{nn})$.
:::

Here one sees a way to ask that goes far beyond tables. One does not ask "what can I calculate?", for that is a lot, and most of it speaks about the basis. One asks "what comes out the same, whoever calculates?" The answer is often very short. Here it is a single number.

:::try noproduct
Somebody wants to define for any two arrows $v, w$ of a real space with at least one dimension a number $\langle v, w\rangle$, linear in $v$ and in $w$, by a rule that gives the same in every basis. Show that the rule can only be $\langle v, w\rangle = 0$.
+++ Ours
To double all vectors of a basis is a change of basis. A pair $v, w$ then has the names that belonged to $\frac12v$ and $\frac12w$. If the rule does not see the basis, it gives $\langle v, w\rangle = \langle\frac12v, \frac12w\rangle = \frac14\langle v, w\rangle$. So the number is $0$.
:::

So no space brings lengths and angles with it. Whoever speaks of a right angle has chosen something, and says so in the best case.

:::read R:dev.lin.bases.matrix.two-tables | What does a matrix know about a map?
There you find how the tables of one map hang together if it leads from one space into another, and how not to confuse $P$ with $P^{-1}$.
:::

## Where names run out

One more thing is hidden, and it is the largest. For the polynomials we had a basis on an endless list, $1, x, x^2, x^3, \dots$ Is there such a list for the continuous functions on the line?

:::try corners
Let $g_a(x) = |x - a|$, for each real number $a$. Show that these functions are independent. Conclude that no list $f_1, f_2, f_3, \dots$ is a basis of the continuous functions.
+++ A hint
Where has a sum $c_1g_{a_1} + \dots + c_ng_{a_n}$ a corner?
+++ Another hint
If there were a listed basis, each $g_a$ would be a combination of the first $N$ members, for some $N$. There are more real numbers $a$ than numbers $N$. And [among $N + 1$ combinations of $N$ functions there is always a relation](A:lin.exchange.steinitz).
+++ Ours
Let $c_1g_{a_1} + \dots + c_ng_{a_n} = 0$ with different $a_i$. At the place $a_1$ all functions except the first are straight in a neighbourhood, but $g_{a_1}$ has a corner, where the slope jumps from $-1$ to $1$. The slope of the sum jumps there by $2c_1$. The sum is $0$ and has no corner, so $c_1 = 0$. In the same way all $c_i$ are $0$.

Suppose that $f_1, f_2, \dots$ is a basis. For each $a$ there is an $N$ so that $g_a$ is a combination of $f_1, \dots, f_N$. For one fixed $N$ this can happen for at most $N$ numbers $a$, because $N + 1$ combinations of $N$ functions always have a relation, and the $g_a$ have none. So all real numbers $a$ would lie in the union of finite sets, one for each $N$. Then they could be written on a list, and that is not possible.
:::

There *is* a basis, by the law that every space has one. But it is longer than every list, and the law does not show it. One does something else in practice. One allows endless sums, and has to say then what it means that such a sum comes to an end. That is no longer a basis in our sense, and other questions begin.

# Your turn
@ Which names would you choose?

In each of these problems much depends on the right name. Look for it before you calculate.

## Four problems

:::try switches
**A formula for every wiring.** Some lamp is governed by $n \ge 1$ switches in any way whatever: for each position of the switches it is decided how brightly the lamp burns. Describe a position by $x_1, \dots, x_n$, where $x_i$ is $1$ if the switch $i$ is on, and otherwise $0$. Show that the brightness is given by exactly one sum of multiples of products of *different* $x_i$, such as $3 + 2x_1 - x_2 + 5x_1x_3$. Which sum belongs to the lamp that burns with the brightness $1$ when an odd number of switches is on, and otherwise not at all?
+++ A hint
How many positions are there, and how many products? Find the numbers in front of the products one after the other, beginning with the position in which all switches are off.
+++ Another hint
For the second question replace each $x_i$ by $y_i = 1 - 2x_i$, which is $1$ or $-1$. What is the product of all $y_i$?
+++ Ours
For a set $S$ of switches let $x_S$ be the product of the $x_i$ with $i$ in $S$, and $x_\varnothing = 1$. In the position in which exactly the switches of $T$ are on, $x_S$ is $1$ if $S$ is contained in $T$, and otherwise $0$. So we need numbers $c_S$ such that for every $T$ the sum of the $c_S$ over all $S$ inside $T$ is the wished brightness at $T$. Go through the sets $T$ by size. For each $T$ the number $c_T$ is the only one that has not been fixed before. So there is exactly one solution.

For the odd lamp: the product of all $y_i = 1 - 2x_i$ is $-1$ if an odd number of switches is on, and otherwise $1$. So the brightness is $\frac12\bigl(1 - (1-2x_1)\cdots(1-2x_n)\bigr)$. Multiplied out, the product $x_S$ gets the number $-\frac12(-2)^{|S|} = (-2)^{|S|-1}$ for each $S \neq \varnothing$. For two switches it is $x_1 + x_2 - 2x_1x_2$. In this basis the odd lamp needs all $2^n - 1$ products. In the basis of the products of the $y_i$ it needs two.
:::

:::try threes
**One step too far.** A polynomial $p$ of degree at most $d$ has the values $p(k) = 3^k$ for $k = 0, 1, \dots, d$. What is $p(d + 1)$?
+++ A hint
What is the left edge of the triangle for the row $1, 3, 9, 27, \dots$?
+++ Ours
The differences of $3^k$ are $3^{k+1} - 3^k = 2 \cdot 3^k$. So each row of the triangle is twice the one above it, and the left edge is $1, 2, 4, 8, \dots$ This says that $3^m = \sum_k 2^k\binom mk$. The polynomial $p$ has the first $d + 1$ of these coordinates and then zeros, because its values agree at $0, \dots, d$. At $d + 1$ only one term is missing, $2^{d+1}\binom{d+1}{d+1}$. So
$$p(d + 1) = 3^{d+1} - 2^{d+1} .$$
For $d = 2$ it is $27 - 8 = 19$: the parabola through $1, 3, 9$ goes on with $19$.
:::

:::try cauchy
**Tame or wild.** Let $f$ be a function on the real numbers with $f(x + y) = f(x) + f(y)$ for all $x$ and $y$. Show: either $f(x) = cx$ for a fixed number $c$, or every circle in the plane, however small, has a point of the graph of $f$ in its inside.
+++ A hint
What is $f(rx)$ for a fraction $r$?
+++ Another hint
If $f$ is not of the form $cx$, there are two points of the graph that do not lie on one line with the origin. What does one reach from them with fractions?
+++ Ours
From the rule one gets $f(nx) = n\,f(x)$ for whole $n$ (with $f(0) = 0$ and $f(-x) = -f(x)$), and then $f(rx) = r\,f(x)$ for each fraction $r$. So $f$ is linear, if one multiplies by fractions.

If $\frac{f(x)}x$ is the same number $c$ for all $x \ne 0$, then $f(x) = cx$. Otherwise there are $u, v \neq 0$ with $\frac{f(u)}u \neq \frac{f(v)}v$. Then the points $U = (u, f(u))$ and $V = (v, f(v))$ do not lie on one line through the origin. So they are a basis of the plane, and the middle of a given circle is $sU + tV$ with real numbers $s, t$. Choose fractions $r, r'$ very near to $s$ and $t$. Then $rU + r'V$ lies in the circle. And this is a point of the graph, namely $\bigl(ru + r'v,\; f(ru + r'v)\bigr)$.

In particular, if $f$ is bounded on some interval, however short, then $f(x) = cx$. The functions that make a ramp out of waves are all of the second kind: for the share of $1$, $p(1) = 1$ but $p(\sqrt2) = 0$.
:::

:::try coins
**Coins on a grid.** Equal round coins are laid with their centres at all places of a grid. They may touch, but not overlap. Which part of the plane can they cover at most, and for which grid?
+++ A hint
How large may the coins be? Which basis of the grid is the right one here?
+++ Another hint
Take the basis $v, w$ at which the shortening stops, with $|v| \leq |w|$ and $2|v \cdot w| \leq |v|^2$. The square of the area of the parallelogram is $|v|^2|w|^2 - (v \cdot w)^2$.
+++ Ours
The coins have at most the radius $\frac12|v|$, where $v$ is a shortest arrow of the grid. There is one coin for each copy of the parallelogram on $v, w$. So the covered part is $\frac{\pi|v|^2}{4F}$, where $F$ is the area of the parallelogram. With the basis from the hint
$$F^2 = |v|^2|w|^2 - (v \cdot w)^2 \geq |v|^4 - \tfrac14|v|^4 = \tfrac34|v|^4 .$$
So $F \geq \frac{\sqrt3}2|v|^2$, and the covered part is at most $\frac{\pi}{2\sqrt3} = 0.9069\dots$ It is reached exactly if $|w| = |v|$ and $2|v \cdot w| = |v|^2$. This means that $v$ and $w$ or $v$ and $-w$ are two sides of a triangle with equal sides. It is the pattern in which each coin touches six others.
:::

Axel Thue and, with a complete proof, László Fejes Tóth showed that no other arrangement of equal coins covers more either, on a grid or not.

## Still open

**Columns and rows.** Somebody gives you $n$ bases of a space with $n$ dimensions. Each basis has $n$ vectors. Write each basis into a row of a table with $n$ rows and $n$ columns, in any order that you like. Can one always choose the orders so that every *column* is a basis too? Gian-Carlo Rota conjectured that it is so, in 1989. Nobody has found a counterexample. It is known for many $n$, for instance over the real numbers whenever $n + 1$ or $n - 1$ is an odd prime number. In December 2026 Eren Ercan has announced it for the case that $n$ is a prime $p$ and that one calculates modulo $p$. In general it is open.

**Short arrows.** Is there a quick way to find short arrows in a grid with many dimensions? Nobody knows one, and nobody has proved that there is none. In April 2024 Yilei Chen published a method for quantum computers that would have touched the new locks. A few days later two readers found an error in it, independently of each other, and Chen withdrew the claim.

:::answer 3
**What does a choice of basis let one say, and what does it hide?** Answer for the last time. Say what every basis can do, what only a good one can do, and which statements do not need any.
:::

:::ours
**Our answer.** A basis gives everything in a space exactly one name, made of finitely many numbers. Names are added and multiplied number by number, and so one can calculate. A linear map may have any values on a basis, and these decide it. That is a tool even if nobody can show the basis: it makes a ramp out of two waves, and an area that proves that a rectangle does not consist of squares.

All bases tell the whole truth, but each shows something else without effort. The pins show the shape of a curve, the powers its beginning, and the numbers $\binom xk$ whether the values are whole. For a grid a short basis finds the nearest place, and a long one with the same grid does not. In high dimensions nobody knows how to get quickly from the long one to the short one, so a good basis can be a secret.

What a basis hides is that it was chosen. The numbers in a name or in a table speak about the thing and the basis together. About the thing alone speaks only what comes out the same in every basis: middles, parallels, ratios of areas, the trace of a map. Lengths and right angles are not among them. Even right and left are a choice: the bases of a real space fall into two sorts, and nothing in the space prefers one of them. And it can happen that everything has a basis, each line for itself, and that no continuous choice can be made for all of them.
:::

:::found
- How a curve is drawn from four pins, and why the halves of the curve have pins that are already there
- Why $1, 2, 4, 8, 16$ may be followed by $31$, and how one sees from the coordinates whether a polynomial has whole values
- The ramp $x$ as a sum of two periodic functions, and $x^n$ as a sum of $n + 1$ but not of $n$
- Why a rectangle whose sides do not have the ratio of two whole numbers cannot be cut into finitely many squares
- How the shortest arrow of a grid in the plane is found, and why a crooked basis can be a public lock
- Two sorts of bases with real numbers, and only one with complex numbers
- The only linear number that all tables of a map have in common
- Why no list is a basis of the continuous functions
:::
