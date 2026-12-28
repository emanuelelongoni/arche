title: All places alike
question: What can a rule do that treats all places alike?
design: fourier-series
needs: complex numbers as turns of the plane, integrals of continuous functions, uniform convergence, remainders
colour: #006b57
form: chapters

# Join the midpoints
@ What comes out if everybody does the same?

Mark five points on a sheet of paper, anywhere, and join them in a ring. The lines may cross. Now mark the midpoint of each side, and join the midpoints in the same order. Forget the old ring and do it again. The rings become small quickly, so look at them through a magnifying glass that always makes them equally large.

:::piece midpoints
:::

*Press the button until nothing new happens. Then pull the five points into another mess, and begin again.*

:::try see
What do you find at the end? Try to say exactly what is regular about it, and what is not.
+++ A hint
Its sides need not have the same length, nor its angles the same size. Compare directions. Look at a side and at the diagonal that does not touch it.
+++ Ours
At the end there is a ring without crossings, bulging outwards, and it seems to lie on an oval. Each diagonal is parallel to the side opposite. In a regular pentagon this is so as well. It looks like a regular pentagon that lies on a table and is seen from the side.

Another start gives another oval, long or round, tilted in another way. But it is always a pentagon seen from the side. The chaos at the beginning has left hardly a trace. (There are starts that behave differently. One of them is a regular star.)
:::

Five points are a little too many to be understood at once. Begin with fewer.

:::try three
Do the same with three points. And show, for any number of points, that the centre of gravity, the average of all of them, never moves.
+++ Ours
The midpoints of a triangle make a triangle of the same form, half as large and upside down: each new side is parallel to an old one and half as long. So nothing happens except that it shrinks.

In the average of all the midpoints, each old point is counted twice with the weight one half. So it is the average of the old points. The rings shrink towards this point.
:::

:::try four
And with four points?
+++ A hint
Draw a diagonal of the first ring. Two of the new sides have something to do with it.
+++ Another hint
Now begin with a parallelogram, and put its centre at the point $0$. What are the midpoints of the midpoints?
+++ Ours
A side of the new ring joins the midpoints of two neighbouring sides, so it is parallel to a diagonal and half as long. The opposite new side is parallel to the same diagonal, and also half as long. So *after one step there is a parallelogram*, whatever the four points were. That is the theorem of Pierre Varignon.

From then on nothing new happens. Let the parallelogram have the corners $p, q, -p, -q$. Its midpoints are $\frac{p+q}2, \frac{q-p}2, -\frac{p+q}2, \frac{p-q}2$, and the midpoints of these are $\frac q2, -\frac p2, -\frac q2, \frac p2$. This is the parallelogram again, half as large.
:::

Three points remain what they are, four points are tamed in a single step, and five need some patience. Whoever has a drawing with six or seven points will find that these too lie on an oval in the end, only later.

The midpoints are not the secret. Let each point move a third of the way to its neighbour, or let each point be replaced by the average of itself and the two beside it. Again an oval appears. What these rules share is that *no place is special*. Whoever stands at one of the points does exactly what everybody else does.

:::law A rule that treats all places alike
Let $z_0, z_1, \dots, z_{n-1}$ stand in a ring, so that $z_0$ follows on $z_{n-1}$. The rule has $n$ fixed numbers $a_0, \dots, a_{n-1}$, and it replaces every $z_j$ at the same time by
$$w_j = a_0 z_j + a_1 z_{j+1} + \cdots + a_{n-1} z_{j+n-1}.$$
:::

For the midpoints $a_0 = a_1 = \frac12$, and the others are $0$. Such rules are everywhere. A camera that is out of focus replaces each point of the picture by an average of the points around it, and it does so in the same way in every corner. A hall adds to each moment of the music what was played a little earlier, at every moment with the same delays. Warmth flows from each place of a wire to its neighbours, by the same law in all places.

:::answer 0
A first answer, however rough. **What can a rule do that treats all places alike?**
:::

# Five figures
@ Which figures does such a rule leave as they are?

A triangle keeps its form when its midpoints are joined, and so does a regular pentagon. If we knew all the figures of this kind, we might understand the others. So let us look for them.

Take the plane as the plane of complex numbers. Then the points can be added and multiplied, and to multiply by a number is to turn and to stretch about $0$. The simplest rule of all is the one that only passes the places on: $w_j = z_{j+1}$. Which rings are only turned and stretched by it? We want
$$z_{j+1} = \lambda z_j$$
for all $j$ with the same number $\lambda$. After five steps we are back at the beginning, so $\lambda^5 = 1$, unless all points are $0$. There are five such numbers. With $\omega = e^{2\pi i/5}$, the turn by a fifth, they are $1, \omega, \omega^2, \omega^3, \omega^4$.

So there are five **pure figures**. For $k = 0, 1, 2, 3, 4$ the figure number $k$ has the points
$$1,\ \omega^k,\ \omega^{2k},\ \omega^{3k},\ \omega^{4k}.$$
Number $1$ is the regular pentagon, run through against the clock, and number $4$ is the pentagon run through with the clock. Numbers $2$ and $3$ are the star, in the two directions. And for number $0$ all five points lie on one spot.

:::try factor
Show that *every* rule that treats all places alike only turns and stretches the pure figures. What is the factor for the figure $k$? And what is it for the midpoints?
+++ A hint
Put $z_j = \omega^{jk}$ into the rule, and take out what does not depend on the $a$'s.
+++ Ours
$$w_j = \sum_m a_m\,\omega^{(j+m)k} = \Bigl(\sum_m a_m\,\omega^{mk}\Bigr)\,\omega^{jk}.$$
So the figure $k$ is multiplied by the number $\hat a(k) = \sum_m a_m\,\omega^{mk}$, the same for all its points.

For the midpoints it is $\frac{1+\omega^k}2$, the point halfway between $1$ and $\omega^k$ on the circle. Its size is $\left|\cos\frac{\pi k}5\right|$. That is $1$ for the spot, $0.809\ldots$ for the two pentagons, and $0.309\ldots$ for the two stars.
:::

The pentagons lose a fifth in each step, and the stars more than two thirds. That smells of an explanation. Something of each pure figure might be hidden in every ring, and the stars die first.

:::piece mix
:::

*Pull the four arrows. Each says how large its pure figure is, and how it is turned. (The spot, number $0$, stays in the middle.) The large ring is their sum, point by point. Then let the midpoints work.*

:::law Five figures are enough
Every ring of five points is a sum of the five pure figures, in exactly one way:
$$z_j = c_0 + c_1\omega^j + c_2\omega^{2j} + c_3\omega^{3j} + c_4\omega^{4j}.$$
The shares are
$$c_k = \tfrac15\sum_{j=0}^4 z_j\,\omega^{-kj}.$$
:::

:::try shares
Prove it. First add up the five points of one pure figure.
+++ A hint
Let $s = 1 + \omega^k + \omega^{2k} + \omega^{3k} + \omega^{4k}$. What is $\omega^k s$?
+++ Another hint
If $z$ is a sum of pure figures, put it into the formula for $c_k$. And if $z$ is any ring, put the formula for the shares into the sum.
+++ Ours
Multiplied by $\omega^k$, the sum $s$ only changes the order of its terms. So $\omega^k s = s$, and for $k = 1, 2, 3, 4$ this gives $s = 0$. For $k = 0$ it is $5$. The same holds for every whole number $k$ that is not a multiple of $5$, or that is one.

*At most one way.* Let $z_j = \sum_l c_l\,\omega^{lj}$. Then $\frac15\sum_j z_j\,\omega^{-kj} = \sum_l c_l\cdot\frac15\sum_j\omega^{(l-k)j}$. All the inner sums are $0$, except the one for $l = k$, which is $5$. What remains is $c_k$.

*And it always works.* Take the $c_k$ from the formula. Then
$$\sum_k c_k\,\omega^{kj} = \sum_m z_m\cdot\frac15\sum_k \omega^{k(j-m)} = z_j,$$
because again only $m = j$ survives.
:::

To find the share of a figure, one turns the points back, each by the amount that this figure would have turned it forward, and takes the average. What belongs to the figure lies on one heap, and everything else cancels.

Nothing in this depended on the number five. For $n$ points take $\omega = e^{2\pi i/n}$, and there are $n$ pure figures.

:::try oval
Explain now what happens with the midpoints of five points. Put the centre of gravity at $0$. Why a pentagon seen from the side, and why does it always lie on the same oval, apart from the size?
+++ A hint
What is left when the stars are gone? And what does the map $z \mapsto c_1 z + c_4\bar z$ do to a circle?
+++ Another hint
Write the factor $\frac{1+\omega}2$ as a size and a turn. For $\frac{1+\omega^4}2$ the turn goes the other way.
+++ Ours
The centre of gravity is $c_0$, so $c_0 = 0$. After $m$ steps the shares of the stars have been multiplied by $(0.309\ldots)^m$ in size, those of the pentagons by $(0.809\ldots)^m$. After ten steps, compared with the pentagons, the stars are $15{,}000$ times weaker than at the beginning. So unless $c_1 = c_4 = 0$, soon only this is visible:
$$c_1\omega^j + c_4\omega^{-j}.$$
These are the images of the five corners $\omega^j$ of a regular pentagon under the map $z \mapsto c_1 z + c_4\bar z$. The map takes sums to sums, so it takes parallel lines to parallel lines and a circle to an ellipse. *That* is a pentagon seen from the side.

And the factors are $\frac{1+\omega}2 = \cos\frac\pi5\,e^{i\pi/5}$ and $\frac{1+\omega^4}2 = \cos\frac\pi5\,e^{-i\pi/5}$. So after $m$ steps we see, up to the size,
$$c_1 e^{i\pi m/5}\,\omega^j + c_4 e^{-i\pi m/5}\,\omega^{-j}.$$
These are the images of the points $e^{i\pi m/5}\omega^j$, and they lie on the unit circle too. So the points walk along one and the same ellipse. It was fixed when you made the first five marks.
:::

If $c_1$ and $c_4$ have the same size, the ellipse is flattened to a line. If both are $0$, the star has its turn. Gaston Darboux wrote about such rings of midpoints in 1878. They need no luck and no fine measurement. A crowd in which everybody does the same has only five independent moods, and the slowest to fade is the one that you see.

:::read R:dev.lin.invariant.lines.ten-times | Which lines does a map keep?
The same question for any linear map. It need not have enough pure directions, and there one sees what we owe to the ring.
:::

# Taking a figure away
@ Can a rule remove something for good?

Here is a triangle of any form. On each side stands an equilateral triangle, outwards. Join the three centres.

:::piece napoleon
:::

*Pull the corners about.* The triangle of the centres is always equilateral. The theorem carries the name of Napoleon. It was set in an examination in Dublin in 1820, and when it was printed as a riddle in an English almanac for 1825, he was not mentioned.

There are many proofs, with angles and with turns. We ask instead what kind of statement this is. Everybody does the same: each corner looks at its neighbour and names a third point. So it is a rule that treats three places alike, and it has three factors.

:::try napoleon
Let $\omega = e^{2\pi i/3}$, and let the triangle $z_0, z_1, z_2$ run against the clock. Show that the three centres form an equilateral triangle.
+++ A hint
What must be true of the shares $c_1$ and $c_2$ if a triangle is equilateral?
+++ Another hint
The centre $w$ of the triangle outside the side from $z_0$ to $z_1$ has a simple property: turned about $w$ by a third of a full turn, with the clock, $z_0$ falls on $z_1$. Write this as an equation.
+++ Ours
The pure figures $1$ and $2$ are the equilateral triangle, against the clock and with it. So a triangle is equilateral if $c_1$ or $c_2$ is $0$, and the other is not.

The outside of a triangle that runs against the clock is on the right of each side. Seen from the centre $w$ of the outer triangle, the way from $z_0$ to $z_1$ is a third of a turn, *against* the clock if the centre is on the left and *with* the clock if it is on the right. So it is with the clock:
$$\begin{aligned}z_1 - w &= \omega^{-1}(z_0 - w) = \omega^2(z_0 - w),\\ w &= \frac{z_1 - \omega^2 z_0}{1-\omega^2}.\end{aligned}$$
This rule has the factor $\frac{\omega^k - \omega^2}{1 - \omega^2}$ for the figure $k$. For $k = 2$ it is $0$. So the second share is removed, and the figure $1$ remains, equilateral. Its factor $\frac{\omega-\omega^2}{1-\omega^2}$ has the size $1$, and its share is not $0$. (If $c_1$ were $0$, the triangle would run with the clock.)
:::

The last remark in brackets deserves a look. Call the area of a ring positive if it runs against the clock and negative if it runs with the clock.

:::try areas
Take also the triangles on the *inner* sides. Their centres form an equilateral triangle too. Show that the area of the outer one minus the area of the inner one is the area of the triangle with which you began.
+++ A hint
The area of a triangle $z_0, z_1, z_2$ is $\frac12\sum_j\operatorname{Im}(\bar z_j z_{j+1})$. Put in the shares. Most products cancel.
+++ Another hint
An equilateral triangle whose corners are at the distance $r$ from its centre has the area $\frac{3\sqrt3}4 r^2$.
+++ Ours
With $z_j = c_0 + c_1\omega^j + c_2\omega^{2j}$ the sum $\sum_j\bar z_j z_{j+1}$ becomes $\sum_{k,l}\bar c_k c_l\,\omega^l\sum_j\omega^{(l-k)j}$, and only $k = l$ remains: it is $3\sum_k|c_k|^2\omega^k$. The imaginary parts of $1, \omega, \omega^2$ are $0, \frac{\sqrt3}2, -\frac{\sqrt3}2$. So
$$\text{area} = \frac{3\sqrt3}4\left(|c_1|^2 - |c_2|^2\right).$$
Outside, the rule removes $c_2$ and keeps the size of $c_1$. So the outer triangle has the area $\frac{3\sqrt3}4|c_1|^2$. Inside, by symmetry, it is the other way round, with the area $\frac{3\sqrt3}4|c_2|^2$, taken as a size. The difference is the area of the triangle.
:::

So the two triangles of Napoleon are not constructed *on* the triangle. They were in it. Every triangle is a sum of two equilateral ones that run against each other, and the outer and the inner construction each show one of them.

Now we can make such theorems. For $n$ points the rule
$$w_j = \frac{z_{j+1} - \omega^k z_j}{1 - \omega^k}$$
removes the figure $k$ and leaves $c_0$ alone. Its geometry is as before: $w_j$ is the point about which a turn by $k$ steps of $\frac{360°}n$ takes $z_j$ to $z_{j+1}$. One puts an isosceles triangle on each side, and takes its tip.

:::law Everything but one
Begin with a ring of $n \ge 3$ points. Put isosceles triangles on its sides with the angle $k\cdot\frac{360°}n$ at the tip, and pass to the ring of the tips. Do this once for each $k = 2, 3, \dots, n-1$, *in any order*. Then the ring is a regular $n$-gon, or all its points lie on one spot.
:::

(An angle above $180°$ means that the triangle stands on the other side, and for $180°$ the tip is the midpoint. If $c_1 = 0$, all points end on one spot.) Karel Petr published this in 1905. Jesse Douglas and Bernhard Neumann found it again around 1940.

:::try square
Prove it. And say what it means for four points: which two steps turn four points anywhere into a square?
+++ A hint
What do two rules, one after the other, do to a share?
+++ Ours
Two rules, one after the other, multiply each share by the product of the two factors. So the order does not matter. The step for $k$ puts the factor $0$ to the share $k$. After all steps only $c_0$ and $c_1$ remain, and $c_0 + c_1\omega^j$ is a regular $n$-gon round $c_0$.

For $n = 4$ there are the steps $k = 2$ and $k = 3$. For $k = 2$ one takes the midpoints. For $k = 3$ the angle at the tip is $270°$, that is, a right angle on the other side, and the tip is the centre of a square that stands on the side. So: *walk round the ring, draw a square on each side, always on the right, and join the four centres. The midpoints of this ring are the corners of a square.* And one may take the midpoints first and the squares afterwards. The ring is another one on the way, and the same at the end.
:::

What has been removed is gone. That can be felt with a pencil.

:::try back
Somebody has drawn a ring, marked the midpoints and erased the ring. Can you find it again if there were five points? And if there were four?
+++ A hint
Let $m_0, \dots, m_4$ be the midpoints. Add and subtract them in turn.
+++ Another hint
For which $n$ has the midpoint rule a factor $0$?
+++ Ours
For five points $m_0 - m_1 + m_2 - m_3 + m_4 = z_0$, because $m_j = \frac{z_j + z_{j+1}}2$ and everything else cancels. So the ring can be found, and there is only one.

For four points the factor of $k = 2$ is $\frac{1+\omega^2}2 = 0$. The figure number $2$ is $1, -1, 1, -1$, and all its midpoints are $0$. It may be added to the ring in any size, and the midpoints do not notice. So there are infinitely many rings. In the same way it can be done for every odd $n$ and for no even one: $1 + \omega^k = 0$ needs $k = \frac n2$.
:::

:::law The list of factors
Each rule for $n$ places is known by its $n$ factors, and *any* $n$ numbers are the factors of exactly one rule. A rule can be undone if and only if none of its factors is $0$.
:::

:::try undo
Prove it. Find the numbers $a_m$ from the factors.
+++ A hint
The factors $\hat a(k) = \sum_m a_m\,\omega^{mk}$ look like a ring that is put together from pure figures.
+++ Ours
In $\hat a(k) = \sum_m a_m\,\omega^{mk}$ read $k$ as the place and the $a_m$ as the shares. By the law of the pure figures there is exactly one choice for every list of values: $a_m = \frac1n\sum_k\hat a(k)\,\omega^{-mk}$.

If no factor is $0$, take the rule with the factors $\frac1{\hat a(k)}$. One after the other they multiply every share by $1$. If a factor is $0$, two different rings, the figure $k$ and the ring of zeros, have the same image, and nobody can tell them apart afterwards.
:::

:::answer 1
**What can a rule do that treats all places alike?** For rings of $n$ points you can now say it completely.
:::

# A picture out of focus
@ What becomes invisible?

A thin wire is bent into a ring, and it is not equally bright everywhere. A camera out of focus looks at it. It sees at each place the average brightness of the arc of length $\ell$ around this place. The whole ring has the length $1$.

:::piece blur
:::

*Choose a pattern, and change the length of the arc.* With more blur one expects less to be seen, and mostly it is so. But a pattern with three crests disappears completely at $\ell = \frac13$. At $\ell = \frac12$ it is there again, with light and dark exchanged.

:::try vanish
A pattern has $n$ equal crests, spread evenly over the ring. At which lengths $\ell < 1$ does it become an even grey?
+++ Ours
If the arc covers whole crests, that is, if $n\ell$ is a whole number, the average is the same at every place. So surely at $\ell = \frac1n, \frac2n, \dots$

For a crest of any form nothing more can be said. For the simplest form, the cosine, it happens only then, as we shall soon see from a formula.
:::

Again all places are treated alike. But now there are not five places in the ring. There are infinitely many, and no next one. We count the places by a number $x$, and $x + 1$ is the same place as $x$. A pattern is a continuous function $f$ with $f(x+1) = f(x)$. We allow complex values, because this makes the pure patterns simple. And we must find them anew.

For five points, one step onwards was enough to find them. Here one can go on by any amount $a$. Which patterns are only multiplied by a number, whatever the $a$?

:::law The pure patterns
Let $f$ be continuous with $f(x+1) = f(x)$, and not $0$ everywhere. Suppose that for each $a$ there is a number $c(a)$ with $f(x+a) = c(a)\,f(x)$ for all $x$. Then
$$f(x) = C\,e^{2\pi inx}$$
for a whole number $n$ and a number $C$.
:::

:::try pure
Prove it. The equation says nothing about slopes, and yet $f$ must have one.
+++ A hint
To get slopes from continuity, take an area. Choose $b$ so that $J = \int_0^b f(t)\,dt$ is not $0$, and calculate $\int_0^b f(x+t)\,dt$ in two ways.
+++ Another hint
Now you know that $c$ has a slope. What does $c(x+y) = c(x)\,c(y)$ say about it?
+++ Ours
There is a $b$ with $J \ne 0$, for otherwise the area up to $b$ would always be $0$, and so would its slope $f(b)$.

Now $\int_0^b f(x+t)\,dt = c(x)\,J$. The left side is $\int_x^{x+b}f$, and this has a slope with respect to $x$, because $f$ is continuous. So $c$ has a slope everywhere.

Go on by $x$ and then by $y$: $c(x+y) = c(x)\,c(y)$, since $f$ is not $0$ somewhere. Take the slope in $y$ at $y = 0$: $c'(x) = c'(0)\,c(x)$. And $c(0) = 1$. So $c(x) = e^{\gamma x}$ with $\gamma = c'(0)$. From $f(x) = c(x)\,f(0)$ we get $f(x) = C\,e^{\gamma x}$. The ring closes: $e^\gamma = 1$, and so $\gamma = 2\pi in$.
:::

We write $e_n(x) = e^{2\pi inx}$. While $x$ goes once round the ring, $e_n(x)$ goes $n$ times round the circle, backwards if $n$ is negative. Its real part is $\cos 2\pi nx$, a pattern with $n$ crests. There is one pure pattern for each whole number.

:::try camera
What does the camera do to $e_n$?
+++ A hint
For $n \ne 0$ the average is $\frac1\ell\int_{x-\ell/2}^{x+\ell/2}e^{2\pi int}\,dt$.
+++ Ours
$$\frac1\ell\cdot\frac{e^{2\pi in(x+\ell/2)} - e^{2\pi in(x-\ell/2)}}{2\pi in} = \frac{\sin\pi n\ell}{\pi n\ell}\;e_n(x).$$
So the factor of $e_n$ is $\frac{\sin\pi n\ell}{\pi n\ell}$, and for $n = 0$ it is $1$. It is $0$ exactly if $n\ell$ is a whole number other than $0$. For $n = 3$ and $\ell = \frac12$ it is $\frac{\sin(3\pi/2)}{3\pi/2} = -0.212\ldots$, and the minus sign has exchanged light and dark.
:::

The shares are found as before. Turn each place back by the amount by which the pure pattern has turned it forward, and take the average over the ring:
$$c_n = \int_0^1 f(x)\,e^{-2\pi inx}\,dx.$$
If $f$ is a finite sum of pure patterns, this gives its shares, because $\int_0^1 e_m(x)\,dx = 0$ for $m \ne 0$. And if $f$ is any pattern, the formula makes sense all the same.

:::try through
Let $g$ be the picture that the camera makes of $f$. Show that the share of $e_n$ in $g$ is the share of $e_n$ in $f$, multiplied by the factor of the camera. (Do not assume that $f$ is a sum of pure patterns.)
+++ A hint
$g(x) = \frac1\ell\int_{-\ell/2}^{\ell/2}f(x+t)\,dt$. In the share of $g$ stand two integrals, and for continuous functions their order does not matter.
+++ Ours
We take the integral over $x$ first. For a fixed $t$, put $x - t$ in the place of $x$, which only moves the point where the round begins:
$$\int_0^1 f(x+t)\,e^{-2\pi inx}\,dx = e^{2\pi int}\,c_n.$$
Now take the average over $t$. The share of $g$ is
$$\frac1\ell\int_{-\ell/2}^{\ell/2}e^{2\pi int}\,dt\cdot c_n.$$ The factor in front of $c_n$ is $\frac{\sin\pi n\ell}{\pi n\ell}$.
:::

And now a question that somebody with a spoilt photograph will ask. *Can the true picture be found from the blurred one?*

With $\ell = \frac13$ it cannot. The three crests leave no trace, and nobody can say whether they were there. In the same way every fraction $\ell = \frac pq$ hides the pattern with $q$ crests. But take $\ell = \frac1{\sqrt2}$, which covers more than two thirds of the ring. Then $n\ell$ is never a whole number, and no factor is $0$. From the shares of the blurred picture one gets all shares of the true one, by division.

For five points this would be the end of the story. Here a doubt remains. Suppose that two different patterns had the same shares, all of them. Then their difference would be a pattern $h$ that is not $0$, and yet all its shares are $0$. It would hide from every pure pattern, and the camera could swallow it without a sign. For five points there were five shares, and they were enough because five is five. Here there are infinitely many shares. But take away one of the pure patterns, say $e_1$. Infinitely many are left, and yet they are *not* enough. For $e_1$ itself is not $0$, and none of the others finds anything in it. So the mere number says nothing.

# Can anything hide?
@ Are there enough pure patterns?

The doubt is not idle. Here is another infinite family of measurements. Take a continuous function on the half line $x \ge 0$, and measure it with all powers: with $1$, with $x$, with $x^2$, and so on, each time by the area $\int_0^\infty x^n f(x)\,dx$. That seems to leave no way out.

:::try hidden
Let $f(x) = e^{-s}\sin s$ with $s = \sqrt[4]x$. Show that $\int_0^\infty x^n f(x)\,dx = 0$ for *every* $n = 0, 1, 2, \dots$
+++ A hint
Put $x = s^4$. The sine is an imaginary part.
+++ Another hint
$\int_0^\infty s^m e^{-\beta s}\,ds = \frac{m!}{\beta^{m+1}}$ also holds for a complex $\beta$ with a positive real part, by parts as usual. And what is $(1-i)^4$?
+++ Ours
With $dx = 4s^3\,ds$ the area is the imaginary part of
$$4\int_0^\infty s^{4n+3}\,e^{-(1-i)s}\,ds = \frac{4\,(4n+3)!}{(1-i)^{4n+4}}.$$
Now $(1-i)^2 = -2i$ and $(1-i)^4 = -4$. So the denominator is $(-4)^{n+1}$, a real number. The imaginary part is $0$.
:::

This function is not $0$, and it hides from infinitely many measurements at once. So whether something can hide from the waves on the ring is a serious question.

Suppose that $h$ is a pattern all of whose shares are $0$. We look for a rule that shows it nevertheless. The rule should have two properties that seem to contradict each other. It should be made of finitely many pure patterns, so that it is blind to $h$. And it should do *nearly nothing*, so that every pattern, $h$ included, comes out almost as it went in. If there are such rules, then $h$ is almost $0$, as nearly as we like, and we are done.

A rule that does nearly nothing is an average over very near places. So we need a weight that is large near $0$, small elsewhere, and a finite sum of pure patterns. Begin with $\cos^2\pi t$. It is $1$ at $t = 0$ and $0$ on the opposite side of the ring, and it equals $\frac{1 + \cos 2\pi t}2$. Then take a high power of it.

:::piece detector
:::

*Raise the power $N$. The hill becomes narrow, and the average follows the pattern more and more closely.* The bars below are the factors of the rule. They have a familiar form.

:::try pascal
Write $\cos^{2N}\pi t$ as a sum of pure patterns. By which number must one divide so that the average weight is $1$? And what are the factors of the rule then?
+++ A hint
$\cos\pi t = \frac12(e^{i\pi t} + e^{-i\pi t})$, and multiply out.
+++ Ours
$$\cos^{2N}\pi t = \frac1{4^N}\sum_{n=-N}^{N}\binom{2N}{N+n}e_n(t).$$
The term with $n = 0$ is the average, $\binom{2N}N/4^N$. Divide by it, and the weight is
$$\begin{aligned}d_N(t) &= \sum_{n=-N}^N q_n\,e_n(t),\\ q_n &= \binom{2N}{N+n}\Big/\binom{2N}N.\end{aligned}$$
The rule replaces $f$ by $\int_0^1 d_N(t)\,f(x-t)\,dt$. As with the camera, its factor for $e_n$ is the share of $e_n$ in the weight, $q_n$. These are the numbers in a row of Pascal's triangle, divided by the one in the middle. For $|n| > N$ the factor is $0$.
:::

:::try narrow
Show that the rule does nearly nothing: for every continuous $f$ the averages $\int_0^1 d_N(t)\,f(x-t)\,dt$ tend to $f(x)$ as $N$ grows, for all $x$ at one pace.
+++ A hint
How much weight lies outside the arc from $-\delta$ to $\delta$? There $\cos^2\pi t$ is at most $\cos^2\pi\delta < 1$. But we have divided by a small number.
+++ Another hint
The $2N+1$ numbers $\binom{2N}0, \dots, \binom{2N}{2N}$ add up to $4^N$, and the one in the middle is the largest.
+++ Ours
The largest of $2N+1$ numbers with the sum $4^N$ is at least $\frac{4^N}{2N+1}$. So we have divided by at least $\frac1{2N+1}$, and outside the arc the weight is at most $(2N+1)\,q^N$ with $q = \cos^2\pi\delta < 1$. This tends to $0$.

Let $\varepsilon > 0$, and let $|f| \le M$. A continuous function on the ring changes by less than $\varepsilon$ if one goes less than some $\delta$ onwards, with the same $\delta$ at every place. The weights are nowhere negative, and their average is $1$. So
$$\left|\int_0^1 d_N(t)\,\bigl(f(x-t) - f(x)\bigr)\,dt\right| \le \varepsilon + 2M\,(2N+1)\,q^N,$$
and for large $N$ this is below $2\varepsilon$, whatever the $x$.
:::

:::law Nothing hides
If all shares of a continuous pattern are $0$, the pattern is $0$. So two continuous patterns with the same shares are equal.
Moreover every continuous pattern is approached as closely as one likes, everywhere at once, by finite sums $\sum c_n\,q_n\,e_n$ of pure patterns.
:::

*Proof.* The average of $f$ with the weight $d_N$ is
$$\int_0^1 d_N(t)\,f(x-t)\,dt = \sum_{n=-N}^N q_n\int_0^1 e_n(t)\,f(x-t)\,dt = \sum_{n=-N}^N q_n\,c_n\,e_n(x).$$
(Put $t = x - s$ in the last integral.) If all $c_n$ are $0$, all these averages are $0$. But they tend to $f$. $\square$

Do not ask for more than this says. We have not shown that $\sum c_n e_n(x)$, without the numbers $q_n$, tends to $f(x)$. For some continuous patterns it does not. For many it does.

:::try sum
Suppose that the sizes $|c_n|$ have a finite sum. Show that then $f(x) = \sum_n c_n\,e_n(x)$ for every $x$.
+++ A hint
The sum is some continuous pattern $g$. Which shares has it?
+++ Ours
What the sum lacks after the terms with $|n| \le N$ is at most the rest of the sum of the sizes, for all $x$ at once. So the partial sums settle at one pace, their limit $g$ is continuous, and its shares may be calculated term by term. They are the $c_n$. So $f$ and $g$ have the same shares, and nothing hides: $f = g$.
:::

Now the camera. If $\ell$ lies between $0$ and $1$, then $n\ell$ is a whole number for some $n \ne 0$ exactly if $\ell$ is a fraction.

:::law The camera
The pattern on the ring can be found from its averages over all arcs of the length $\ell < 1$ if and only if $\ell$ is irrational.
:::

An arc of the length $\frac1{1000}$ gives a sharp picture, and something may be missing from it. An arc of the length $\frac1{\sqrt2}$ gives a grey smear, and the smear contains everything.

:::read R:dev.lin.nearest.shadow.stick-and-table | How is the shadow of a vector computed?
The shares are shadows. The pure patterns stand at right angles to each other, if the average of a product is taken for the product of two arrows.
:::

# Always the same turn
@ What is left if a rule takes away everything but the average?

Double, and write down the first digit: $1, 2, 4, 8,$ $1, 3, 6,$ $1, 2, 5,$ $1, 2, 4, 8,$ $1, 3, 6,$ $1, 2, 5, \dots$ It looks as if the ten digits were repeated for ever. They are not. And there is no $7$ and no $9$ in sight.

:::try seven
Does a power of $2$ ever begin with $7$? And guess: how many of the first thousand powers begin with $1$?
+++ A hint
One need not calculate all digits. Keep the first six or so, and double.
+++ Ours
The first one that begins with $7$ is $2^{46} = 70{,}368{,}744{,}177{,}664$. The first that begins with $9$ is $2^{53}$.

Of the powers from $2^0$ to $2^{999}$, exactly $301$ begin with $1$. Whoever expects a ninth of them is far off.
:::

Where is the ring? The first digit of $y$ does not change if $y$ is multiplied by $10$. So take the logarithm to the base $10$, and forget the whole part. Then the numbers from $1$ to $10$ are bent into a ring of length $1$, with $10$ at the same place as $1$. To double is to go on by $\alpha = \log_{10}2 = 0.30103\ldots$, always by the same amount. A number begins with $1$ if its place lies on the arc from $\log_{10}1 = 0$ to $\log_{10}2$.

:::piece turns
:::

*Let it walk.* The arcs of the nine digits have different lengths, and it seems that each arc receives its due, the same share of the steps as its share of the ring. If the turn is $\frac3{10}$ instead, only ten places are ever visited.

The average over the first $N$ steps from the place $x$ is
$$\frac1N\Bigl(f(x) + f(x+\alpha) + f(x+2\alpha) + \cdots + f(x+(N-1)\alpha)\Bigr).$$
Nobody would have thought of this as a camera. But it is a rule that treats all places alike: wherever you start, you look at the places $0, \alpha, 2\alpha, \dots$ further on. So it has a factor for each $e_n$.

:::try geometric
Calculate the factor for $e_n$ with $n \ne 0$, and show that it tends to $0$ as $N$ grows, if $\alpha$ is irrational.
+++ A hint
With $u = e^{2\pi in\alpha}$ the factor is $\frac1N(1 + u + \cdots + u^{N-1})$.
+++ Ours
As $\alpha$ is irrational, $n\alpha$ is not a whole number, and $u \ne 1$. The factor is $\frac1N\cdot\frac{u^N - 1}{u - 1}$. The numerator has at most the size $2$, and $|u - 1|$ is a fixed number. So the factor is at most $\frac2{N\,|u-1|}$, and this tends to $0$. For $n = 0$ the factor is $1$ for every $N$.
:::

So this rule removes every pure pattern, one sooner and another later, and only the constant remains. And nothing hides behind the pure patterns.

:::try even
Let $\alpha$ be irrational and $f$ a continuous pattern. Show that the averages over $N$ steps tend to $\int_0^1 f$, from every start.
+++ A hint
For a finite sum of pure patterns you know it. How far can the averages of two patterns differ if the patterns differ by at most $\varepsilon$?
+++ Ours
Let $\varepsilon > 0$. There is a finite sum $p$ of pure patterns with $|f - p| < \varepsilon$ everywhere. The averages of $p$ tend to its share of $e_0$, that is, to $\int_0^1 p$. For all large $N$ they are within $\varepsilon$ of it. The averages of $f$ are always within $\varepsilon$ of those of $p$, and $\int_0^1 f$ is within $\varepsilon$ of $\int_0^1 p$. So for large $N$ the averages of $f$ are within $3\varepsilon$ of $\int_0^1 f$.
:::

An arc is not a continuous pattern, since it is $1$ inside and $0$ outside. But it can be squeezed.

:::law Every arc gets its due
Let $\alpha$ be irrational. Of the places $x, x+\alpha, x+2\alpha, \dots$ on the ring, the share that lies on a given arc tends to the length of the arc.
:::

:::try squeeze
Derive this from the last task. Which share of the powers of $2$ begins with $1$, and which with $7$?
+++ A hint
Put one continuous pattern above the arc and one below it, with nearly the same average.
+++ Ours
Let the arc have the length $b$, and let $\varepsilon > 0$. Take a continuous pattern that is $1$ on the arc and falls to $0$ in a short piece on both sides, so that its average is at most $b + \varepsilon$. The share of the steps on the arc is at most the average of this pattern over the steps, and for large $N$ this is below $b + 2\varepsilon$. In the same way it is above $b - 2\varepsilon$, with a pattern that is $0$ outside the arc.

And $\log_{10}2$ is irrational: from $\log_{10}2 = \frac pq$ would follow $2^q = 10^p$ with $p, q \ge 1$, but $5$ divides only the right side. So the share of the powers that begin with $1$ tends to $\log_{10}2 = 0.30103\ldots$, and for $7$ it tends to $\log_{10}8 - \log_{10}7 = 0.05799\ldots$ For the same reason some power of $2$ begins with $2026$, and infinitely many do.
:::

Hermann Weyl, Wacław Sierpiński and Piers Bohl proved the law of the arcs in 1909 and 1910, independently of each other. The test by pure patterns bears Weyl's name. It goes much further, because any sequence of places can be tested in this way. The astronomer Simon Newcomb had noticed in 1881 that in tables of logarithms the first pages, for the numbers that begin with $1$, were more worn than the last ones.

:::answer 2
**What can a rule do that treats all places alike?** You have seen rules that remove one figure, rules that remove none, and rules that remove all but one. How would you say it now?
:::

# Exactly once
@ What if the result has to be flat?

A drummer has a pattern of a few beats. Other drummers play the same pattern, each beginning at another beat. Together they should fill the time: on every beat exactly one stroke, no gap and no collision. Musicians call this a rhythmic canon. The beats stand in a ring of $12$, since after the last bar everything begins again.

:::piece rhythm
:::

*Choose a pattern in the first row and the starts in the second. The third row counts the strokes.* For the pattern $0, 1, 6, 7$ there are starts that fill the ring. For $0, 1, 3$ you will not find any.

The numbers of strokes come from the pattern by a rule that treats all beats alike. And this time we know the result. It has to be $1$ on every beat, that is, without any share of the other pure patterns.

:::law One of the two is silent
Let $A$ be a pattern and $B$ a set of starts on a ring of $N$ beats, and let $\omega = e^{2\pi i/N}$. For each $k$ let
$$\begin{aligned}\hat A(k) &= \sum_{a \in A}\omega^{ka},\\ \hat B(k) &= \sum_{b \in B}\omega^{kb}.\end{aligned}$$
Every beat is struck exactly once if and only if $|A|\cdot|B| = N$, and for each $k = 1, 2, \dots, N-1$ one of the numbers $\hat A(k)$ and $\hat B(k)$ is $0$.
:::

:::try silent
Prove it.
+++ A hint
Let $s_j$ be the number of strokes on the beat $j$. Calculate $\sum_j s_j\,\omega^{kj}$.
+++ Ours
Each pair of an $a$ in $A$ and a $b$ in $B$ gives one stroke, on the beat $a + b$. So
$$\sum_j s_j\,\omega^{kj} = \sum_{a, b}\omega^{k(a+b)} = \hat A(k)\,\hat B(k).$$
A ring is known by its shares. The ring $s$ is $1$ everywhere exactly if this sum is $N$ for $k = 0$ and $0$ for the others. For $k = 0$ the product is $|A|\cdot|B|$.
:::

The bars in the piece show the sizes of $\hat A(k)$ and $\hat B(k)$, one above the other. When the ring is filled, no column has two bars. So each of the eleven pure patterns must be silenced by one of the two sides. The simplest patterns can be judged by this completely.

:::try threestrokes
A pattern has three strokes, $0$, $a$ and $b$, and $a$ and $b$ have no common divisor except $1$. Suppose that it fills some ring of $N$ beats exactly once. Show that $0, a, b$ leave the three different remainders $0, 1, 2$ when divided by $3$. (So $0, 1, 3$ can never do it.)
+++ A hint
There must be a $k$ from $1$ to $N-1$ with $1 + \omega^{ka} + \omega^{kb} = 0$. Why? And when do three numbers of size $1$ add up to $0$?
+++ Another hint
Let $\theta = \frac kN$. Then $a\theta$ and $b\theta$ are thirds, apart from whole numbers. Choose whole numbers $s, t$ with $sa + tb = 1$.
+++ Ours
If $\hat A(k)$ were never $0$ for $1 \le k < N$, all $\hat B(k)$ would be $0$ there. Then $B$ has no share but the constant one, so it contains every beat, and with three strokes in the pattern there are collisions. So for some $k$ we have $1 + u + v = 0$ with $u = \omega^{ka}$ and $v = \omega^{kb}$ of size $1$. The imaginary parts of $u$ and $v$ are opposite, so their real parts are equal in size, and each must be $-\frac12$. So $u$ and $v$ are the turns by a third and by two thirds.

With $\theta = \frac kN$ this says that $a\theta$ is $\frac r3$ and $b\theta$ is $-\frac r3$, up to whole numbers, with $r = 1$ or $r = -1$. Then $\theta = s\,a\theta + t\,b\theta$ is a third too, $\theta = \frac q3$ up to a whole number. From $aq = r$ and $bq = -r$, up to multiples of $3$, we see that $a$ and $b$ are not multiples of $3$ and do not leave the same remainder.
:::

If the remainders are different, it works. Start at every third beat, $0, 3, 6, \dots$ Then the stroke $0$ takes care of the beats with the remainder $0$, and the other two take care of the others. And if $a$ and $b$ have a common divisor $g$, divide by it, and let $g$ such canons run beside each other.

A drummer who plays for ever does not need a ring. Could it be that an endless canon succeeds where every ring fails?

:::try endless
A pattern of finitely many strokes, the first at $0$, is played from certain starts, so that each beat $\dots, -1, 0, 1, 2, \dots$ of an endless row is struck exactly once. Show that the same pattern also fills some ring.
+++ A hint
Stand at the beat $n$. All drummers who began before $n$ have already covered some of the next beats. What decides whether somebody has to begin at $n$?
+++ Another hint
If the last stroke of the pattern is at $L$, only the beats from $n$ to $n + L - 1$ matter. How many states can there be?
+++ Ours
Let the state at $n$ say which of the beats $n, \dots, n+L-1$ are struck by drummers who began before $n$. If $n$ itself is struck, nobody begins at $n$. If not, somebody has to begin there, because whoever begins later comes too late. So the state at $n$ decides what happens at $n$, and with it the state at $n+1$, and so on.

There are at most $2^L$ states. So some state occurs twice, at $n$ and at a later $n'$. Now let the starts from $n$ to $n'-1$ repeat for ever, with the period $n' - n$. The states fit together, and every beat is struck once. Bent into a ring of $n' - n$ beats, or of a multiple of this so that the pattern does not run into itself, the canon is what we wanted.
:::

Now give up the common pattern. Let each drummer strike at regular intervals, but each at a pace of their own.

:::try paces
Finitely many drummers, at least two, share all whole numbers. Each strikes at $r, r+d, r+2d, \dots$ and also backwards for ever, with a gap $d$ and a start $r$ of their own, and each beat is struck exactly once. For instance the gaps $2, 4, 4$ are possible. Try to do it with gaps that are all different. Then prove that the largest gap occurs at least twice.
+++ A hint
Let $D$ be the largest gap, and take a ring of $N$ beats, where $N$ is a common multiple of all gaps. Which drummers have a share of the pure pattern that turns by $\frac1D$ at each beat?
+++ Ours
Let $\zeta = e^{2\pi i/D}$. On the ring of $N$ beats, add up $\zeta^j$ over the beats of one drummer. There are $\frac Nd$ beats, and from one to the next the value is multiplied by $\zeta^d$. If $d < D$, then $\zeta^d \ne 1$, while $(\zeta^d)^{N/d} = 1$. So the sum is $0$. Such a drummer is silent. A drummer with the gap $D$ contributes $\frac ND\,\zeta^r$.

All drummers together strike each beat once, and $\sum_{j=0}^{N-1}\zeta^j = 0$, because $D > 1$. So the contributions of the drummers with the gap $D$ add up to $0$. A single one would give $\frac ND\,\zeta^r$, and this is not $0$.
:::

Paul Erdős had conjectured in 1950 that the gaps cannot all be different. Leon Mirsky and Donald Newman soon found a proof, and so did Harold Davenport and Richard Rado. The question speaks only of whole numbers, and it is hard to see how to begin. One pure pattern, chosen so that only the slowest drummer moves in time with it, settles it in a few lines.

# Where it ends
@ What do the pure patterns not tell?

The grey smear contains everything, we said. Let us take the sentence at its word. The camera has the arc $\frac1{\sqrt2}$. Its picture is known, and we divide the shares by the factors.

:::piece undo
:::

*Without grain the pattern comes back, true to the last crest. Now add a little grain to the blurred picture, as every photograph has it.*

:::try grain
Explain what you see. Show that no degree of care is enough: for each $\varepsilon > 0$ there is a pattern that reaches the height $1$ and whose blurred picture stays below $\varepsilon$.
+++ A hint
How large can the factor of $e_n$ be at most?
+++ Ours
The factor $\frac{\sin\pi n\ell}{\pi n\ell}$ is at most $\frac1{\pi n\ell}$ in size, so for the pattern $\cos 2\pi nx$ with a large $n$ nearly nothing gets through. Who wants it back has to multiply by at least $\pi n\ell$, and the grain is multiplied too. In the piece it is worse still. For $n = 17$ the number $n\ell = 12.02\ldots$ is almost whole, and one must multiply by nearly $600$.

So $\cos 2\pi nx$ with $n > \frac1{\pi\ell\varepsilon}$ is the pattern that was asked for.
:::

The rings of midpoints do the same on a small scale. After ten steps the stars have been multiplied by $(0.309\ldots)^{10}$. Whoever wants to go back must multiply what is left of them by more than $125{,}000$. *Uniquely determined* and *possible to find* are two things, and the second is decided by the size of the factors, not by whether they are $0$.

There is a second limit, and it was in the first definition. Our rules *add*. They multiply by fixed numbers and add up, and nothing else.

:::try larger
Everybody is treated alike also by the rule that replaces $f(x)$ by its square. What does it do to $\cos 2\pi x$? What is the difference to the rules that add?
+++ Ours
$\cos^2 2\pi x = \frac12 + \frac12\cos 4\pi x$. One crest went in, and two crests and a constant came out. A rule that adds and treats all places alike can never do this. It can weaken a pure pattern, turn it or remove it, but *it cannot make one that was not there*.

If something comes out of a rule that did not go in, then either the rule does not only add, or it does not treat all places alike.
:::

And there is a third limit. On the ring it does not matter whether one goes on by $a$ first and then by $b$, or the other way round. That is why each pure pattern could stand alone. On a ball the places are all alike too, but two turns of a ball, in the other order, give another result. *On trust:* the pure patterns of the ball come in families of $1, 3, 5, 7, \dots$ members. A rule that adds and treats all places and directions on the ball alike has one factor for each whole family, and the turns mix the members of a family so thoroughly that nobody can single one out.

## Four problems

:::try twodice
**Two dice.** Two dice show the numbers $1$ to $6$, and both may be loaded, each in its own way. They are thrown independently of each other. Can they be loaded so that all sums from $2$ to $12$ are equally likely?
+++ A hint
The sums $2, 3, \dots, 12$ are eleven numbers. Put them on a ring of $11$ places.
+++ Another hint
A die has chances $p_1, \dots, p_6$. For how many $k$ can $\sum_j p_j\,\omega^{jk}$ be $0$? Think of a polynomial, and remember that the chances are real numbers.
+++ Ours
No. On the ring of $11$ places the sums $2, \dots, 12$ are all different and fill it. If they were equally likely, the ring of their chances would be flat. Let $\omega = e^{2\pi i/11}$, $\hat p(k) = \sum_j p_j\,\omega^{jk}$ for the first die and $\hat q(k)$ for the second. As in the canon the products $\hat p(k)\,\hat q(k)$ belong to the sums, because the dice are independent. So for each $k = 1, \dots, 10$ one of the two would be $0$.

Now $\hat p(k) = \omega^k P(\omega^k)$ with the polynomial $P(x) = p_1 + p_2x + \cdots + p_6x^5$. It is not the zero polynomial, so it has at most five zeros. The $p_j$ are real, so with $\omega^k$ also $\omega^{-k}$ is a zero, and these are two different numbers. So the number of zeros among $\omega, \dots, \omega^{10}$ is even, and at most $4$. The same holds for the second die. Together that is at most $8$, and we need $10$.
:::

:::try wholeside
**One whole side.** A large rectangle is cut into finitely many small ones, with sides parallel to its own. Each small rectangle has at least one side whose length is a whole number. Show that the large one has such a side too.
+++ A hint
A pattern with the period $1$ does not notice an interval of whole length: its area there is what it is over full rounds.
+++ Another hint
Take the pattern $e^{2\pi i(x+y)}$ in the plane, and put a corner of the large rectangle at $(0, 0)$.
+++ Ours
Over a rectangle from $x = a$ to $a'$ and $y = b$ to $b'$ the integral of $e^{2\pi i(x+y)}$ is a product:
$$\int_a^{a'}e^{2\pi ix}\,dx\cdot\int_b^{b'}e^{2\pi iy}\,dy.$$
The first factor is $\frac{e^{2\pi ia}}{2\pi i}\left(e^{2\pi i(a'-a)} - 1\right)$, and it is $0$ exactly if $a' - a$ is a whole number. The same holds for the second factor. So the integral is $0$ *if and only if* one of the sides is whole.

Over each small rectangle it is $0$. So it is $0$ over the large one, which is their sum. So the large one has a whole side.
:::

:::try noslow
**Without slow waves.** A real continuous pattern $f$ on the ring is not $0$ everywhere, but its shares $c_n$ are $0$ for all $|n| \le N$. Show that it changes its sign at least $2N + 2$ times on the way round. (It may happen that it rests at $0$ for a while in between.)
+++ A hint
For $N = 0$ the average is $0$, so there is a change, and on a ring the changes are even in number. For larger $N$ suppose that there are at most $2N$ changes. Build a sum of slow waves that changes its sign at the same places.
+++ Another hint
Where does $\sin\pi(x - t)$ change its sign? Multiply two such functions.
+++ Ours
On a ring the number of changes is even. Suppose it is $2m$ with $m \le N$, at the places $t_1, \dots, t_{2m}$. (If there is none, take $m = 0$ and the constant $1$ below.) Let
$$p(x) = \sin\pi(x - t_1)\,\sin\pi(x - t_2)\cdots\sin\pi(x - t_{2m}).$$
Going on by $1$ changes the sign of each factor, so $p$ keeps its value, and it is a pattern on the ring. Each sine is a sum of $e^{i\pi x}$ and $e^{-i\pi x}$ with coefficients. So $p$ is a sum of $e_n$ with $|n| \le m \le N$. It changes its sign exactly at the $t$'s.

So $f\cdot p$ is nowhere negative, or nowhere positive, and it is not $0$ everywhere. Its area is not $0$. But the area of $f\cdot e_n$ is the share $c_{-n}$, and this is $0$ for all $|n| \le N$. So the area of $f\cdot p$ is $0$. That is a contradiction. The pattern $\cos 2\pi(N+1)x$ has exactly $2N+2$ changes.
:::

:::try bestring
**The best ring.** Let $n \ge 3$. The squares of the $n$ sides of a ring of points have the sum $S$. Show that the area is at most $\frac S{4\tan\frac\pi n}$, and that only a regular $n$-gon that runs once against the clock reaches it, apart from a ring whose points are all in one spot.
+++ A hint
You have calculated the area of a triangle from its shares. The same works for $n$ points, and for the sides as well.
+++ Another hint
Compare the two sums for each $k$ separately. $\sin\frac{\pi k}n$ is a common factor.
+++ Ours
Let $\omega = e^{2\pi i/n}$. The products of different figures cancel, as they did for the triangle. So
$$\begin{aligned}\text{area} &= \tfrac12\sum_j\operatorname{Im}(\bar z_jz_{j+1})\\ &= \frac n2\sum_k|c_k|^2\sin\frac{2\pi k}n,\\ S &= \sum_j|z_{j+1} - z_j|^2\\ &= n\sum_k|c_k|^2\,|\omega^k - 1|^2\\ &= 4n\sum_k|c_k|^2\sin^2\frac{\pi k}n.\end{aligned}$$
With $\sin\frac{2\pi k}n = 2\sin\frac{\pi k}n\cos\frac{\pi k}n$ we get
$$S - 4\tan\frac\pi n\cdot\text{area} = \frac{4n}{\cos\frac\pi n}\sum_k|c_k|^2\sin\frac{\pi k}n\,\sin\frac{\pi(k-1)}n.$$
For $k = 0$ and $k = 1$ the term is $0$, and for $k = 2, \dots, n-1$ both sines are positive. So the sum is not negative, and it is $0$ only if all $c_k$ with $k \ge 2$ are $0$. Then the ring is $c_0 + c_1\omega^j$, a regular $n$-gon that runs once against the clock, or a single point if $S = 0$.
:::

## Still open

**Fifths.** Go on by the same amount, and every arc gets its due. But take the powers of $\frac32$, and look at what stands behind the decimal point: $0.5,\ 0.25,\ 0.375,\ 0.0625,\ 0.59375, \dots$ They have been calculated for the first hundred million powers, and they look evenly spread over the ring. It would be enough to show that each pure pattern averages out. *On trust:* nobody can show it. It is not even known whether these numbers come close to every place of the ring.

**A figure on a carpet.** Lay a disc on a coloured carpet, and measure the average colour under it, in every position. For a disc something can hide: there are carpets, not grey, on which every disc of this size sees the same average. They are waves whose length fits the disc. In 1929 Dimitrie Pompeiu asked for other figures. *On trust:* if the figure may also be turned, then nothing hides from a square, nor from any other figure without holes that has a corner. For a long time it was conjectured that among the figures without holes only the disc fails. In 2026 this was disproved, by Matthew Colbrook and George Stepaniants with a figure that has ten shallow bulges and is nearly a disc, and by Gonzalo Cao-Labora and Jaume de Dios Pont with infinitely many others. Which figures are they, all of them? Nobody has a list.

:::answer 3
**What can a rule do that treats all places alike?** Answer for the last time. A good answer says what such a rule cannot do, when it can be undone, and what it has to do with counting.
:::

:::ours
**Our answer.** If the rule only multiplies and adds, it can do very little, and one can say exactly what. There are pure patterns, those that a step round the ring multiplies by a number. The rule multiplies each of them by a factor of its own, and that is all. It mixes nothing and creates nothing new. Two such rules may be carried out in any order.

On a ring of $n$ places there are $n$ pure figures, and every ring of points is a sum of them. So the rule is a list of $n$ numbers. If it is repeated, those with the largest factors among the figures that were there are the last that one sees. For the midpoints of five points these are two pentagons that run against each other, and together, if both were there, they lie on an oval or on one line. If a factor is $0$, a figure is gone, and what is left may be more regular than what was there before.

On a ring without corners there is a pure pattern for each whole number. That they are enough is not a matter of counting. It has to be proved, with rules that do nearly nothing. Then a blurred picture determines the true one if and only if no factor is $0$. To find it is another matter, because small factors turn grain into storms.

And if one knows that the result of a rule is flat, then in every pure pattern but the constant one something must have been silent. So a question about strokes and beats, dice or rectangles becomes a question about when a few turns add up to zero.
:::

:::found
- A pentagon that comes out of any five points, and the ellipse on which it was waiting
- Why three centres always make an equilateral triangle, and how to make more such theorems
- Factors in place of rules: when something can be undone, and when it is gone
- The pure patterns of a ring, one for each whole number, and why nothing can hide from them
- A camera that loses nothing, and why that does not help
- How often a power of two begins with $1$
- Which three strokes fill the time, and why the slowest drummer is never alone
:::
