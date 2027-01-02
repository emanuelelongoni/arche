title: Small squares stay squares
question: Why does one complex derivative on an open set give all the others?
design: holomorphic
needs: complex numbers as points of the plane, their product as turning and stretching; the derivative and the integral of real functions; power series, above all the geometric series; binomial coefficients; R:dev.ana.complex.cauchy-riemann.square-every-point; R:dev.ana.complex.goursat.round-trip; R:dev.ana.complex.cauchy-formula.four-points; R:dev.ana.complex.identity.halving-each-time
colour: #8f1d6b
form: chapters

# A stiff net
@ How freely can one bend a net?

Here is a net of threads. At first all its meshes are squares. You may pull the knots about, but one rule must be kept: in each mesh the two diagonals stay equally long and at right angles to each other. Only the knots at the left and at the lower edge can be moved. The others go where the rule sends them.

:::piece bend
:::

*Pull a knot.* Begin with very small pulls.

:::try fourth
Why do the inner knots have no choice? Write the knots of a mesh as complex numbers: $a$ below on the left, then counterclockwise $b$, $c$, $d$.
+++ A hint
What does multiplication by $i$ do with an arrow?
+++ Ours
It turns the arrow by a quarter to the left. In a square the diagonal $d - b$ is the diagonal $c - a$, turned by a quarter to the left. So the rule is
$$d - b = i(c - a) .$$
Hence $c = a - i(d - b)$: three knots of a mesh determine the fourth. Start with the mesh in the corner. All three of its knots at the edge are given, so the fourth is determined. Then go on to the next mesh.
:::

So a net with $m$ by $n$ meshes has $(m + 1)(n + 1)$ knots, but only the $m + n + 1$ knots on two of its edges are free. A net of a million knots can be bent in only two thousand ways. In ordinary rubber one could move any knot and leave all the others in peace.

:::try push
Move only the knot in the corner by a small arrow $e$, and keep the other free knots where they are. By how much does the next knot on the long diagonal of the net move? And the one after it?
+++ A hint
All shifts satisfy the same rule $c = a - i(d - b)$.
+++ Ours
In the first mesh $a$ moves by $e$, and $b$ and $d$ do not move. So $c$ moves by $e$ too.

Call this knot $(1, 1)$. The knot $(2, 1)$ gets the shift $0 - i(e - 0) = -ie$, and the knot $(1, 2)$ gets $0 - i(0 - e) = ie$. For $(2, 2)$ we get $e - i(ie + ie) = 3e$. And so it goes on: $13e$, then $63e$.
:::

Each small push at the edge is enlarged. Far inside the net it tears everything apart. So one cannot bend this net *somewhere*. If it is to remain in order, then each knot must know of all the others.

Are there any nets at all that obey the rule and are not boring?

:::try formulas
Put the knot that belongs to the point $z$ of the square grid at the place $F(z)$. The meshes have the corners $z$, $z + 1$, $z + 1 + i$, $z + i$. Show that $F(z) = z^2$ satisfies the rule exactly. What about $z^3$?
+++ A hint
We have $(1 + i)^2 = 2i$.
+++ Ours
For $z^2$: $c - a = 2z(1 + i) + 2i$, and $i$ times this is $2z(i - 1) - 2$. And $d - b = (z + i)^2 - (z + 1)^2 = 2z(i - 1) - 2$. It is right.

For $z^3$: $i(c - a) = 3z^2(i - 1) - 6z - 2 - 2i$, and $d - b = 3z^2(i - 1) - 6z - 1 - i$. They differ by $1 + i$, wherever the mesh lies.
:::

With $z^3$ the rule is broken by a fixed small amount. If one takes a finer grid with meshes of the width $h$, the mistake becomes $(1 + i)h^3$, while the diagonals have a length of about $h$. So the finer the net is, the better $z^3$ obeys. The rule becomes a statement about the *infinitely small*.

## The derivative

Let $f$ be a map from a part of the plane to the plane. When does it take very small squares to figures that are nearly squares? If near each point $z$ it does nothing but turn and stretch, and turning and stretching is multiplication by a complex number:
$$f(z + h) = f(z) + f'(z)h + \text{something small compared with } h .$$
This is the formula of the derivative, and $h$ may now be a small arrow in *any* direction. All directions are turned by the same angle and stretched by the same factor.

An *open* set is one that contains with each of its points a small disc around it. A function that has such a derivative at each point of an open set is called *holomorphic* there. All polynomials in $z$ belong to this, as well as $\frac1z$ away from $0$, and $e^z = e^x(\cos y + i\sin y)$.

:::read R:dev.ana.complex.cauchy-riemann.square-every-point | What does complex differentiability say about directions?
Square every point of the plane. Straight lines become parabolas, and the right angles between them remain.
:::

This seems to ask for little. The map $f$ must have one derivative, and nothing is said about a second one; the derivative need not even be continuous. For functions on the line this is a weak demand. There are functions with a first derivative and no second one, and one can change a function here without changing it there. In the plane everything will be different: whoever has one complex derivative on an open set has all of them, and is determined everywhere by a tiny piece. The stiff net gives a first idea why.

:::answer 0
A first answer, however rough. **Why does one complex derivative on an open set give all the others?**
:::

# A round trip
@ What does it cost to walk round a mesh?

Go for a walk along the threads of the grid. For each step you pay: the length and the direction of the step, as a complex number, times the value of $F$. As the value take the mean of the values at both ends of the step.

:::try mesh
Walk once round a mesh, counterclockwise. The steps are $1$, $i$, $-1$, $-i$. Show: if the net obeys the rule of the diagonals, the round trip costs nothing.
+++ Ours
One pays $\frac{a+b}2 + \frac{b+c}2i - \frac{c+d}2 - \frac{d+a}2i$. Collect the terms: this is
$$\frac12\big((1 - i)(a - c) + (1 + i)(b - d)\big) .$$
The rule says $b - d = -i(c - a)$, and $(1 + i)(-i) = 1 - i$. So the second part is $(1 - i)(c - a)$, and it cancels the first one.
:::

The calculation can also be read backwards: a mesh costs nothing *exactly if* its diagonals obey the rule.

:::piece cells
:::

*Press meshes, so that they form a piece of land.* In each mesh stands what it costs to walk round it. Below stands what it costs to walk round the whole land.

:::try borders
Why is the cost of walking round the land the sum of the costs of its meshes?
+++ Ours
Walk round each mesh once. Each thread between two meshes of the land is used twice, in opposite directions. Both times the value is the same, and the step has the opposite sign. So these payments cancel. What is left are the threads at the border.
:::

So in a net that obeys the rule *every* round trip costs nothing, however long it is. And therefore it does not matter which way one takes from one knot to another: both ways cost the same.

## Without a grid

For a smooth curve one takes smaller and smaller steps. The sums of the values times the steps converge to the integral $\int_\gamma f(z)\,dz$ along the curve $\gamma$, and for a closed curve we write $\oint$. The mirror map $z \mapsto \bar z$ turns small squares over. It obeys the rule nowhere, and each round trip, counterclockwise, costs $2i$ times the area that one has walked around. Whoever has a complex derivative at each point pays nothing. Here we must prove something, since now the rule holds only approximately in each mesh, and there are very many meshes.

:::try quarter
Let $f$ have a complex derivative at each point of a closed square with the side $s$. Suppose that the walk round it costs $c$, and that $c \ne 0$. Cut the square into four, take the most expensive quarter, cut it again, and so on. Find the contradiction.
+++ A hint
After $n$ cuts the small square has the side $s2^{-n}$ and costs at least $|c|4^{-n}$. All these squares have one point $p$ in common. What does $f$ look like near $p$?
+++ Another hint
Constant functions and multiples of $z$ cost nothing on a round trip.
+++ Ours
Near $p$ we have $f(z) = f(p) + f'(p)(z - p) + r(z)$, and $|r(z)| \le \varepsilon|z - p|$ for all $z$ near enough to $p$, however small $\varepsilon > 0$ was chosen. The first two terms cost nothing. In the square with the side $t = s2^{-n}$ we have $|z - p| \le 2t$, and its border has the length $4t$. So for large $n$ the round trip costs at most $2\varepsilon t\cdot4t = 8\varepsilon s^24^{-n}$.

But it costs at least $|c|4^{-n}$. So $|c| \le 8\varepsilon s^2$ for every $\varepsilon > 0$, and $c = 0$.
:::

The mistake in a tiny square is small compared with its *area*, and areas add up. This is why many tiny mistakes do not become a large one. The derivative at one single point $p$ was enough, and nobody asked whether $f'$ is continuous.

:::law Free round trips
Let $f$ be holomorphic on an open disc. Then every closed walk in this disc costs nothing: $\oint f(z)\,dz = 0$. And $f$ is itself the derivative of a holomorphic function $F$ on the disc.
:::

One gets [the function $F$](A:ana.complex.primitive) by walking: $F(z)$ is what it costs to go from the centre to $z$. [For triangles](A:ana.complex.goursat) the theorem has the name of Édouard Goursat.

:::read R:dev.ana.complex.goursat.round-trip | When does a round trip cost nothing?
The proof with triangles, the detour through the mirror image, and how one finds the function $F$.
:::

Before we go on, let it earn something.

:::try lift
Let $b > 0$. Calculate $\displaystyle\int_{-\infty}^\infty e^{-x^2}\cos(2bx)\,dx$. You may use that $\int_{-\infty}^\infty e^{-x^2}\,dx = \sqrt\pi$.
+++ A hint
Walk with $f(z) = e^{-z^2}$ round the rectangle with the corners $-R$, $R$, $R + ib$, $-R + ib$.
+++ Ours
We have $e^{-(x + ib)^2} = e^{b^2}e^{-x^2}(\cos2bx - i\sin2bx)$. On the two upright sides $|e^{-z^2}| \le e^{b^2 - R^2}$, and they have the length $b$. So for $R \to \infty$ they cost nothing in the limit. As the round trip is free, the walk along the lower side costs as much as the one along the line at the height $b$, in the same direction:
$$\sqrt\pi = e^{b^2}\int_{-\infty}^\infty e^{-x^2}(\cos2bx - i\sin2bx)\,dx .$$
The sine is odd and gives $0$. So the answer is $\sqrt\pi\,e^{-b^2}$.
:::

We have lifted the path from one height to another, and the sum did not notice it.

# The rim knows
@ What does a circle know of its inside?

A round trip that is free says something about the values on the rim alone: they have to fit together. Now we ask what these values know about the inside. We take a holomorphic function $f$ on a disc, and walk round a circle $|w| = r$ in it, counterclockwise.

:::try centre
Show that $f(0)$ is the mean of the values of $f$ on the circle.
+++ A hint
The function $\frac{f(w) - f(0)}w$ is holomorphic for $w \ne 0$. What happens at $0$? You may use that [one such point does no harm](A:ana.complex.goursat), if the function is continuous there.
+++ Ours
At $0$ the quotient has the limit $f'(0)$, so it is continuous there if we give it this value. So it costs nothing on the round trip: $\oint\frac{f(w)}w\,dw = f(0)\oint\frac{dw}w$.

On the circle $w = re^{it}$ and $dw = iw\,dt$, so $\frac{dw}w = i\,dt$. This turns the equation into $\int_0^{2\pi}f(re^{it})\,dt = 2\pi f(0)$.
:::

And for another point $z$ inside the circle? The same walk, with $z$ in the place of $0$.

:::try weight
Show that $\displaystyle f(z) = \frac1{2\pi i}\oint\frac{f(w)}{w - z}\,dw$ for $|z| < r$.
+++ A hint
It remains to calculate $\oint\frac{dw}{w - z}$. Since $|z| < |w|$, one can use a geometric series.
+++ Ours
As before, $\oint\frac{f(w) - f(z)}{w - z}\,dw = 0$, so $\oint\frac{f(w)}{w - z}\,dw = f(z)\oint\frac{dw}{w - z}$.

We have $\frac1{w - z} = \frac1w + \frac z{w^2} + \frac{z^2}{w^3} + \dots$, with terms that are at most $\frac1r\left(\frac{|z|}r\right)^k$ in size. So one may integrate term by term. The first term gives $2\pi i$. The function $w^{-k-1}$ with $k \ge 1$ is the derivative of $-\frac1kw^{-k}$, so its round trip is free. The sum is $2\pi i$.
:::

:::law The rim knows
Let $f$ be holomorphic on an open set that contains the closed disc $|w - a| \le r$. Then for all $z$ with $|z - a| < r$
$$f(z) = \frac1{2\pi i}\oint_{|w - a| = r}\frac{f(w)}{w - z}\,dw .$$
:::

This is [Cauchy's formula](A:ana.complex.cauchy-formula). On the left there is an unknown function of which we know only that it has one derivative. On the right the point $z$ occurs only in $\frac1{w - z}$, and nothing in the world is smoother than that.

:::try all
Now answer the question: why does $f$ have a second derivative, a third one, and all others? Find them.
+++ A hint
Use the geometric series from the last task. What is the formula for $f(z)$, if one integrates term by term?
+++ Ours
Let $a = 0$. We insert $\frac1{w - z} = \sum_k\frac{z^k}{w^{k+1}}$ and integrate term by term. Then
$$f(z) = \sum_{k \ge 0}a_kz^k, \qquad a_k = \frac1{2\pi i}\oint\frac{f(w)}{w^{k+1}}\,dw .$$
So $f$ is the sum of a power series in the whole disc. [Power series can be differentiated as often as one likes](A:ana.complex.power-series), and $f^{(k)}(0) = k!\,a_k$.
:::

Follow the thread back once more. A derivative at each point makes small round trips nearly free, compared with their area. So large round trips are free. So the rim determines the inside, with the weight $\frac1{w - z}$. And as $z$ stands only in this weight, $f$ is as smooth as the weight. At no place did we ask how smooth $f$ is. The smoothness comes from the formula and not from the function.

:::read R:dev.ana.complex.cauchy-formula.four-points | What does a circle know about its inside?
For polynomials finitely many points on the circle are enough. One can find the formula from that.
:::

## No cheap waves

The formula for $a_1 = f'(0)$ contains a warning to all who like fast waves.

:::try waves
Let $f$ be holomorphic in the strip of all points whose distance from the real line is less than $b$, and let $|f| \le M$ there. Show that $|f'(x)| \le \frac Mb$ for all real $x$. What does this say of $\sin nx$, which is never larger than $1$ on the line?
+++ A hint
Use a circle around $x$ that nearly touches the edge of the strip.
+++ Ours
For $r < b$ we have $f'(x) = \frac1{2\pi i}\oint\frac{f(w)}{(w-x)^2}\,dw$ over the circle $|w - x| = r$. Its length is $2\pi r$, and the integrand has at most the size $\frac M{r^2}$. So $|f'(x)| \le \frac Mr$, and this for every $r < b$.

The function $\sin nx$ has the slope $n$ at $0$. So in the strip it must reach at least the size $nb$. In fact it grows much faster: $\sin(iny) = i\,\frac{e^{ny} - e^{-ny}}2$.
:::

A function that oscillates quickly on a line must be huge at its sides. On the line alone one can see nothing of this price.

## A derivative for your calculator

Whoever wants to find a derivative with a calculator takes a small $h$ and calculates $\frac{f(x + h) - f(x)}h$. But if $h$ is too small, $f(x + h)$ and $f(x)$ agree in nearly all digits. The subtraction kills them, and what is left is rubbish.

:::piece step
:::

*Make $h$ smaller and smaller.* On the left is the usual quotient. On the right one goes a step *to the side*, to $x + ih$, and takes the imaginary part of $\frac{f(x + ih)}h$.

:::try aside
Let $f$ be holomorphic near the real number $x$, and real at all real points near $x$. Why does $\frac1h\operatorname{Im}f(x + ih)$ tend to $f'(x)$, and how large is the error? Why are no digits lost?
+++ A hint
Which numbers are the derivatives of $f$ at $x$?
+++ Ours
All derivatives at $x$ can be found from real points, so they are real. The power series gives
$$f(x + ih) = f(x) + ihf'(x) - \tfrac{h^2}2f''(x) - \tfrac{ih^3}6f'''(x) + \dots$$
The imaginary part, divided by $h$, is $f'(x) - \frac{h^2}6f'''(x) + \dots$ So the error is about $\frac{h^2}6|f'''(x)|$.

Nothing is subtracted. The value $f(x)$ sits in the real part and is not in the way. So one can take $h = 10^{-100}$, and all digits are right.
:::

William Squire and George Trapp described this in 1998 in a note of three pages. James Lyness and Cleve Moler had used complex points for derivatives in 1967. In the plane one can go round a place instead of running into it.

:::answer 1
What would you say now? **Why does one complex derivative on an open set give all the others?**
:::

# The tip of the needle
@ What can a map carry from one room to another?

A metal plate has been at rest for a long time. Its edge is kept at fixed temperatures, and inside nothing changes any more. Then each temperature is the mean of the temperatures on every small circle around it. Otherwise heat would flow there. Such a function is called *harmonic*.

We know a source of harmonic functions. If $f$ is holomorphic, $f(a)$ is the mean of the values on each circle around $a$ in its domain. The same then holds for the real part $u$ of $f$, and for the imaginary part. So each holomorphic function gives two plates at rest.

Now the trick. Let $\varphi$ be a holomorphic map from one room to another one, and let $F$ be holomorphic in the second room. Then $F \circ \varphi$ has a derivative by the chain rule, $F'(\varphi(z))\varphi'(z)$, so it is holomorphic in the first room.

:::law States of rest can be moved
Let $u$ be the real part or the imaginary part of a holomorphic function $F$ on an open set $V$, and let $\varphi: U \to V$ be holomorphic. Then $u \circ \varphi$ is the real part or the imaginary part of the holomorphic function $F \circ \varphi$. So it is the mean of its values on each circle in $U$ whose inside lies in $U$ too.
:::

If a room is hard, look for a map to an easy room. The easiest one is a strip between two parallel lines. If one line is kept at $0$ and the other one at $1$, the temperature grows evenly from one to the other.

:::try touching
Two circles touch at the point $0$: the large one has the centre $1$ and the radius $1$, the small one has the centre $\frac12$ and the radius $\frac12$. The plate between them is kept at $0$ on the large circle and at $1$ on the small one. Find a state of rest. What does it look like near the point where the circles touch?
+++ A hint
What does $z \mapsto \frac1z$ do with the two circles? Try the points $2$ and $1 + i$ on the large one, $1$ and $\frac{1+i}2$ on the small one.
+++ Ours
A point $z \ne 0$ of the large circle satisfies $|z - 1| = 1$, so $|z|^2 = 2\operatorname{Re}z$. Since $\operatorname{Re}\frac1z = \frac{\operatorname{Re}z}{|z|^2}$, this means $\operatorname{Re}\frac1z = \frac12$. In the same way the small circle is given by $\operatorname{Re}\frac1z = 1$. So the plate goes to the strip between these two lines, and there $2x - 1$ is the temperature. In the plate it is
$$u = 2\operatorname{Re}\frac1z - 1 .$$
The lines of equal temperature are circles too, all through $0$. Near the point $0$ all temperatures between $0$ and $1$ come together.
:::

:::try corners
Now a corner. A plate fills an angle $\beta$ with the tip $0$, from the direction $0$ to the direction $\beta$, where $0 < \beta \le 2\pi$. Both edges are kept at $0$, and somewhere far away it is warm. Find a harmonic function that is positive inside and $0$ on both edges. How steep is it at the distance $r$ from the tip?
+++ A hint
For $\beta = \pi$ the plate is a half plane, and $u = y = \operatorname{Im}z$ does it. Which power of $z$ opens the angle $\beta$ to the angle $\pi$?
+++ Ours
Let $k = \frac\pi\beta$, and $z^k = r^ke^{ik\theta}$ for $z = re^{i\theta}$ with $0 < \theta < \beta$. This is $e^{k\ln z}$ with a logarithm that is holomorphic in the angle. So
$$u = \operatorname{Im}z^k = r^k\sin\frac{\pi\theta}\beta$$
is harmonic, positive in the angle, and $0$ on its edges.

How steep it is, is told by the derivative: $z^k$ stretches by $|kz^{k-1}| = kr^{k-1}$ in all directions, and $y$ has the slope $1$. So the steepness is $\frac\pi\beta\,r^{\pi/\beta - 1}$.
:::

:::piece corner
:::

*Open the angle.* The lines are lines of equal temperature, and they are lines of equal voltage in an electric field as well.

Look at the exponent $\frac\pi\beta - 1$. If the angle of the room is below $180$ degrees, it is positive, and in the corner nothing happens: the steepness goes to $0$. If the angle is above $180$ degrees, so that a corner of the wall stands out into the room, the exponent is negative. Then the steepness grows beyond every bound at the tip. The worst case is $\beta = 2\pi$, a thin needle with room all round. There it grows like $\frac1{\sqrt r}$: a hundred times as near means ten times as steep.

So at a tip that stands out the electric field is strongest, and there the air begins to glow first. In a hollow corner there is hardly any field. Both are the same formula. No equation was solved for it. We have only bent a half plane, in which everything is clear, until it fitted into the corner.

## Round the pillar

The same lines can be lines of a flow. If $F$ is holomorphic, a drop of water in a calm river without whirls runs along a line on which $\operatorname{Im}F$ stays the same, and its speed is $|F'|$. For $F(z) = z$ everything flows to the right with the speed $1$. Now there is a round pillar in the river, the disc $|z| \le 1$.

:::try river
Find a holomorphic function for $|z| > 1$ that is nearly $z$ far away, and whose imaginary part is $0$ on the pillar. Where does the water stand still? Where is it fastest?
+++ A hint
On the circle $|z| = 1$ the number $z + \bar z$ is real. What else can one write for $\bar z$ there?
+++ Ours
On the circle $\bar z = \frac1z$. So take $F(z) = z + \frac1z$. On the pillar it is real, and far away $\frac1z$ is small.

The speed is $|F'(z)| = \left|1 - \frac1{z^2}\right|$. It is $0$ at $1$ and $-1$, in front of the pillar and behind it. On the pillar it is at most $2$, and it is $2$ at $i$ and $-i$: at the sides the water runs twice as fast as far away. It does not matter how thick the pillar is.
:::

:::piece pillar
:::

*Move the drop.* This is water without friction. Behind a real pillar there are whirls.

The map $z + \frac1z$ presses the pillar flat. It takes the outside of the disc to the plane without the segment from $-2$ to $2$, and there the river does not notice anything.

How far does this reach? To any room without holes: [each such open part of the plane, except the whole plane, can be mapped to a round disc](A:ana.conformal.riemann), so that the map can be undone and small squares stay squares. Bernhard Riemann had seen this in 1851, and the first complete proof came in 1900. All these rooms are one room, drawn on different nets.

:::found
A holomorphic map carries states of rest along. Where the map must bend much, at a tip that stands out, all changes crowd together.
:::

# Whole values
@ Can a function keep to whole numbers and grow slowly?

The function $2^z = e^{z\ln2}$ is holomorphic in the whole plane. At $0, 1, 2, 3, \dots$ it has whole values. Polynomials such as $z^2$ and $\frac{z(z-1)}2$ do the same and grow much more slowly. Is there something between them? A function that is not a polynomial, has whole values at $0, 1, 2, \dots$, and grows more slowly than $2^z$?

On the line one could draw such a function by hand, through any values one likes. In the plane each value must fit to all the others.

:::law Nothing below two to the z
Let $f$ be holomorphic in the whole plane, with $f(n)$ a whole number for $n = 0, 1, 2, \dots$ Suppose that there are numbers $C$ and $a < \ln2$ with $|f(z)| \le Ce^{a|z|}$ for all $z$. Then $f$ is a polynomial.
:::

George Pólya found this in 1915, in a sharper form. Here is a proof in four steps. A quantity that must be a whole number becomes smaller than $1$.

:::try differences
Write the values $f(0), f(1), f(2), \dots$ in a row, and below each row the differences of neighbours. Let $\Delta_n$ be the first number in the $n$-th row below. Calculate $\Delta_n$ for $n^2$ and for $2^n$. Why is $\Delta_n$ whole in our case, and how does one get it from $f(0), \dots, f(n)$?
+++ Ours
For $n^2$ the rows begin with $0$, $1$, $2$, $0$, $0$, and so on. For $2^n$ each row is $1, 2, 4, 8, \dots$ again, so $\Delta_n = 1$ for all $n$.

Differences of whole numbers are whole. And
$$\Delta_n = \sum_{k=0}^n(-1)^{n-k}\binom nkf(k) ,$$
for one step "difference" is "shift minus stay", and the $n$-th power of this is expanded with binomial coefficients.
:::

:::try rim
Let $n \ge 1$. Show that $\Delta_n$ can be read from the rim of a large disc:
$$\Delta_n = \frac1{2\pi i}\oint_{|z| = 2n}\frac{n!\,f(z)}{z(z-1)(z-2)\cdots(z-n)}\,dz .$$
+++ A hint
Write the fraction $\frac{n!}{z(z-1)\cdots(z-n)}$ as a sum of fractions $\frac{c_k}{z - k}$.
+++ Ours
For the partial fractions $c_k$ is $n!$ divided by the product of the $k - j$ over all $j \ne k$ from $0$ to $n$. This product is $k!\,(-1)^{n-k}(n-k)!$, so $c_k = (-1)^{n-k}\binom nk$. By Cauchy's formula $\frac1{2\pi i}\oint\frac{f(z)}{z - k}\,dz = f(k)$, since $k \le n < 2n$. Add.
:::

:::try estimate
How large can this integral be at most? Show that $\Delta_n = 0$ for all large $n$.
+++ A hint
On the circle $|z - k| \ge 2n - k$.
+++ Another hint
$\binom{2n}n$ is the largest of the $2n + 1$ binomial coefficients with the sum $4^n$.
+++ Ours
The product below is at least $2n(2n-1)\cdots n = \frac{(2n)!}{(n-1)!}$. The circle has the length $4\pi n$. So
$$|\Delta_n| \le 2n\cdot\frac{n!\,(n-1)!}{(2n)!}\,Ce^{2an} = \frac{2C\,e^{2an}}{\binom{2n}n} \le 2C(2n + 1)\left(\frac{e^{2a}}4\right)^n .$$
As $a < \ln2$, we have $e^{2a} < 4$, and this tends to $0$. A whole number whose size is below $1$ is $0$.
:::

:::piece growth
:::

*Choose how fast $f$ may grow.* The curve shows the bound for $|\Delta_n|$ with $C = 1$. Where it is below the line, $\Delta_n$ must be $0$.

:::try rest
If $\Delta_n = 0$ for all $n > N$, then the values $f(0), f(1), f(2), \dots$ are those of a polynomial $P$. Show that $f = P$ in the whole plane. Why is it not enough that the two agree at all whole numbers $n \ge 0$?
+++ A hint
$\sin\pi z$ is $0$ at all whole numbers. Look at $g = f - P$, and at the same integral as before, with one more factor $\frac1{z - w}$.
+++ Ours
The values are $f(m) = \sum_{k \le N}\Delta_k\binom mk$, for both sides have the same differences $\Delta_0, \Delta_1, \dots$, and these determine the row. So $P(z) = \sum_{k \le N}\Delta_k\binom zk$.

The function $g = f - P$ is $0$ at $0, 1, 2, \dots$, and it satisfies $|g(z)| \le C'e^{a'|z|}$ for some $a'$ with $a < a' < \ln2$, where we may take $a' > 0$. Let $w$ be a point that is not one of these numbers. The quotient $\frac{g(z)}{z(z-1)\cdots(z-n)}$ is holomorphic in the whole plane, if one gives it the right values at $0, \dots, n$. By Cauchy's formula, for $2n > |w|$,
$$\frac{g(w)}{w(w-1)\cdots(w-n)} = \frac1{2\pi i}\oint_{|z| = 2n}\frac{g(z)\,dz}{z(z-1)\cdots(z-n)(z-w)} .$$
The right side is at most $\frac{2n}{2n - |w|}\cdot\frac{(n-1)!}{(2n)!}\,C'e^{2a'n}$ in size. Let $K \ge 1$ be a whole number with $K \ge |w|$. Then the product $|w(w-1)\cdots(w-n)|$ is at most $K(K+1)\cdots(K+n) \le n!\,(n + K)^{K+1}$. Together we get for $|g(w)|$ the same bound as for $\Delta_n$, times a power of $n + K$. This tends to $0$. So $g(w) = 0$.

The function $\sin\pi z$ also vanishes at all whole numbers, but it grows like $e^{\pi|z|}$ in the direction of $i$. That is too fast for the theorem.
:::

Think about what has happened. We know $f$ only at the points $0, 1, 2, \dots$, and roughly how large it is far away. Whoever grows slowly has too few possibilities to keep to whole numbers without being a polynomial. And the bound is right: $2^z$ has $a = \ln2$ exactly and is not a polynomial.

:::try rabbits
The Fibonacci numbers $0, 1, 1, 2, 3, 5, 8, 13, \dots$ grow more slowly than $2^n$, roughly like $1.618^n$. Somebody looks for a holomorphic function $f$ on the plane with $f(n) = F_n$ for $n = 0, 1, 2, \dots$ and $|f(z)| \le C\cdot1.99^{|z|}$. What do you say?
+++ A hint
Could $f$ be a polynomial?
+++ Ours
There is no such function. By the theorem it would be a polynomial, for $\ln1.99 < \ln2$. But from $F_{n+2} \ge 2F_n$ one sees that $F_n$ grows faster than every polynomial.

There are holomorphic functions through these points, for example $\frac1{\sqrt5}\left(\phi^z - \cos(\pi z)\,\phi^{-z}\right)$ with $\phi = \frac{1 + \sqrt5}2$. At the numbers $n$ it is as small as the $F_n$. But to get the signs right it needs the cosine, and this is huge above and below the line.
:::

The rim of a disc decides about its inside. If the rim is far away, and the function is not too large there, little freedom remains. For functions that stay bounded in the whole plane [no freedom remains at all](A:ana.complex.liouville): they are constant.

# As far as it goes
@ How far does a function reach by itself?

Take the real function $\frac1{1 + x^2}$. It is smooth everywhere on the line, and nothing remarkable ever happens. Its series is $1 - x^2 + x^4 - x^6 + \dots$ For $|x| < 1$ it converges, and for $|x| \ge 1$ it does not. Why does it stop at $1$, where the function is so quiet?

:::try stops
Find the reason in the plane. Then say for each real $a$ how far the series around $a$ converges, that is the series in powers of $x - a$.
+++ A hint
Where can $\frac1{1 + z^2}$ not be calculated?
+++ Another hint
In which discs around $a$ is the function holomorphic? We have seen that it is a power series in the whole of such a disc.
+++ Ours
At $i$ and $-i$ the function becomes infinite. The disc around $a$ up to the nearest of these points has the radius $\sqrt{1 + a^2}$. In it the function is holomorphic, so [the series converges there to the function](A:ana.complex.analytic). If it converged in a larger disc around $a$, its sum would be continuous in $i$. But near $i$, inside the smaller disc, it is equal to $\frac1{1 + z^2}$ and grows beyond every bound. So $\sqrt{1 + a^2}$ is the radius.
:::

On the line one could not see the two points. The series had noticed them.

:::try flat
Another famous case: let $f(x) = e^{-1/x^2}$ for real $x \ne 0$, and $f(0) = 0$. All derivatives at $0$ exist and are $0$. So the series at $0$ has the sum $0$, and the function is not $0$. What does one see in the plane?
+++ A hint
Come to $0$ from above, with $z = iy$.
+++ Ours
We have $e^{-1/(iy)^2} = e^{1/y^2}$, and this grows beyond every bound when $y$ goes to $0$. So there is no holomorphic function around $0$ that agrees with $f$ on the line. In the plane the point $0$ is the worst of all obstacles. On the line one walks through a narrow pass and does not see the walls on both sides.
:::

So a power series reaches exactly as far as to the nearest obstacle. Often one can go round the obstacle: take the series around another point, whose disc reaches further, and then again another one. Nothing can go wrong with the values where two discs overlap, as [two holomorphic functions on a connected open set that agree on a tiny piece agree everywhere](A:ana.complex.identity).

:::read R:dev.ana.complex.identity.halving-each-time | How much of such a function decides all of it?
Infinitely many points that crowd at one place are enough. On the line this is false.
:::

This is useful every day. A formula with holomorphic functions that is true for real numbers is true in the plane as well.

:::try same
We have $\sin2x = 2\sin x\cos x$ for real $x$. Why is this true for complex $x$ too, if sine and cosine are defined by their series? And for which complex $z$ is $\sqrt z\cdot\sqrt z = z$, if the root is continued from $1$ round the point $0$? What happens to $\sqrt z$ itself?
+++ Ours
Both sides are holomorphic in the whole plane and agree on the line. So they agree everywhere.

Write $z = re^{i\theta}$ and begin with $\theta = 0$ and $\sqrt z = \sqrt r\,e^{i\theta/2}$. If one goes once round $0$, $\theta$ grows by $2\pi$, and $\sqrt z$ comes back with the opposite sign. The equation $\sqrt z\cdot\sqrt z = z$ remains true on the whole way. So a formula can be carried along, but a round trip about an obstacle may bring the function back changed.
:::

[If there is no obstacle to go round, the function comes back as it was](A:ana.complex.monodromy).

## A wall without a door

Is there always a way round? Look at the series
$$f(z) = z + z^2 + z^4 + z^8 + z^{16} + \dots$$
It converges for $|z| < 1$.

:::piece edge
:::

*Go nearer to the rim.* The curve shows $|f|$ along the circle with the radius $r$, once round.

:::law A natural edge
Let $f(z) = \sum_{n \ge 0}z^{2^n}$ for $|z| < 1$. Near each point of the circle $|z| = 1$, however small a neighbourhood one takes, $f$ is unbounded. So no holomorphic function on an open set that reaches beyond this circle agrees with $f$ inside.
:::

:::try spikes
Prove it.
+++ A hint
What happens on the way from $0$ to $1$? And from $0$ to $-1$? To $i$?
+++ Another hint
We have $f(z) = z + f(z^2)$.
+++ Ours
For $z = r$ with $0 < r < 1$ all terms are positive. For each $N$ the first $N$ terms tend to $1$ each, as $r \to 1$. So $f(r)$ becomes larger than every number.

Let $\omega$ be a number with $\omega^{2^k} = 1$ for some $k$. Then $f(r\omega) = r\omega + (r\omega)^2 + \dots + (r\omega)^{2^{k-1}} + f(r^{2^k})$. The first $k$ terms are at most $k$ together, and the last one becomes infinite. So $f$ is unbounded near $\omega$.

These numbers $\omega$ divide the circle into $2^k$ equal parts, and $k$ may be as large as one likes. So they lie in each arc. If a holomorphic function continued $f$ beyond the circle near some point, it would be bounded near that point.
:::

This function is at home in the disc and nowhere else. Karl Weierstrass drew attention to such edges. Near the rim one is not stopped by a single obstacle, one stands before a wall that is nothing but obstacles. So a holomorphic function decides not only its values but also where it ends.

:::answer 2
And now? **Why does one complex derivative on an open set give all the others?**
:::

# What it cannot do
@ What does one pay for the stiffness?

Everything that holds together so firmly lacks something else. A smooth function on the line can be $0$ on a whole interval and then begin to grow. One can cut smooth functions into pieces and put the pieces together. In the plane this is over.

:::try patch
Show that there is no holomorphic function on the plane that is $1$ on the disc $|z| < 1$ and $0$ for $|z| > 2$.
+++ Ours
It would agree with the constant function $1$ on a disc, so it would be $1$ everywhere.
:::

Nor is a complex derivative at one single point worth much. The function $|z|^2$ has one at $0$, and at no other point. All that we have found rests on round trips, and for these one needs a whole open set.

## The mirror image

On the circle $|z| = 1$ one can approximate a continuous function by sums of powers $z^k$ with positive *and* negative $k$. Are the positive ones enough? Then each continuous function on the circle would be nearly a polynomial in $z$.

:::law The mirror cannot be reached
For each polynomial $p$ there is a point $z$ with $|z| = 1$ and $|\bar z - p(z)| \ge 1$.
:::

:::try mirror
Prove it. So the best approximation of the mirror image is the constant $0$.
+++ A hint
Walk once round the circle with $\bar z - p(z)$. Here $\bar z = \frac1z$.
+++ Ours
The polynomial is free, and $\oint\frac{dz}z = 2\pi i$. So $\oint(\bar z - p(z))\,dz = 2\pi i$. If $|\bar z - p(z)|$ were smaller than $1$ on the whole circle, then its largest value there would be smaller than $1$ too, and this integral would be smaller than the length $2\pi$ of the circle.

For $p = 0$ the distance is $1$ everywhere. So nothing is better than $0$.
:::

But if a piece of the circle is missing, however small, one cannot walk round any more.

:::piece mirror
:::

*Open a gap, and take polynomials of a higher degree.* The golden line is the mirror image of the arc, with the points $\bar z$. The other curve is what the polynomial makes of the arc.

On the arc with a gap $\bar z$ can be approximated as well as one likes. For on the arc $\bar z = \frac1z$, this is holomorphic near the arc, and [Carl Runge's theorem](A:ana.conformal.runge) says: if the complement of a closed and bounded set is in one piece, each function that is holomorphic near the set can be approximated on it by polynomials. The obstacle at $0$ must be able to get out to infinity. Through the closed circle it cannot. If the gap is small, the way out is narrow, and one needs polynomials of a very high degree.

## Little decides everything, and yet

A tiny disc decides a holomorphic function everywhere. Can one then measure it there and calculate the rest?

:::try instrument
Suppose that you can measure $f$ on the disc $|z| \le \frac12$ with an error of at most $10^{-9}$. What do you know of $f$ at the point $z = 0.9$? Suppose next that you also know $|f| \le 1$ on the disc $|z| < 1$.
+++ A hint
Look at multiples of $z^n$.
+++ Ours
Without the second information you know nothing. The function $10^{-9}(2z)^n$ is below your error on the small disc, and at $0.9$ it has the value $10^{-9}\cdot1.8^n$, which can be as large as one likes.

With the bound these functions are allowed only up to $10^{-9}2^n \le 1$, that is $n \le 29$. Then $10^{-9}\cdot1.8^{29}$ is about $0.025$. So at least an uncertainty of this size remains. It is twenty-five million times the error of the instrument.
:::

It is the net from the beginning once more: each small push is enlarged. What is decided in principle need not be within reach. In practice one wants to know both, something nearby and a bound far away. With the two together, [the worst case at the places between them lies between the two bounds](A:ana.conformal.three-lines), in a way that can be calculated.

:::found
One cannot cut and glue holomorphic functions. The mirror image on a full circle is out of reach for polynomials, and with a gap it is not. A small piece decides everything, but small errors in it are enlarged without limit, as long as one does not know how large the function is elsewhere.
:::

# Your turn
@ How much freedom is left?

If you meet a holomorphic function, ask first what it has to fit together with: values on a rim, a growth far away, zeros, symmetries. Then look for a round trip that says it, and count how much freedom is left.

## Four problems

:::try slow
Let $f$ be holomorphic in the whole plane, and let there be a number $C$ and a whole number $d \ge 0$ with $|f(z)| \le C|z|^d$ for all $z$ with $|z| \ge 1$. Show that $f$ is a polynomial of degree at most $d$.
+++ A hint
Estimate the coefficient $a_k$ of the power series by the values on a large circle.
+++ Ours
From $a_k = \frac1{2\pi i}\oint_{|w| = R}\frac{f(w)}{w^{k+1}}\,dw$ we get $|a_k| \le \frac{CR^d}{R^k}$ for each $R \ge 1$. If $k > d$, this tends to $0$ for $R \to \infty$. So $a_k = 0$.
:::

:::try kaleidoscope
Two lines cross at $0$ at the angle $\alpha$, with $0 < \alpha < \pi$. A holomorphic function $f$ on the whole plane is real at each point of both lines. For which angles must $f$ be constant? Which functions are possible otherwise?
+++ A hint
We may turn the plane so that one line is the real one. What does this say of the coefficients $a_k$? What does the second line say?
+++ Ours
Let one line be the real one, and let the other have the direction $e^{i\alpha}$. Since $f$ is real for real $z$, all derivatives at $0$ are real, so all $a_k$ are real. On the second line $f(te^{i\alpha}) = \sum a_ke^{ik\alpha}t^k$ is real for all real $t$. So all $a_ke^{ik\alpha}$ are real too. If $a_k \ne 0$, then $e^{ik\alpha}$ is real, and $k\alpha$ is a multiple of $\pi$.

If $\frac\alpha\pi$ is not a fraction, this is possible only for $k = 0$, and $f$ is constant. If $\frac\alpha\pi = \frac pq$ in lowest terms, then $k$ must be a multiple of $q$. So $f(z) = g(z^q)$, where $g$ has real coefficients. Two mirrors at the angle of $60$ degrees leave just the functions of $z^3$.
:::

:::try wallpaper
A pattern on a wall repeats itself to the right and upwards. Let $f$ be holomorphic in the whole plane with $f(z + 1) = f(z)$ and $f(z + i) = f(z)$ for all $z$. What can $f$ be?
+++ Ours
All values of $f$ occur in the closed square with the corners $0, 1, 1 + i, i$. There $|f|$ has a largest value, as it is continuous. So $f$ is bounded in the whole plane, and by [Liouville's theorem](A:ana.complex.liouville) it is constant.

Whoever wants such a pattern must allow points where $f$ becomes infinite. [Then there are some](A:ana.elliptic.weierstrass).
:::

:::try area
Let $f$ be holomorphic on the disc $|z| < 1$, with $f'(0) = 1$, and let different points have different images. Show that the image has at least the area $\pi$. When is it exactly $\pi$?
+++ A hint
Near each point areas are stretched by the factor $|f'(z)|^2$. Write $f'$ as a power series.
+++ Another hint
What is the mean of $|f'(re^{it})|^2$ over $t$?
+++ Ours
Small squares are stretched by $|f'|$ in both directions. So [the area of the image](A:ana.lebesgue.change-of-variables) is $\int\int|f'(z)|^2$ over the disc. Let $f'(z) = \sum b_kz^k$ with $b_0 = f'(0) = 1$. In the mean over a circle the products of different powers give $0$, so the mean of $|f'|^2$ is $\sum|b_k|^2r^{2k}$. Multiply by $2\pi r$ and integrate from $0$ to $1$: the area is
$$\pi\sum_{k \ge 0}\frac{|b_k|^2}{k + 1} \ge \pi .$$
(It may be infinite.) It is $\pi$ only if all $b_k$ with $k \ge 1$ are $0$, and then $f(z) = z + c$.
:::

## Still open

Let $f$ be holomorphic on the disc $|z| < 1$ with $f'(0) = 1$. However wild $f$ is otherwise, its image always contains a whole disc of a certain radius that does not depend on $f$. [The radius $\frac1{12}$ always works](A:ana.conformal.bloch). What is the largest radius that always works? This is Landau's constant. One knows that it is more than $\frac12$ and at most $0.5433$, and many believe that the upper number is right, since it comes from a very regular pattern of triangles. Nobody has proved it. One has to be careful with such beliefs. For the discs that are covered without folds, Lars Ahlfors and Helmut Grunsky had made such a guess in 1937. In October 2026 [a paper](https://arxiv.org/abs/2610.16808) appeared that claims to prove that this guess is too large.

:::answer 3
Your answer. **Why does one complex derivative on an open set give all the others?**
:::

:::ours
To have a complex derivative means to take small squares to small squares, and a net with this property is stiff. Walk round a tiny square: what it costs is small compared with its area. Areas add up, so every round trip in a disc is free. Therefore the values on a circle determine all values inside, with the weight $\frac1{w - z}$. The point $z$ occurs only in this weight, and the weight can be differentiated as often as one likes. So the function can be, too. One derivative at each point of an open set was needed, because the walk leads through all of it. From the same formula comes the rest: the series that reaches to the nearest obstacle, the small piece that decides everything, and how little room is left for a function that grows slowly. And one pays for it: nothing can be cut, glued, or mirrored.
:::

:::found
- In a net of small squares two edges decide all knots, and every round trip is free.
- The rim of a disc knows the inside. Therefore one derivative gives all others.
- A derivative can be read at one step to the side, without losing digits.
- Holomorphic maps carry states of rest from an easy room to a hard one. At a tip that stands out the field grows like $r^{\pi/\beta - 1}$.
- A function that grows more slowly than $2^z$ and has whole values at $0, 1, 2, \dots$ is a polynomial.
- There are functions that end at a circle and cannot be continued at any point of it.
:::
