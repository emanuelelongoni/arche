---
id: dev.ana.complex.goursat.round-trip
title: When does a round trip cost nothing?
status: draft
commission: the reading "when-does-a-round-trip-cost-nothing" of the inquiry "holomorphic" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.goursat.round-trip/checks/
mathematics: dev.ana.complex.goursat.round-trip/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Walk round the triangle with the corners $0$, $4$ and $3i$, in this order and back to $0$. Every step is a small complex number. Multiply each step by the place where you are, and add everything up. If the length of the longest step tends to $0$, the sum tends to $0$.

Now go round once more, but multiply each step by the mirror image $\bar z$ of the place $z$ instead. Now the sums tend to $12i$.

The triangle has the area $6$. Try the second walk with another triangle, somewhere else in the plane. Again you will find $2i$ times the area, if you go round counterclockwise.

:::write guess line
What will the second walk give round the square with the corners $0$, $1$, $1 + i$ and $i$? And round the circle $|z| = 1$? Say what you expect, and how you would find out.
:::

## Adding up steps

First we say what is added. A [path][^path] $\gamma$ is at the time $t$ at the place $\gamma(t)$. In a short time $\Delta t$ it makes nearly the step $\gamma'(t)\,\Delta t$. We multiply it by the value of a continuous function $f$ at the place, and add. In the limit this is an integral.

$$\int_\gamma f(z)\,dz = \int_a^b f(\gamma(t))\,\gamma'(t)\,dt .$$

[^path]: A continuous map $\gamma$ from an interval $a \le t \le b$ to the plane, made of finitely many pieces with a continuous derivative. If $\gamma(a) = \gamma(b)$, it is *closed*. The integral of a function with complex values is found for the real and the imaginary part.

The multiplication is one of complex numbers. So a step upwards counts as $i$ times as much as a step to the right.

How large can the result be? If $|f| \le M$ on the path, each product has at most the absolute value $M$ times the length of the step. So the absolute value of the integral is [at most $M$ times the length of the path][^length].

[^length]: The length is the integral of the speed $|\gamma'(t)|$. On the way back every small step has the opposite sign. So in the limit the integral along the way back is minus the integral.

:::pause
Go straight from $u$ to $v$. What does the walk with $f(z) = \bar z$ give?
+++
$\gamma(t) = u + t(v - u)$ for $0 \le t \le 1$, with the constant velocity $v - u$. So the result is $(v - u)$ times the integral of $\bar u + t(\bar v - \bar u)$, and this is the mean value of $\bar z$ at the two ends:

$$(v - u) \cdot \frac{\bar u + \bar v}2 .$$

For the triangle at the beginning this gives $4 \cdot 2 = 8$, then $(3i - 4) \cdot \frac{4 - 3i}2 = -\frac72 + 12i$, and then $(-3i) \cdot (-\frac32i) = -\frac92$. Together $12i$.
:::

## Two reasons and a remainder

When does a round trip give $0$? One reason is old. Suppose that $f$ is the complex derivative of a function $F$, an *antiderivative* of $f$. Then $F(\gamma(t))$ has the velocity $f(\gamma(t))\,\gamma'(t)$. The integral of a velocity is [the difference between the end and the beginning][^milometer]:

$$\int_\gamma f(z)\,dz = F(\gamma(b)) - F(\gamma(a)) .$$

[^milometer]: [Why are area and slope inverse to each other?](/read/dev.ana.integral.fundamental-one.broken-milometer) Use it for the real and for the imaginary part, and on each piece of the path.

Only the two ends count. If they are the same point, the result is $0$. The function $z$ has the antiderivative $\frac{z^2}2$. That is why the first walk had to end with $0$, on every closed path. The same is true for every function $c + az$ with constants $c$ and $a$.

And $\bar z$? If it had an antiderivative, it could not give $12i$. What it gives round a triangle can be calculated with the formula for a straight way.

:::atom ana.plane.loop-area | What a triangle picks up
Let $\gamma$ run once round a triangle of area $S$, counterclockwise. For all complex numbers $a$, $b$, $c$

$$\int_\gamma (c + az + b\bar z)\,dz = 2i\,b\,S .$$

If $\gamma$ runs clockwise, the result is $-2i\,b\,S$.
:::

:::write sides proof | The three sides
Let the corners be $p$, $q$, $r$, counterclockwise. The area of the triangle is half the imaginary part of $\overline{(q - p)}\,(r - p)$.

1. Show that $(v - u)(\bar u + \bar v) = |v|^2 - |u|^2 + 2i\,\mathrm{Im}(\bar uv)$.
2. Add this for the three sides, and compare with the area.
3. Why does it not matter where the triangle lies?
+++ hint
$\bar uv - u\bar v$ is a number minus its conjugate.
+++
1. Multiply out: $v\bar u + v\bar v - u\bar u - u\bar v$. The terms $\bar uv - u\bar v$ are $2i$ times the imaginary part of $\bar uv$.
2. In the sum the squares cancel. Half of the sum is $i\,\mathrm{Im}(\bar pq + \bar qr + \bar rp)$. For the area multiply out $(\bar q - \bar p)(r - p) = \bar qr - \bar qp - \bar pr + |p|^2$. As $\mathrm{Im}(-\bar uv) = \mathrm{Im}(\bar vu)$, its imaginary part is $\mathrm{Im}(\bar qr + \bar pq + \bar rp)$, and this is $2S$. So $\bar z$ gives $2iS$. The part $c + az$ gives $0$.
3. If the triangle is moved by $m$, then $\bar z$ grows by the constant $\bar m$ at corresponding places. A constant costs nothing on a round trip.
:::

Now remember [what a map of the plane does near a point][^arrows]. If the map has a derivative there as a map of the plane, a small step $h$ becomes nearly $ah + b\bar h$, and there is a complex derivative exactly if the part with $\bar h$ is missing. *It is just this part of $c + ah + b\bar h$ that a trip round a triangle is charged for.*

[^arrows]: Every linear map of the plane has exactly one such form. [What does complex differentiability say about directions?](/read/dev.ana.complex.cauchy-riemann.square-every-point)

So here is a bold guess. If a function has a complex derivative at *every* point of a disc, then every round trip in the disc should cost nothing.

::drills steps

## Very many small triangles

Let $f$ be holomorphic on an open set $U$, and let $\Delta$ be a triangle that lies in $U$ together with its inside. Write $I(\Delta)$ for the integral once round it.

Here is a plan. Cut $\Delta$ into four parts through the midpoints of the sides. Go round all four in the same sense. [Every inner side is used twice, in opposite directions][^cancel], and cancels. So $I(\Delta)$ is the sum of the four integrals. Cut the parts again, and so on. In the end there are very many very small triangles. On each of them $f$ is nearly $c + az$, so each has nearly the integral $0$. So the sum is $0$?

[^cancel]: ![cancel]
  Four walks. On the inner sides one goes both ways, and only the outer sides remain.

:::pause
How small is a single error? Near $z_0$ let $f(z) = f(z_0) + f'(z_0)(z - z_0) + \rho(z)$ with $|\rho(z)| \le \varepsilon\,|z - z_0|$. Take a small triangle that contains $z_0$, with the circumference $\ell'$ and the diameter $d'$. How large can its integral be? How many such errors are added after cutting $n$ times?
+++
The first two terms cost nothing. On the triangle $|\rho(z)| \le \varepsilon d'$, so the absolute value of the integral is at most $\varepsilon d'\ell'$. After $n$ cuts we have $d' = 2^{-n}d$ and $\ell' = 2^{-n}\ell$, so one error has at most the absolute value $4^{-n}\varepsilon d\ell$. There are $4^n$ triangles. So together they have at most the absolute value $\varepsilon d\ell$, as small as one likes.
:::

This looks like a proof. But it has a gap. How small a triangle must be, so that $|\rho(z)| \le \varepsilon|z - z_0|$ holds on it, depends on the point $z_0$. We know that it is small enough *some time*, at each point. We do not know that there is one size which is small enough for all points at once. If the derivative $f'$ were continuous, one could show it. We have not assumed that.

## Follow the worst part

Then let us not look at all triangles, but at one. Which one? *The worst.*

One of the four parts must have at least a quarter of the integral, in absolute value. Call it $\Delta_1$. Cut it, and again take a part with at least a quarter of what $\Delta_1$ has. So we get [a nest of triangles][^nest] $\Delta \supseteq \Delta_1 \supseteq \Delta_2 \supseteq \cdots$ with

$$|I(\Delta)| \le 4^n\,|I(\Delta_n)| .$$

[^nest]: ![nest]
  Always one of the four parts. The triangles shrink to one point.

:::write worst proof | The end of the nest
1. Show that there is a point $z_0$ that lies in all the triangles $\Delta_n$.
2. Let $\varepsilon > 0$. Show for large $n$ that $|I(\Delta_n)| \le \varepsilon\,4^{-n}d\ell$, where $d$ is the diameter of $\Delta$ and $\ell$ its circumference.
3. Conclude. Where did you use that $f$ has a complex derivative? At how many points?
+++ hint
Choose a point in each triangle. What is bounded piles up somewhere.
+++
1. Choose a point $z_n$ in each $\Delta_n$. These points are bounded, so [a subsequence converges][^pile] to a point $z_0$. From the place $n$ on, all points of the sequence lie in $\Delta_n$. This triangle contains its border, so $z_0$ lies in it, too.
2. As $z_0$ lies in $\Delta$, it lies in $U$, and $f$ has a complex derivative there. So $|\rho(z)| \le \varepsilon|z - z_0|$ near $z_0$. For large $n$ the whole triangle $\Delta_n$ is so near. Its diameter is $2^{-n}d$ and its circumference $2^{-n}\ell$. Now calculate as above.
3. $|I(\Delta)| \le 4^n|I(\Delta_n)| \le \varepsilon d\ell$ for every $\varepsilon > 0$. So $I(\Delta) = 0$. That $f$ is continuous we used on all the triangles, so that the integrals exist. Beyond that the derivative was used at one point only, $z_0$. But we did not know in advance which point it would be.
:::

[^pile]: [In how many ways can one say that the line has no gaps?](/read/dev.ana.line.equivalent-forms.six-promises) Use it first for the real parts, and then for the imaginary parts of the chosen points.

:::atom ana.complex.goursat | A triangle costs nothing
Let $f$ be holomorphic on the open set $U$, and let the triangle $\Delta$ lie in $U$ together with its inside. Then the integral of $f(z)\,dz$ once round $\Delta$ is $0$.
:::

The many triangles needed one size for all points. The worst one needs only what is true at each point. This way of thinking serves wherever a quantity is added up from its parts: if there is a fault somewhere, follow it into the smaller and smaller part where it is worst, and look at the point where you arrive.

:::pause
Let $f$ be continuous on $U$, and let it have a complex derivative at every point of $U$ except one point $p$, about which we know nothing. Is $I(\Delta) = 0$ still true if $p$ lies in $\Delta$?
+++
Yes. If the corners of $\Delta$ lie on one line, all steps cancel. Otherwise cut $\Delta$ into $4^n$ small triangles. A small triangle without $p$ has the integral $0$. [At most six][^six] of them contain $p$. Let $|f| \le M$ on $\Delta$. Then the integral round each of these has at most the absolute value $M\,2^{-n}\ell$. So $|I(\Delta)| \le 6M\,2^{-n}\ell$ for every $n$, and this tends to $0$.
:::

[^six]: Six, if $p$ is a corner of the small triangles in the inside of $\Delta$. [Cauchy's formula](/read/dev.ana.complex.cauchy-formula.four-points) needs one such point.

::drills triangles

## From triangles to all closed paths

A circle is not a triangle, and a closed path may cross itself many times. Must one cut everything into triangles? No. There is a better way: *we build an antiderivative.* Then every closed path costs nothing at once.

Let $D$ be an open disc with the centre $a$, and let $f$ be continuous on $D$, with $I(\Delta) = 0$ for every triangle in $D$. If there is an antiderivative $F$ with $F(a) = 0$, we know its values: $F(z)$ must be the integral along any path from $a$ to $z$. So take the simplest path, [the straight one][^spoke].

[^spoke]: ![spoke]
  Two ways from $a$ to $z + h$. The triangle says that they give the same.

:::pause
Let $F(z)$ be the integral of $f$ along the segment from $a$ to $z$. What does the triangle with the corners $a$, $z$ and $z + h$ say about $F(z + h) - F(z)$? Why is $F'(z) = f(z)$?
+++
The way from $a$ to $z$, to $z + h$ and straight back to $a$ costs nothing. (If the three points lie on a line, all steps cancel.) So $F(z + h) - F(z)$ is the integral along the short segment from $z$ to $z + h$. If $f$ had the constant value $f(z)$ there, this would be $f(z)\,h$. The absolute value of the error is at most $|h|$ times the largest value of $|f(w) - f(z)|$ on the segment. Divide by $h$: the error tends to $0$, because $f$ is continuous.
:::

It is the milometer once more. On the line, whoever makes a detour from $a$ to $z$ goes back over the same ground, and the detour cancels. In the plane there are many ways, and the triangles say that it does not matter which one we take.

:::atom ana.complex.primitive | An antiderivative on a disc
Let $D$ be an open disc, and let $f$ be continuous on $D$, with the integral $0$ round every triangle in $D$. Then there is a holomorphic function $F$ on $D$ with $F' = f$. So the integral of $f$ along *every* closed path in $D$ is $0$.
:::

::proofs round

:::recall guess
Round the square $\bar z$ gives $2i$, because one can cut the square into two triangles. For the circle calculate it directly. With $\gamma(t) = e^{it}$ the velocity is $ie^{it}$, and $\bar\gamma(t) = e^{-it}$. So one adds up the constant $i$ from $0$ to $2\pi$, and gets $2\pi i$. Again this is $2i$ times the area, which is $\pi$.
:::

## A hole

On the circle $|z| = 1$ we have $\bar z = \frac1z$. So $\frac1z$ also gives $2\pi i$ there. But $\frac1z$ is holomorphic wherever it is defined!

:::pause
Why is this no contradiction? What does $\frac1z$ give round the circle $|z| = r$?
+++
The function is not defined at $0$. No disc that contains the circle lies in the set where $\frac1z$ is holomorphic. And the theorem on triangles asks for the triangle *together with its inside*.

With $\gamma(t) = re^{it}$ we add up $\frac1{re^{it}} \cdot ire^{it} = i$. The result is $2\pi i$ for every $r$. (With $\bar z$ it would be $2\pi i\,r^2$.)
:::

So $\frac1z$ has no antiderivative on the plane without $0$. But on every disc that does not contain $0$ it has one. In such a disc one can choose [a logarithm][^log]. If one goes once round $0$, counterclockwise, and takes the logarithm along, one comes back with another one, larger by $2\pi i$. That is what the round trip costs. Whether *every* closed path costs nothing does not depend on the function alone, but also on the holes of the place where it lives.

::live ana-complex/trip

[^log]: A holomorphic function $F$ with $e^{F(z)} = z$. Then $F'(z)e^{F(z)} = 1$, so $F'(z) = \frac1z$. Conversely, let $P$ be an antiderivative of $\frac1z$ on the disc. The derivative of $ze^{-P(z)}$ is $0$, so this is a constant, and it is not $0$. Add a suitable constant to $P$, and $e^{P(z)} = z$. As $e^{2\pi i} = 1$, with $F$ also $F + 2\pi i$ is a logarithm.

::drills holes

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An integral along a path adds up steps, each multiplied by the value of the function at its place. Its absolute value is at most the largest value of $|f|$ times the length.
- If there is an antiderivative, only the ends count.
- $\bar z$ measures area. Near a point $f$ is almost $c + ah + b\bar h$, if it has a derivative as a map of the plane. Of these three terms only $b\bar h$ costs anything on a triangle. A complex derivative makes $b = 0$, and then only the small remainder is left to estimate.
- To show that a triangle costs nothing if the function is holomorphic on it and inside, follow the worst of its parts. Then a derivative at every single point is enough, and nothing about its continuity is needed.
- If all triangles in a disc cost nothing for a continuous function, it has an antiderivative there, and all closed paths in the disc cost nothing.
- $\frac1z$ costs $2\pi i$ once round $0$, counterclockwise, however small the circle is.
:::

## Problems

:::write area proof | A function that measures area
Let $D$ be an open disc. Find all continuous functions $f$ on $D$ with this property: round every triangle in $D$, counterclockwise, the integral of $f$ is the area of the triangle.
+++ hint
You know one of them. What can the difference of two of them be?
+++
$\frac{\bar z}{2i}$ is one. If $f$ is another one, then $g(z) = f(z) - \frac{\bar z}{2i}$ is continuous and gives $0$ round every triangle. So on $D$ it is the derivative of a holomorphic function $F$. Conversely, a continuous function $F'$ with a holomorphic $F$ gives $0$ round every triangle. So the functions are

$$f(z) = \frac{\bar z}{2i} + F'(z)$$

with $F$ holomorphic on $D$ and $F'$ continuous.
:::

:::write flow proof | Work and outflow
Water moves in the plane, and at the point $z$ it has the velocity $v(z) = p + iq$, which does not change in time. The function $v$ is continuous. Let $\gamma$ be a closed path without crossings, run through counterclockwise. A small step is $dz = dx + i\,dy$.

1. Show that $\bar v\,dz = (p\,dx + q\,dy) + i\,(p\,dy - q\,dx)$. The first bracket adds up to how much the water moves *along* the path, the *circulation*. What does the second one measure?
2. Calculate the integral of $\bar v$ round a triangle for $v(z) = z$ and for $v(z) = iz$. Describe the two flows.
3. Let $\bar v$ be holomorphic on a disc. What does this say about the flow? Which flow belongs to $\bar v = \frac1z$?
+++ hint
The arrow $(dy, -dx)$ is the step after a quarter turn to the right.
+++
1. Multiply $(p - iq)(dx + i\,dy)$ out. The arrow $(dy, -dx)$ points to the right of the path, and so out of the region, and it is as long as the step. The product $p\,dy - q\,dx$ is the amount of water that crosses the step from the inside to the outside, in one unit of time and for a depth of $1$. Water that crosses it inwards counts negatively. So the imaginary part is the outflow minus the inflow, and we call it the outflow for short.
2. For $v = z$ we have $\bar v = \bar z$, and the integral is $2iS$. No circulation, and an outflow of twice the area: the water runs away from $0$ and becomes faster, so everywhere new water must be added. For $v = iz$ we have $\bar v = -i\bar z$, and the integral is $-i \cdot 2iS = 2S$. No outflow, but a circulation: the plane turns like a disc.
3. Then every closed path in the disc gives $0$. Nowhere in the disc is water added or taken away, and round no closed path in it is there a circulation. For $\bar v = \frac1z$, where $z \ne 0$, we get $v = \frac1{\bar z} = \frac z{|z|^2}$. The water comes out of the point $0$ and runs away on all sides, more and more slowly. Outwards through every circle around $0$ there flows the same amount, $2\pi$. At $0$ there is a source.
:::
