---
id: dev.ana.complex.winding.never-a-half
title: How can an integral take only whole numbers as values?
status: draft
commission: the reading "why-integral-only-whole-numbers" of the inquiry "residues" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.winding.never-a-half/checks/
mathematics: dev.ana.complex.winding.never-a-half/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Bend a wire into a closed curve in the plane, in any way you like, but made of finitely many smooth pieces. It may cross itself. Only the point $0$ must not lie on it. Then go once along the wire and add up

$$\int\frac{x\,dy - y\,dx}{2\pi(x^2 + y^2)} .$$

An integral is a sum of very many very small numbers, and it can have any value at all. And if one bends the wire a little, one expects the value to change a little. But this integral is always a whole number, such as $0$, $1$, $-1$ or $2$. It is never $\frac12$, and never $0.99$.

:::write guess line
What rounds the result? Try the unit circle, run through once and then twice. What do you think that the integral measures?
:::

## One small step

Stand at $0$ and look at somebody who walks along the wire. In a small step they go from $(x, y)$ to $(x + dx, y + dy)$. The triangle with these two points and $0$ has the area $\frac12(x\,dy - y\,dx)$, with a minus sign if the step goes to the right. If the step is small, this is also $\frac12r^2\,d\varphi$, where $r$ is the distance and $d\varphi$ the small angle by which you turn your head.

:::pause
What does one summand of the integral say? What does the whole integral say?
+++
$x\,dy - y\,dx = r^2d\varphi$, and $r^2 = x^2 + y^2$. So one summand is $\frac{d\varphi}{2\pi}$, the change of the direction, measured in full turns. The integral adds up all these changes. It says how far you have turned your head.
:::

:::recall guess
At the end the walker is back where they began, so you look in the old direction. Then you have turned by a whole number of rounds. Nothing has been rounded. The integral cannot be a half, because the direction would then be the opposite one.
:::

With complex numbers the same thing is shorter. If $z = re^{i\varphi}$, then $\frac{dz}z = \frac{dr}r + i\,d\varphi$. The first part adds up to $0$ on a closed way, because $\ln r$ comes back. So for a closed path $\gamma$ around any point $a$ in the place of $0$, the number of turns is

$$n(\gamma, a) = \frac1{2\pi i}\int_\gamma\frac{dz}{z - a} .$$

:::aloud
$n(\gamma, a)$ | the winding number of gamma about a
:::

It is called the *winding number*. In a [round trip about a pole](/read/dev.ana.complex.residue-paths.beside-the-line) it says how often one has to pay.

## Three proofs

"You look in the old direction, so you have made whole turns." This is convincing. What must one know to make it a proof? There are three ways, and each of them uses something else.

**The exponential function rounds.** Let $\gamma \colon [0, 1] \to \mathbb C$ be a closed path without the value $0$, and let it be made of finitely many smooth pieces. Let $\phi(t) = \int_0^t\frac{\gamma'(s)}{\gamma(s)}\,ds$ be the integral up to the time $t$.

:::pause
Find the slope of $\gamma(t)e^{-\phi(t)}$. What follows for $\phi(1)$?
+++
The slope is $\gamma'e^{-\phi} - \gamma\frac{\gamma'}\gamma e^{-\phi} = 0$. So this function is constant, and $\gamma(1)e^{-\phi(1)} = \gamma(0)e^{-\phi(0)} = \gamma(0)$. As $\gamma(1) = \gamma(0) \ne 0$, we have $e^{\phi(1)} = 1$. So $\phi(1)$ is $2\pi i$ times a whole number.
:::

This proof needs no picture and no angle. It needs that $e^w = 1$ only holds for the multiples of $2\pi i$. And it needs a path that has slopes.

**The angle can be followed.** On the unit circle write a direction as $e(t) = e^{2\pi it}$. Then $t$ is the direction in full turns, and it is known only up to a whole number.

:::atom top.loops.path-lifting | Following the direction
Let $\alpha \colon [0, 1] \to S^1$ be a continuous path on the unit circle, and let $x$ be a real number with $e(x) = \alpha(0)$. Then there is exactly one continuous $\tilde\alpha \colon [0, 1] \to \mathbb R$ with $\tilde\alpha(0) = x$ and $e(\tilde\alpha(s)) = \alpha(s)$ for all $s$.
:::

:::write lift proof | Piece by piece
Prove it.
+++ hint
On the circle without one point there is a continuous choice of the angle. Cut $[0, 1]$ into pieces on which $\alpha$ moves only a little.
+++
A continuous function on $[0, 1]$ is [uniformly continuous](/atom/ana.cont.uniform). So one can cut $[0, 1]$ into finitely many intervals such that on each of them $\alpha$ stays within the distance $1$ from its value at the beginning. Then it stays in a half circle around this value. If we already know a $t_0$ with $e(t_0)$ equal to this value, then on the half circle there is a continuous choice of the angle with values between $t_0 - \frac14$ and $t_0 + \frac14$. So we can continue $\tilde\alpha$ over this interval. Begin with $x$, and go on from piece to piece.

If there are two such functions, their difference is continuous and has whole values. So it is constant, and at $0$ it is $0$.
:::

If $\gamma$ is closed, apply this to $\alpha = \frac\gamma{|\gamma|}$. Then $\tilde\alpha(0)$ and $\tilde\alpha(1)$ belong to the same direction, so their difference is a whole number. If the path has slopes, this is the integral of $\frac{d\varphi}{2\pi}$, so both proofs give the same number. But here no slope is needed. The winding number makes sense for *every* continuous closed path that avoids the point.

**One can count crossings.** Draw [a ray][^ray] from $0$ to infinity. Whenever the wire crosses it to the left, count $+1$. Whenever it crosses it to the right, count $-1$.

[^ray]: ![ray]
  A closed wire and a ray. Seen from $0$, the wire crosses the ray twice to the left (dark points) and once to the right (open point). The winding number is $2 - 1 = 1$.

:::pause
Why is this the same number? Look at the [graph of the followed angle][^graph]. (Let the path meet the ray only finitely often, and each time go from one side to the other. Let it begin outside the ray.)
+++
Measure the angle from the ray. Then the path is on the ray exactly when the followed angle is a whole number. Between two crossings it stays between two neighbouring whole numbers. At a crossing to the left it rises over a whole number, at a crossing to the right it falls below one. So the largest whole number below the angle changes in total by the number that we count. At the end the angle has the same distance from this whole number as at the beginning. So the angle itself has changed by the same amount.
:::

[^graph]: ![graph]
  The followed angle of the wire, in full turns. The points are the crossings. At the end the angle is higher by $1$ than at the beginning.

This is the best way for the eye. It does not need any calculation.

::proofs three-proofs

::live ana-complex/turns

::drills count

## It does not change

Bend the wire a little, so little that each of its points moves by less than its distance from $0$. Then the old place and the new one are the walker and the [dog on a short leash](/read/dev.ana.complex.argument.dog-on-a-leash): seen from $0$, their directions always differ by less than a quarter of a turn. At the end this difference is the old one. So both wires go round $0$ equally often, and the number does not change at all.

A larger bending can be cut into finitely many small ones of this kind, as long as the wire never touches $0$ on the way. For then it keeps a positive distance from $0$ all the time. While the wire runs through $0$, there is no number, and afterwards there may be another one. All this works just as well if the wire stays and the point $a$ moves, for only the arrow from the point to the wire counts.

:::atom ana.complex.residue-paths | The number of each region
Let $\gamma$ be a closed path in the plane, made of finitely many smooth pieces. For a point $a$ that is not on $\gamma$, the number $n(\gamma, a)$ is whole. It is the same for all $a$ in a connected set that does not meet $\gamma$.
:::

So one can write a number into each [region of the drawing][^regions].

[^regions]: ![regions]
  A closed curve that crosses itself once, run through counterclockwise. The regions have the winding numbers $0$, $1$ and $2$.

:::pause
What is the number of the region that goes to infinity? How does the number change if one steps over the wire, at a place where a single smooth piece of it passes?
+++
It is $0$. Take a point far away. From there the whole wire is seen in a small angle, so one cannot have turned around. Now take a short step over the wire. Compare two rays in the direction of the step, one from the point before it and one from the point behind it. Let the wire cross them only finitely often, each time from one side to the other. The first ray has one crossing more, the one that lies between the two points. If one steps over the wire from its right side to its left side, the number grows by $1$. In the other direction it falls by $1$. Where the wire passes several times, every passage counts for itself. So all numbers can be written down in a minute, beginning outside.
:::

::live ana-complex/turns show=regions

The number does not only stay the same if one bends the wire. It is the *only* thing that stays the same.

:::write homotopy proof | Equal numbers, one wire
Let $\gamma_0$ and $\gamma_1$ be two continuous closed paths that avoid $0$ and have the same winding number around $0$. Show that $\gamma_0$ can be bent into $\gamma_1$, without a cut and without touching $0$.
+++ hint
Follow the angle and the distance separately. Both are real functions.
+++
Write $\gamma_j(s) = r_j(s)\,e(\theta_j(s))$ with continuous $r_j > 0$ and continuous real $\theta_j$. For $0 \le t \le 1$ let

$$\begin{aligned}r &= (1 - t)r_0 + tr_1,\\\theta &= (1 - t)\theta_0 + t\theta_1,\end{aligned}$$

and let $\gamma_t(s) = r(s)\,e(\theta(s))$. This is never $0$, as $r > 0$. It is a closed path, because $r(1) = r(0)$ and $\theta(1) - \theta(0) = (1 - t)n + tn = n$, which is whole. Here we needed that the two numbers are equal.
:::

So up to bending, a closed way in the plane without $0$ is nothing but a whole number. One can also run through two loops one after the other. Then the numbers add up. (For a circle this is [the theorem on its fundamental group](/atom/top.loops.winding).)

::drills regions

## Is it the only one?

Near every point except $0$ the direction is a function $\varphi$ with [no jump][^friends], and $\frac{x\,dy - y\,dx}{x^2 + y^2}$ is its change $d\varphi$. If an integral adds up the changes of a function, only the two ends count.

[^friends]: But only near each point. Three friends who each write down the angle in one third of the plane cannot make their numbers agree. [Where is surjectivity lost?](/read/dev.top.sheaves.exact.around-the-lamp)

:::pause
"So for a closed way the result is always $0$." What is wrong?
+++
There is a function near each point, but there is no single function on the whole plane without $0$ that has all these changes. If one goes around, the pieces do not fit. The unit circle shows it: there the integral is $2\pi$.
:::

An expression $P\,dx + Q\,dy$ is called *closed* if near every point it is the change of a function. For functions $P$ and $Q$ with continuous derivatives this means $\frac{\partial Q}{\partial x} = \frac{\partial P}{\partial y}$. How many different closed expressions are there on the plane without $0$, if one does not count the changes $df$ of functions? One might expect many, for there are very many closed expressions.

:::atom ana.forms.winding | One hole, one integral
On the plane without $0$ let $\alpha = \dfrac{x\,dy - y\,dx}{2\pi(x^2 + y^2)}$. For every closed path made of finitely many smooth pieces, the integral of $\alpha$ is the winding number around $0$.

Let $\omega = P\,dx + Q\,dy$ be closed on the plane without $0$, with $P$ and $Q$ smooth. Then there are exactly one real number $c$ and a smooth function $f$ on the plane without $0$ with

$$\omega = c\,\alpha + df .$$

Here $c$ is the integral of $\omega$ once round the unit circle, counterclockwise.
:::

:::pause
Why? Use that the integral of a closed expression does not change if one bends the way. Let $\eta = \omega - c\,\alpha$. What is the integral of $\eta$ over a closed path?
+++
Every closed path with the winding number $n$ can be bent into the unit circle, run through $n$ times. So the integral of $\eta$ over it is $n$ times the one over the unit circle, and this is $c - c = 0$. So $\eta$ costs nothing on any closed path. Then one can define $f(p)$ as the integral of $\eta$ from a fixed point to $p$, for it does not depend on the way. And $df = \eta$.
:::

So the hole at $0$ is measured by one integral, and all others are multiples of it, up to something that costs nothing on closed ways. With $m$ holes there would be $m$ of them.

## Far away

Now we leave the plane. Take all power series $a_0 + a_1z + a_2z^2 + \cdots$ whose coefficients have a finite sum of squares $\sum|a_n|^2$. They form a space $H$ of infinite dimension. Each of them may be read as [a function on the circle][^boundary] $|z| = 1$ that has no waves with negative frequencies.

[^boundary]: The waves $z^n$ are perpendicular, so on the circle the partial sums have a limit in the sense of the mean square. This limit is a function that is determined up to a set of length $0$. The series need not converge at every point: $\sum\frac{z^n}{n + 1}$ has no sum at $z = 1$. To leave out the negative powers is [the perpendicular projection](/atom/ana.fredholm.toeplitz-products) to these functions.

Let $f$ be a continuous function on the circle. Multiply an element of $H$ by $f$, and leave out all negative powers of $z$ that arise. This is a linear map from $H$ to $H$, and it is called $T_f$. It may lose something in two ways. It may send elements to $0$. And there may be elements that it does not reach.

:::pause
Take $f(z) = z$, then $f(z) = \frac1z$. What is sent to $0$? What is not reached?
+++
$T_z$ sends $(a_0, a_1, a_2, \dots)$ to $(0, a_0, a_1, \dots)$. Only $0$ is sent to $0$. The constant term of the result is always $0$, so one dimension is not reached. And $T_{1/z}$ sends $(a_0, a_1, a_2, \dots)$ to $(a_1, a_2, \dots)$. Everything is reached, but the constants are sent to $0$.
:::

For some $f$, like $f = 0$, both losses are infinite. If both are finite, $T_f$ is called a *Fredholm operator*, and its *index* is the dimension of what is sent to $0$ minus the number of dimensions that are missing in the image. For $z$ it is $-1$, for $\frac1z$ it is $1$. For $z^n$ it is $-n$.

:::pause
Now let $f(z) = z - a$ with $|a| \ne 1$. For $|a| < 1$ the elements of $H$ have a value at $a$. What is the index of $T_f$? (For $|a| > 1$ you may use that $\frac1{z - a}$ is a power series with small coefficients.)
+++
Here no negative powers arise, so $T_f$ is simply the multiplication by $z - a$, and only $0$ is sent to $0$. If $|a| < 1$, all results are $0$ at $a$. Conversely, let $h = \sum h_nz^n$ in $H$ be $0$ at $a$. The quotient of $h$ and $z - a$ has the coefficients

$$b_j = h_{j + 1} + ah_{j + 2} + a^2h_{j + 3} + \cdots$$

So the sequence $(b_j)$ is the sum of the shifted sequences $(h_{j + 1 + r})_j$ with the factors $a^r$. None of these is longer than $h$, so the length of $(b_j)$ is at most $\frac1{1 - |a|}$ times that of $h$, and the quotient is in $H$. So exactly one dimension is missing, and the index is $-1$.

If $|a| > 1$, then $\frac1{z - a} = -\sum\frac{z^j}{a^{j + 1}}$, and the sizes of the coefficients have a finite sum. In the same way the product of this series with an element of $H$ is in $H$. So one can always divide by $z - a$. Nothing is missing, and the index is $0$.
:::

So the index changes exactly when $a$ goes over the circle. And there $f$ has a zero, and the winding number of its values around $0$ changes. This is no coincidence.

:::atom ana.fredholm.toeplitz | The theorem of Gohberg and Krein
Let $f$ be continuous on the circle $|z| = 1$, with complex values, and nowhere $0$. Let $n$ be the winding number around $0$ of the path of $f(z)$, while $z$ goes once round the circle counterclockwise. Then for $T_f$ both dimensions are finite, and the index of $T_f$ is $-n$.
:::

[The proof](/atom/ana.fredholm.toeplitz.proof) is the idea of this page, once more. The index is whole, and one can show that it does not change if $f$ is bent a little. So bend $f$ into $z^n$ without touching $0$, and for $z^n$ we have counted. Only the index is needed for this. For Fredholm operators in general, each of the two dimensions can jump if the operator changes a little, but both jump by the same amount.

If $f$ is a polynomial without zeros on the circle, then $n$ is [the number of its zeros inside](/read/dev.ana.complex.argument.dog-on-a-leash), counted with their orders. So we have the same whole number four times: as turns, as an integral, as a number of zeros and as a number of dimensions.

::drills index

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An integral is always whole if it adds up, in full turns and with signs, how one moves on a circle, and one is back at the end.
- Follow the angle as a real number. The place on the circle forgets the whole turns, and the followed angle remembers them.
- A whole number cannot change a little. So bend the problem until it is easy, and do not touch the forbidden place.
- What is a change near each point need not be a change on the whole. The difference measures a hole.
- If two dimensions can jump together, look at their difference.
:::

Where else does one count how often something is covered? For the circle we followed an angle. For a sphere there is no angle, and yet there is such a number. It is called the degree.

## Problems

:::write shares proof | A whole number made of shares
Let $f$ have the period $1$ and a continuous derivative, and let $|f(x)| = 1$ for all $x$. Let $c_k$ be [the shares](/read/dev.ana.fourier.bessel.the-constant-stays) of $f$, so $c_k = \int_0^1f(x)e^{-2\pi ikx}\,dx$.

1. Show that $\sum|c_k|^2 = 1$, and that $n = \sum k|c_k|^2$ is a whole number. Which one?
2. Let $\sum|k||c_k|^2 < 1$. Show that $f(x) = e^{2\pi ig(x)}$ with a continuous real function $g$ with the period $1$.
3. Find a function $f$ for which infinitely many $c_k$ are not $0$.
+++ hint
$\frac1f = \bar f$. The share of $e^{2\pi ikx}$ in $f'$ is $2\pi ik\,c_k$. Use [Parseval's identity](/read/dev.ana.fourier.unique.invisible-to-powers) for two functions.
+++
1. The first claim is Parseval's identity for $f$, because $\int_0^1|f|^2 = 1$. The second function in the identity may be another one:

   $$\int_0^1f'(x)\overline{f(x)}\,dx = \sum_k2\pi ik\,c_k\overline{c_k} .$$

   As $|f| = 1$, we have $\bar f = \frac1f$. So the left side is $\int\frac{f'}f$, and this is $2\pi i$ times the winding number of the path $f$ around $0$. So $n$ is this winding number.

2. $|n| \le \sum|k||c_k|^2 < 1$, so $n = 0$. Follow the angle: $f(x) = e(g(x))$ with a continuous real $g$ on $[0, 1]$, and $g(1) - g(0) = n = 0$. So $g$ can be continued with the period $1$.
3. For example $f(x) = e^{2\pi i\sin2\pi x}$. If only finitely many shares were not $0$, then $f$ would be a finite sum of powers of $z = e^{2\pi ix}$ with exponents between $-m$ and $m$, for some $m$. As a finite sum of waves $f$ makes sense for complex $x$ too, and grows for $x = iy$ and $y \to -\infty$ at most like $e^{2\pi m|y|}$. But by the [identity theorem](/read/dev.ana.complex.identity.halving-each-time) it is $e^{2\pi i\sin2\pi x}$ also there, and $2\pi i\sin(2\pi iy) = -\pi(e^{2\pi y} - e^{-2\pi y})$. For $y \to -\infty$ this exponent grows like $\pi e^{2\pi|y|}$, so $f$ grows faster than every such bound.
:::

:::write weather proof | Two places with the same weather
At each moment there are two places on the earth, exactly opposite each other, with the same temperature and the same air pressure. Let the earth be a sphere, and let both depend continuously on the place.

1. Let $h$ be a continuous function on the circle with values in the plane without $0$, and let $h(-z) = -h(z)$ for all $z$. Show that its winding number around $0$ is odd.
2. Write temperature and pressure at the place $p$ as a point $g(p)$ in the plane, and look at $g(p) - g(-p)$. Suppose that this is never $0$. Go along the equator, and find a contradiction.
+++ hint
In the first part follow the angle on a half circle. In the second part move the equator to the north pole.
+++
1. Let $\theta(s)$ be the followed angle of $h(e^{2\pi is})$ in full turns, for $0 \le s \le 1$. For $s \le \frac12$ the points at $s$ and $s + \frac12$ are opposite, so $h$ has opposite directions there. So $\theta(s + \frac12) - \theta(s) - \frac12$ is a whole number $k$. It depends continuously on $s$, so it is the same for all $s$. Then

   $$\begin{aligned}&\theta(1) - \theta(0)\\&\quad= \bigl(\theta(1) - \theta(\tfrac12)\bigr) + \bigl(\theta(\tfrac12) - \theta(0)\bigr)\\&\quad= 2\bigl(k + \tfrac12\bigr) = 2k + 1 .\end{aligned}$$

2. Let $h(p) = g(p) - g(-p)$. This is continuous, and $h(-p) = -h(p)$. On the equator its winding number is odd, by the first part. Now move the equator through the circles of latitude to the north pole. On the way $h$ is never $0$, so the winding number does not change. At the pole the path stays at one point, and the number is $0$. But $0$ is not odd. So $h(p) = 0$ at some place $p$, and there $g(p) = g(-p)$.
:::
