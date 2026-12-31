---
id: dev.geo.circles.touch.where-are-six
title: How many circles touch three given circles?
status: draft
commission: the reading "how-many-touch" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.touch.where-are-six/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.radii.never-a-quarter]
---

Put three coins of radius $1$ with their centres at $(0, 0)$, $(4, 0)$ and $(0, 4)$. [Exactly eight circles touch all three.][^eight]

[^eight]: ![eight]
  The eight circles in four pairs. In each picture the two circles touch the coins in opposite ways.

Now push the coins together until each one touches the two others. We know [this case](/read/dev.geo.circles.radii.never-a-quarter): apart from the coins themselves there are only two circles that touch all three. *Where have the six others gone?*

:::write guess line | Write your guess
Push slowly and watch one of the eight. What can become of it?
:::

::live geo-circles/own-touch

## From inside or from outside

A circle that touches a coin does it from outside, or the coin lies in it (or it lies in the coin). For three coins there are $2 \cdot 2 \cdot 2 = 8$ ways to choose. That looks like the whole answer, but we shall see that it is not.

Let the coin number $i$ have the centre $a_i$ and the radius $r_i$, and let the circle that we look for have the centre $x$ and the radius $\rho > 0$. It touches from outside if $|x - a_i| = \rho + r_i$. It touches from inside if $|x - a_i| = |\rho - r_i|$ and it is not the coin itself.

:::pause
Write both cases as one equation, with a sign $\varepsilon_i$ and without an absolute value of $\rho$.
+++
$|x - a_i|^2 = (\rho + \varepsilon_ir_i)^2$. For $\varepsilon_i = 1$ it touches from outside and for $\varepsilon_i = -1$ from inside. *But for $\varepsilon_i = -1$ the coin itself is also a solution*, and we must not count it.
:::

So for a fixed choice of the three signs we have three equations for the three unknowns, two coordinates of $x$ and $\rho$. All three are quadratic.

:::pause
Subtract the first equation from the second one. What is left? How many solutions can there be, if the three centres do not lie on one line?
+++
$|x|^2$ and $\rho^2$ cancel. *What is left is linear in $x$ and $\rho$.* So from the three equations one gets two linear ones and keeps one quadratic one. If the centres do not lie on one line, one can solve the two linear equations for the two coordinates of $x$. So $x = \rho p + q$ with fixed $p$ and $q$. Put this into the first equation: it is an equation of degree at most two for $\rho$. [It is never $0 = 0$](/atom/geo.inversion.apollonius.proof), so there are at most two real solutions.
:::

This looks like two solutions for each of the $8$ choices, so up to $16$. But we have been too generous.

:::pause
What happens to the equations if one replaces $\rho$ by $-\rho$ and all three signs by their opposites?
+++
Nothing, because $(-\rho - \varepsilon_ir_i)^2 = (\rho + \varepsilon_ir_i)^2$. *So opposite choices have the same solutions, up to the sign of $\rho$.* The at most two solutions of the equation for $\rho$ belong to the two choices together: those with $\rho > 0$ to the one, those with $\rho < 0$ to the other. (For $\rho = 0$ there is no circle.)
:::

So there are four pairs of choices with at most two circles each.

:::atom geo.inversion.apollonius | At most eight
Let three circles have centres that do not lie on one line. Then at most eight circles touch all three. For three circles of radius $1$ with the centres $(0, 0)$, $(4, 0)$ and $(0, 4)$ there are exactly eight.
:::

The problem is named after Apollonius of Perga, who solved it in a book that is lost.

::drills signs

## The eight circles

:::pause
Find the circles that touch all three coins in the same way.
+++
$x$ has the same distance from all three centres, so $x = (2, 2)$ and $|x|^2 = 8$. So $\rho + \varepsilon = \pm2\sqrt2$. For $\varepsilon = 1$ the radius is $2\sqrt2 - 1$, for $\varepsilon = -1$ it is $2\sqrt2 + 1$.
:::

Now let the first coin be touched from outside and the other two from inside. The differences of the equations are $8x_1 - 16 = 4\rho$ and $8x_2 - 16 = 4\rho$. So $x_1 = x_2 = 2 + \frac\rho2$. Put this into $|x|^2 = (\rho + 1)^2$:

$$2\Bigl(2 + \frac\rho2\Bigr)^2 = (\rho + 1)^2, \qquad\text{that is}\qquad \rho^2 - 4\rho - 14 = 0 .$$

The solutions are $\rho = 2 \pm 3\sqrt2$. The positive one is about $6.24$. The negative one, about $-2.24$, belongs to the opposite choice: a circle of radius $3\sqrt2 - 2$ that touches the first coin from inside and the others from outside.

The other two pairs, in which the second or the third coin is the special one, give the radius $\sqrt{\frac{28}3} \approx 3.06$ four times. Together there are $2 + 2 + 4 = 8$.

::drills eight

## What becomes of six

Now the coins touch each other. We could solve the equations again. But we have [vectors for circles](/read/dev.geo.circles.vectors.circle-and-line), and with them one sees more. Let $v_1, v_2, v_3$ be the vectors of the coins with positive first entries. Then $\langle v_i, v_i\rangle = 1$, and $\langle v_i, v_j\rangle = -1$ for $i \ne j$.

Let $u$ be the vector of another circle, also with a positive first entry. It touches the coin $i$ from outside if $\langle u, v_i\rangle = -1$ and from inside if $\langle u, v_i\rangle = 1$. The vector $-u$ describes the same circle, and its products have the opposite signs. So here, too, opposite choices belong together, and a solution $u$ with a negative first entry is a circle that touches in the opposite ways. With the signs all equal to $-1$ we found $u = n \pm 2d$ with $n = v_1 + v_2 + v_3$. These are the two that remain.

:::pause
Now take the pair in which the first coin is the special one: $\langle u, v_1\rangle = 1$, $\langle u, v_2\rangle = \langle u, v_3\rangle = -1$. Guess one solution $u_0$ of these three linear equations. What is $\langle u_0, u_0\rangle$?
+++
$u_0 = v_1$. Indeed $\langle v_1, v_1\rangle = 1$ and $\langle v_1, v_2\rangle = \langle v_1, v_3\rangle = -1$. *It is the coin itself.* Its length is already the right one, $\langle u_0, u_0\rangle = 1$.
:::

All solutions of the linear equations are $u_0 + td$, where $d$ is perpendicular to $v_1, v_2, v_3$ and has the length $1$. The quadratic equation says $1 + t^2 = 1$. So $t = 0$, and *it is a double solution*. Before, the two solutions were different, and now they are both the same coin.

:::pause
So where did the six go?
+++
There are four pairs of circles. In one pair both remain. In each of the three other pairs there is one special coin, and *both circles of the pair become this coin*. Each coin swallows two of the six.
:::

:::atom geo.circles.fourth-circle | If they touch each other
Let three circles or lines touch each other in three different points. Then exactly two other circles or lines touch all three.
:::

So the bound eight and the bound two do not contradict each other. For coins of radius $1$ in our two positions four quadratic equations have two solutions each, if one counts double solutions twice. Only a coin does not count as a circle that touches itself.

::drills six

## Do the signs count the circles?

In the example each of the eight choices of signs gave exactly one circle. *This is not always so.* Take the centres $(2, 0)$, $(-2, 0)$ and $\bigl(0, \frac1{10}\bigr)$ with the radii $1$, $1$ and $\frac12$.

:::pause
Look for the circles that touch all three from outside. The centre is $(0, y)$. Then $y^2 + 4 = (\rho + 1)^2$ and $\bigl(y - \frac1{10}\bigr)^2 = \bigl(\rho + \frac12\bigr)^2$. Solve this.
+++
The second equation gives $y = \rho + \frac35$ or $y = -\rho - \frac25$.

In the first case $\rho^2 + \frac65\rho + \frac9{25} + 4 = \rho^2 + 2\rho + 1$, so $\frac45\rho = \frac{84}{25}$ and $\rho = \frac{21}5$. In the second case $\rho^2 + \frac45\rho + \frac4{25} + 4 = \rho^2 + 2\rho + 1$, so $\frac65\rho = \frac{79}{25}$ and $\rho = \frac{79}{30}$.

*Both are positive.* So two circles touch all three from outside, one above and one below, and none touches all three from inside.
:::

So the right count is by pairs of choices and not by choices. The bound eight is still right, but the reason "each circle belongs to one choice of signs, and there are eight choices" is wrong. It would need that each choice has at most one solution.

::drills count

:::write whole-proof proof | At most eight
Three circles have the centres $a_1, a_2, a_3$, which do not lie on one line, and the radii $r_1, r_2, r_3$. Prove without looking back that at most eight circles touch all three. You may use that the equation for $\rho$ that comes up at the end is never $0 = 0$.
+++ hint
Fix the signs. Which terms disappear when one subtracts two of the equations? Which choices of signs belong together?
+++
A circle with the centre $x$ and the radius $\rho > 0$ that touches all three satisfies $|x - a_i|^2 = (\rho + \varepsilon_ir_i)^2$ for $i = 1, 2, 3$ with signs $\varepsilon_i$. Fix the signs and allow all real $\rho$. Subtract the first equation from the two others. This gives
$$\begin{gathered}
2(a_1 - a_i) \cdot x + |a_i|^2 - |a_1|^2 \\[2pt]
= 2\rho(\varepsilon_ir_i - \varepsilon_1r_1) + r_i^2 - r_1^2 \qquad (i = 2, 3) .
\end{gathered}$$
As $a_1 - a_2$ and $a_1 - a_3$ are independent, one can solve for $x$ and gets $x = \rho p + q$. The first equation becomes one of degree at most two for $\rho$, and it is not $0 = 0$. So there are at most two solutions $(x, \rho)$ with real $\rho$.

If one replaces $\rho$ by $-\rho$ and all signs by their opposites, the equations stay the same. So the solutions with $\rho > 0$ for opposite choices are together at most two. There are four pairs of opposite choices, so there are at most eight circles.
:::

:::recall guess
In each of three pairs there is one special coin, and in the end both circles are this coin. [On the way the radius of one of the two grows beyond all bounds. For a moment this circle is a line, and then it comes back from the other side.][^line] Two of the six vanish into each coin. This was your guess:
:::

[^line]: Let $H$ be the distance of the special centre from the line through the two other centres. While one pushes, $H$ goes from more than $2$ down to $\sqrt3$. For $H = 2$ the line in the middle between the special centre and the two others is at the distance $1$ from all three centres, so it touches all three coins. Put the centres at $(0, 0)$, $(H, a)$ and $(H, b)$. Then the equation for $\rho$ is $\bigl(\frac4{H^2} - 1\bigr)\rho^2 + \frac{2ab}{H^2}\rho + \dots = 0$. The first coefficient changes its sign at $H = 2$, and there the second one is not $0$, because the coins are still apart, so $a, b \ne 0$. So one solution stays finite, and the other goes to infinity and comes back with the other sign. Its circle really becomes this line. For its centre $(x, y)$ satisfies $x = \frac{H^2 - ab - 4\rho}{2H}$ and $y = \frac{a + b}2$. Its equation is $X^2 + Y^2 - 2xX - 2yY + 1 - 2\rho = 0$. Divide by $2\rho$ and let $H$ go to $2$ and $|\rho|$ to infinity. Then $\frac x\rho$ goes to $-1$, and $X - 1 = 0$ is left.

That for fixed signs there are at most two solutions is a case of something general. The two linear equations describe a line, and the third one a surface of degree two, and a line meets it in at most two points or lies in it. For if one puts the points $P + tV$ of the line into the equation of the surface, one gets a polynomial in $t$ of degree at most two. It is $0$ for all $t$, or it has at most two zeros.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If several quadratic equations have the same quadratic part, subtract them. One quadratic equation is enough.
- Allow a negative radius, and two problems become one.
- If solutions disappear while one moves the data, look for where they run together, or where they become something that one does not count.
- A right number may come from a wrong reason. Test the reason with an example in which nothing is symmetric.
:::

## Problems

:::write soft proof | Watch them vanish
Three coins of radius $1$ have centres at the corners of an equilateral triangle with the side $s \ge 2$. Put $A = (0, 0)$ and the two others at $\bigl(h, \pm\frac s2\bigr)$ with $h = \frac{\sqrt3}2s$.

(a) Take the equations with the signs $(-, +, +)$, and allow a negative $\rho$, which stands for the opposite signs. Show that the centre is $(x, 0)$ with $x = \frac{s^2 - 4\rho}{2h}$, and find an equation of degree at most two for $\rho$. For which $s$ is it linear?

(b) Show that for $s = 2$ this equation has the double solution $\rho = 1$, and that the centre is that of $A$.
+++ hint
By subtracting, $2hx = s^2 - 4\rho$. Put this into $x^2 = (\rho - 1)^2$.
+++
(a) By subtracting the equations of the two others one sees that the centre lies on the axis. Then $x^2 = (\rho - 1)^2$ and $(x - h)^2 + \frac{s^2}4 = (\rho + 1)^2$. The difference is $-2hx + h^2 + \frac{s^2}4 = 4\rho$, and $h^2 + \frac{s^2}4 = s^2$. So $x = \frac{s^2 - 4\rho}{2h}$. Then $(s^2 - 4\rho)^2 = 4h^2(\rho - 1)^2 = 3s^2(\rho - 1)^2$. The coefficient of $\rho^2$ is $16 - 3s^2$. So the equation is linear exactly for $s = \frac4{\sqrt3}$, that is $h = 2$. Then $\rho = \frac76$ is the only solution, and the other circle has become a line.

(b) For $s = 2$ this is $16(1 - \rho)^2 = 12(\rho - 1)^2$. So $4(\rho - 1)^2 = 0$, and $\rho = 1$ is a double solution, with $x = \frac{4 - 4}{2h} = 0$. *So both circles have become the coin $A$.*
:::

:::write soddy proof | The two that remain
Compute for three coins of radius $1$ that touch each other the radii of the two circles that touch all three, by subtracting equations. Compare with [the formula](/read/dev.geo.circles.radii.never-a-quarter) $k_\pm = k_1 + k_2 + k_3 \pm 2\sqrt{k_1k_2 + k_2k_3 + k_3k_1}$.
+++ hint
The centre is the middle of the triangle.
+++
All three are touched in the same way, so $x$ is the middle of the triangle with the side $2$, at the distance $\frac2{\sqrt3}$ from the corners. So $\rho + \varepsilon = \pm\frac2{\sqrt3}$. This gives $\rho = \frac2{\sqrt3} - 1 \approx 0.155$ from outside and $\rho = \frac2{\sqrt3} + 1 \approx 2.155$ from inside.

The formula gives $3 \pm 2\sqrt3$. And $\frac1{3 + 2\sqrt3} = \frac{2\sqrt3 - 3}3 = \frac2{\sqrt3} - 1$, and $\frac1{2\sqrt3 - 3} = \frac{2\sqrt3 + 3}3 = \frac2{\sqrt3} + 1$. The second curvature is negative, because this circle contains the coins.
:::

:::write line-case proof | Centres on one line
(a) Find three different circles that no circle touches at the same time.

(b) Find three different circles that infinitely many circles touch.

(c) Where does the proof of the bound eight fail in these cases?
+++ hint
Try circles with one centre, and circles that all touch in one point.
+++
(a) The circles around $0$ with the radii $1$, $2$ and $3$. A circle that touches the smallest and the largest has a point at the distance $1$ and a point at the distance $3$ from $0$. If it touched the middle one, it would lie on one side of it, inside or outside. This is not possible.

(b) Circles of radius $1$, $2$ and $3$ that all touch the line $y = 0$ in $0$ from above. Every other circle that touches this line in $0$ touches all three in $0$.

(c) One cannot solve the two linear equations for $x$, because $a_1 - a_2$ and $a_1 - a_3$ are not independent.
:::
