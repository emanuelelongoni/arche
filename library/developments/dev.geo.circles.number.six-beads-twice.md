---
id: dev.geo.circles.number.six-beads-twice
title: What do two circles know about each other if lengths do not count?
status: draft
commission: the reading "two-circles" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.number.six-beads-twice/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.keeps.chain-of-coins, dev.geo.circles.beads.four-in-a-ring]
---

[In the first figure a coin of radius $3$ lies in a ring of radius $10$, with the centres $3$ apart.][^six] Six beads fit exactly between them. In the second figure a coin of radius $3$ lies in the middle of a ring of radius $9$. Again six beads fit exactly.

[^six]: ![six]
  Two rings with six beads. An inversion carries one figure to the other.

In the first one the gap is between $4$ and $10$ wide, in the second it is $6$ everywhere. *What do the two figures have in common?*

:::write guess line | Write your guess
From the numbers $10, 3, 3$ and $9, 3, 0$ (two radii and the distance of the centres) make one number that is the same for both. Which expression would you try?
:::

## What we want

An inversion carries the first figure to the second. (Its centre is $30$ and its radius is $12\sqrt5$, if the ring has the centre $0$ and the coin the centre $3$.) An inversion can change the radii and the distance of the centres. *We look for something that it does not change.*

If both circles have one centre, there is a natural candidate. A stretching does not change the quotient $\rho$ of the radii. But an inversion in a circle with the same centre exchanges what is inside and outside. It turns $\rho$ into $\frac1\rho$. So the number should be the same for $\rho$ and $\frac1\rho$, and the simplest choice is

$$\frac12\Bigl(\rho + \frac1\rho\Bigr) = \frac{s^2 + s'^2}{2ss'} \qquad\text{for the radii } s \text{ and } s' .$$

:::pause
Now let the centres be at a distance $\delta$. Try $g = \dfrac{s^2 + s'^2 - c\,\delta^2}{2ss'}$ with a fixed number $c$. Touching survives an inversion. So let us try to give all pairs that touch from inside the same number. This is a wish and not yet a proof. Which $c$ does it force? What do pairs that touch from outside get then?
+++
From inside $\delta = |s - s'|$. For $s' \to 0$, or by a try with $s = 2$, $s' = 1$, $\delta = 1$ and $s = 3$, $s' = 1$, $\delta = 2$, we need $\frac{5 - c}4 = \frac{10 - 4c}6$. This gives $c = 1$, and then the value is really $\frac{s^2 + s'^2 - (s - s')^2}{2ss'} = 1$ for all such pairs.

From outside $\delta = s + s'$, and one gets $-1$ for all such pairs, without having asked for it. So $|g| = 1$ for all pairs that touch.
:::

So here is the candidate for two circles with the radii $s$, $s'$ and the distance $\delta$ of the centres:

$$g = \frac{s^2 + s'^2 - \delta^2}{2ss'} .$$

For the two figures of the beginning it is $\frac{100 + 9 - 9}{60} = \frac53$ and $\frac{81 + 9}{54} = \frac53$.

::drills compute

## The factors come out

That it works in one example proves nothing. How does one prove that a number is kept? One calculates it for the image.

Let $o$ be the centre of the inversion and $\varrho$ its radius. Suppose that $o$ lies on neither circle, so that both images are circles. Write $u$ and $u'$ for the arrows from $o$ to the two centres. We know [where the centres and the radii go](/read/dev.geo.circles.keeps.chain-of-coins): with

$$p = |u|^2 - s^2, \qquad p' = |u'|^2 - s'^2$$

(the number $p$ is called the *power of the point* $o$ with respect to the circle) where $p \ne 0$ and $p' \ne 0$, the arrow from $o$ to the centre of the image circle is $\frac{\varrho^2}p u$, and the radius $s$ becomes $\frac{\varrho^2}{|p|}s$.

:::pause
First rewrite the numerator $s^2 + s'^2 - \delta^2$ with $u$, $u'$, $p$, $p'$, where $\delta^2 = |u - u'|^2$.
+++
$\delta^2 = |u|^2 + |u'|^2 - 2u\cdot u'$. So $s^2 + s'^2 - \delta^2 = 2u\cdot u' - (|u|^2 - s^2) - (|u'|^2 - s'^2) = 2u\cdot u' - p - p'$.
:::

Now the same expression for the image. The new $p$ is $\frac{\varrho^4}{p^2}|u|^2 - \frac{\varrho^4}{p^2}s^2 = \frac{\varrho^4}p$, and in the same way $\frac{\varrho^4}{p'}$. So the new numerator is

$$\frac{\varrho^4}{pp'}\,2u\cdot u' - \frac{\varrho^4}p - \frac{\varrho^4}{p'} = \frac{\varrho^4}{pp'}\bigl(2u\cdot u' - p' - p\bigr) .$$

*It is the old numerator, multiplied by one factor.* The new denominator is $\frac{\varrho^4}{|p||p'|}2ss'$. So the new number is $\frac{|p||p'|}{pp'}\,g$. The size stays, and the sign depends on the signs of $p$ and $p'$.

:::atom geo.circles.invariant | A number that two circles keep
Let two different circles have the radii $s, s'$ and the distance $\delta$ of their centres, and let

$$g = \frac{s^2 + s'^2 - \delta^2}{2ss'} .$$

An inversion whose centre lies on neither circle turns $g$ into $-g$ if its centre lies inside one of the circles and outside the other. In all other cases $g$ stays the same.
:::

::live geo-circles/own-number

:::pause
Take a coin that lies in a ring and does not touch it. Let the centre of the inversion walk from the gap into the coin. What happens to the figure when it crosses the edge of the coin, and to the number?
+++
In the gap the centre is inside the ring and outside the coin. The two image circles lie beside each other, and their number is $-g$. On the edge of the coin the image of the coin is a line, and the formula has no meaning. Inside the coin the centre is inside both circles. The image of the coin is now a circle that surrounds the image of the ring, and the number jumps from $-g$ to $g$. (If one comes from outside of the ring, there is a first jump from $g$ to $-g$ at its edge.) *The sign says on which side of a circle the other one lies, and an inversion can change this. The size says how they lie to each other.*
:::

## What the number tells

By the definition

$$2ss'(g - 1) = (s - s')^2 - \delta^2, \qquad 2ss'(g + 1) = (s + s')^2 - \delta^2 .$$

Let the two circles be different. Then $g > 1$ means that one circle lies inside the other without touching it, $g < -1$ that each lies outside of the other without touching it, and for $-1 < g < 1$ they cross in two points. For $g = \pm1$ they touch.

:::pause
Let the circles cross in $x$. The two centres and $x$ form a triangle with the sides $s$, $s'$, $\delta$. What is $g$ in this triangle?
+++
By the law of cosines $\delta^2 = s^2 + s'^2 - 2ss'\cos\theta$, with the angle $\theta$ at $x$. So $g = \cos\theta$. The radii are perpendicular to the circles, so $\theta$ is also an angle between the circles. For $g = 0$ they cross at a right angle.

So for circles that cross, we knew before that $|g|$ is kept, because angles are kept. The formula goes on where there is no angle any more.
:::

::drills read

## How many beads?

[A ring of beads](/read/dev.geo.circles.beads.four-in-a-ring) closes after $n$ steps and $q$ rounds, with whole numbers $0 < q < \frac n2$, exactly if, after an inversion to one centre, $\sin\frac{\pi q}n = \frac{\rho - 1}{\rho + 1}$ for the quotient $\rho > 1$ of the radii. We want to say this with $g = \frac12\bigl(\rho + \frac1\rho\bigr)$, because $g$ can be read off *before* the inversion.

:::pause
Write $\alpha = \frac{\pi q}n$. Compute $\sin^2\alpha$ with $g$, and then $\tan^2\alpha$. Can one go back from $\tan^2\alpha$ to the condition?
+++
$\sin^2\alpha = \frac{\rho^2 - 2\rho + 1}{\rho^2 + 2\rho + 1} = \frac{2g - 2}{2g + 2} = \frac{g - 1}{g + 1}$, if one divides above and below by $\rho$. So $\cos^2\alpha = \frac2{g + 1}$ and $\tan^2\alpha = \frac{g - 1}2$.

One can go back, because $0 < \alpha < 90^\circ$. So the sine and the cosine are positive, and so is $\frac{\rho - 1}{\rho + 1}$, and nothing is lost when one squares.
:::

:::atom geo.circles.closing-number | The number of beads
Let a coin of radius $r$ lie inside a ring of radius $R$, with the distance $\delta$ of the centres and $\delta + r < R$. A chain of beads closes after $n$ steps exactly if there is a whole number $q$ with $0 < q < \frac n2$ and

$$g = \frac{R^2 + r^2 - \delta^2}{2Rr} = 1 + 2\tan^2\frac{\pi q}n .$$
:::

For one round, $q = 1$, three beads need $g = 7$, four need $g = 3$, and six need $g = \frac53$. The ring with $6, 1, 1$ has $g = \frac{36}{12} = 3$. *No inversion was needed.* If the coin is pushed into the middle, $g$ becomes $\frac{37}{12}$. This is a little too much.

::drills beads

:::write whole-proof proof | A number that survives
Two circles have the radii $s, s'$ and the distance $\delta$ of the centres. Prove without looking back that an inversion whose centre lies on neither circle keeps $\frac{s^2 + s'^2 - \delta^2}{2ss'}$ up to its sign, and say when the sign changes.
+++ hint
Measure everything from the centre of the inversion. Name the number $|u|^2 - s^2$.
+++
Let $u, u'$ be the arrows from the centre of the inversion to the two centres, $\varrho$ its radius, $p = |u|^2 - s^2$ and $p' = |u'|^2 - s'^2$. Neither is $0$. Then $s^2 + s'^2 - \delta^2 = 2u\cdot u' - p - p'$, because $\delta^2 = |u|^2 + |u'|^2 - 2u\cdot u'$.

The images have the arrows $\frac{\varrho^2}pu$, $\frac{\varrho^2}{p'}u'$ and the radii $\frac{\varrho^2s}{|p|}$, $\frac{\varrho^2s'}{|p'|}$. The number $p$ of the first image is $\frac{\varrho^4}{p^2}(|u|^2 - s^2) = \frac{\varrho^4}p$. So the numerator of the images is $\frac{2\varrho^4u\cdot u'}{pp'} - \frac{\varrho^4}p - \frac{\varrho^4}{p'} = \frac{\varrho^4}{pp'}(2u\cdot u' - p' - p)$. Divide by $\frac{2\varrho^4ss'}{|p||p'|}$. The new quotient is the old one times $\frac{|p||p'|}{pp'}$.

This factor is $1$ or $-1$. It is $-1$ exactly if $p$ and $p'$ have different signs. As $p < 0$ says that the centre of the inversion lies inside the first circle, this is the case exactly if it lies inside one circle and outside the other. So the number changes its sign exactly in this case, and if it is not $0$. The number $0$ stays $0$.
:::

:::recall guess
The number $\frac{s^2 + s'^2 - \delta^2}{2ss'}$ is $\frac53$ for both. For two circles with one centre it is made of the quotient of the radii, for two that cross it is the cosine of an angle, and an inversion changes at most its sign. This was your guess:
:::

For a triangle between two circles there is also [one equation between $R$, $r$ and $\delta$](/read/dev.geo.triangle.arcs.ring-and-coin), $\delta^2 = R^2 - 2Rr$. It says $g = 1 + \frac r{2R}$, so $g$ alone does not decide it. For example $R, r, \delta = 2, 1, 0$ and $16, 5, 9$ both have $g = \frac54$. The first pair satisfies the equation, and an equilateral triangle fits. The second does not, since $9^2 = 81$ and $16^2 - 2 \cdot 16 \cdot 5 = 96$. An inversion keeps $g$ up to its sign, but it bends the sides of a triangle.

If one of the circles is a line, it has no radius and no centre, and $g$ says nothing. Still an inversion may turn it into a circle, and then there is a number. [One needs a formula that does not know the difference](/read/dev.geo.circles.vectors.circle-and-line).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a group of maps moves figures, ask for the numbers that it does not change. Guess them in the simplest position, and fix the formula with special cases.
- To prove that a number is kept, calculate it for the image and take the factors out.
- Two different circles have a number $g$ that every inversion keeps up to its sign, as long as both images are circles. So $|g|$ stays the same. It is $|\cos\theta|$ if they cross at the angle $\theta$, and $\frac12\bigl(\rho + \frac1\rho\bigr)$ if they have one centre and the quotient $\rho$ of the radii.
- A number that is kept lets one decide in the hard position what one has understood in the easy one.
:::

## Problems

:::write whole-rings proof | Three beads and whole measures
A coin of radius $1$ lies in a ring of whole radius $R$, and the distance $\delta$ of the centres is a whole number, not $0$. Three beads close the ring after one round. Find all such rings.
+++ hint
$g = 7$. Complete the square and write the result as a product.
+++
$R^2 + 1 - \delta^2 = 14R$ gives $(R - 7)^2 - \delta^2 = 48$, that is $(R - 7 - \delta)(R - 7 + \delta) = 48$. The coin lies inside, so $R > 1 + \delta$. If $R - 7$ were negative, then $7 - R > \delta \ge 1$ and $(7 - R)^2 > 48$, so $R \le 0$, which is excluded. So both factors are positive, the second is larger, and their difference $2\delta$ is even. The products are $2 \cdot 24$, $4 \cdot 12$ and $6 \cdot 8$. They give $R - 7 = 13, 8, 7$ and $\delta = 11, 4, 1$. So $(R, \delta)$ is $(20, 11)$, $(15, 4)$ or $(14, 1)$. In all three cases $R > 1 + \delta$.
:::

:::write right-angle proof | Circles that stay
Let $K$ and $L$ be two circles that cross at a right angle.

(a) Show that the inversion in $K$ carries $L$ to itself.

(b) Conversely, let $L \ne K$ be a circle that the inversion in $K$ carries to itself, but such that not all its points stay. Show that $K$ and $L$ cross at a right angle.
+++ hint
Let $K$ have the centre $c$ and the radius $r$. For the number $p = |u|^2 - s^2$ of $L$, seen from $c$, look at the case $p = r^2$.
+++
Let $u$ be the arrow from $c$ to the centre of $L$, and $s$ the radius of $L$. Then $g = \frac{r^2 + s^2 - |u|^2}{2rs} = \frac{r^2 - p}{2rs}$ with $p = |u|^2 - s^2$.

(a) A right angle means $g = 0$, so $p = r^2$. The inversion multiplies the arrow $u$ by $\frac{r^2}p = 1$ and the radius by $\frac{r^2}{|p|} = 1$. So $L$ goes to itself.

(b) If $L$ goes to itself, then $c$ is not on $L$, and the radius stays, so $|p| = r^2$. If $p = r^2$, then $g = 0$. If $p = -r^2$, then the arrow $u$ goes to $-u$, so $u = 0$ and $s = r$. This is $K$ itself, which was excluded. *So, besides the mirror circle itself, the circles that an inversion carries to themselves are those perpendicular to it*, as for lines.
:::

:::write five proof | Between four and six
(a) For which $g$ does a ring close with five beads after one round? Use $\cos72^\circ = \frac{\sqrt5 - 1}4$ and show that $\cos\frac{2\pi}n = \frac{3 - g}{1 + g}$.

(b) Show that a ring with rational $R$, $r$ and $\delta$ never closes with five beads after one round.
+++ hint
$\cos2\alpha = \frac{1 - \tan^2\alpha}{1 + \tan^2\alpha}$.
+++
(a) With $\tan^2\alpha = \frac{g - 1}2$ and $\alpha = \frac\pi n$ we get $\cos2\alpha = \frac{2 - (g - 1)}{2 + (g - 1)} = \frac{3 - g}{1 + g}$. Solved for $g$ this is $g = \frac{3 - c}{1 + c}$ with $c = \cos\frac{2\pi}n$. For $n = 5$ we have $c = \frac{\sqrt5 - 1}4$ and $g = \frac{13 - \sqrt5}{3 + \sqrt5} = \frac{(13 - \sqrt5)(3 - \sqrt5)}4 = 11 - 4\sqrt5 \approx 2.06$.

(b) If the three measures are rational, so is $g$. But $11 - 4\sqrt5$ is not rational. *With rational measures only three, four and six beads are possible.* We shall see why when we ask [how often one can repeat a map until it is back](/read/dev.geo.circles.home.five-steps).
:::
