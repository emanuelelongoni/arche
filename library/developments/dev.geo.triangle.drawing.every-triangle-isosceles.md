---
id: dev.geo.triangle.drawing.every-triangle-isosceles
title: May one trust a drawing?
status: draft
commission: the reading "may-one-trust-a-drawing" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.drawing.every-triangle-isosceles/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.sides.rods-with-a-hinge]
---

Here is a proof that in *every* triangle $ABC$ the sides $AB$ and $AC$ are equal. [The drawing][^false] goes with it.

[^false]: ![false]
  The drawing of the proof. Is something wrong with it?

*If the bisector of the angle at $A$ is perpendicular to $BC$*, the triangle is its own mirror image, and the claim is clear.

*Otherwise* the bisector, drawn from $A$ as a ray without an end, meets the perpendicular in the middle of $BC$ in a point $K$. From $K$ drop the perpendiculars to the lines $AB$ and $AC$, with the feet $E$ and $F$.

1. The point $K$ is on the bisector. So $|AE| = |AF|$ and $|KE| = |KF|$.
2. The point $K$ is on the perpendicular in the middle of $BC$. So $|KB| = |KC|$.
3. The triangles $KEB$ and $KFC$ have right angles at $E$ and at $F$, and two pairs of equal sides. So the third sides are equal, too: $|EB| = |FC|$.
4. Therefore $|AB| = |AE| + |EB| = |AF| + |FC| = |AC|$.

:::write fault short | Find the mistake
Which of the four steps is wrong, and for which triangle can you show it?
:::

## Ask a triangle with numbers

The first suspicion falls on the congruent triangles, for that is where the work was done. But suspicion is not enough. *A proof that holds for every triangle must hold for this one:* $A = (0, 0)$, $B = (4, 0)$, $C = (0, 3)$, with $|AB| = 4$ and $|AC| = 3$. So we go through the steps with numbers.

:::pause
Find $K$, $E$ and $F$ for this triangle, and test the steps one by one.
+++
The bisector is the ray $x_1 = x_2 \ge 0$. The middle of $BC$ is $(2, \frac32)$, and the perpendicular there consists of the points $(2 + 3t, \frac32 + 4t)$. For $t = \frac12$ both coordinates are equal, so $K = (\frac72, \frac72)$, $E = (\frac72, 0)$ and $F = (0, \frac72)$.

The feet have the same distance from $A$, $|AE| = |AF| = \frac72$, and $K$ has the same distance from the *lines* $AB$ and $AC$, $|KE| = |KF| = \frac72$. True. The distances from $B$ and $C$: $|KB|^2 = \frac14 + \frac{49}4$ and $|KC|^2 = \frac{49}4 + \frac14$. True. The third sides: $|EB| = \frac12$ and $|FC| = \frac12$. True.

The last line: $|AB| = \frac72 + \frac12 = 4$. True. But $|AC| = 3$, and $\frac72 + \frac12 = 4$. *False.*
:::

All the congruences are right. The mistake is in the last line, which looks as if nothing could go wrong there. The foot $E$ lies between $A$ and $B$. But $F$ lies *beyond* $C$, so that $|AC| = |AF| - |FC|$. The proof takes a sum where there is a difference.

::live geo-triangle/own-drawing

Pull the corners. In the drawing of the proof the point $K$ is inside the triangle. In truth it is outside whenever $|AB| \ne |AC|$. The circle through the corners shows why: the point that halves the arc from $B$ to $C$ away from $A$ is on the bisector, because equal arcs are seen from $A$ under equal angles, and it is equally far from $B$ and $C$. So $K$ is this point. The line $BC$ separates the two arcs, so $K$ and $A$ are on different sides of it, and the triangle is on the side of $A$. (From [these middles of the arcs](/read/dev.geo.triangle.arcs.ring-and-coin) one can later compute the centre of the inscribed circle.)

:::pause
Can you see this without a drawing? Suppose that $E$ is between $A$ and $B$ and that $F$ is between $A$ and $C$. What does the proof then show?
+++
Then the sums in step 4 are right. Step 3 holds even if $E = B$ or $F = C$, where there is no triangle, for by Pythagoras $|EB|^2 = |KB|^2 - |KE|^2 = |KC|^2 - |KF|^2 = |FC|^2$. So $|AB| = |AC|$. The same holds if both feet are beyond, for then both lengths are the same difference. (The feet are never on the other side of $A$, because the angles between the bisector and the sides are smaller than a right angle.) *So in a triangle with $|AB| \ne |AC|$ exactly one foot is on its side.* Read in this way, the false proof is a true proof of something else.
:::

## What a drawing decides

The text of the proof never says that $F$ lies between $A$ and $C$. It only writes down a sum, and the drawing makes nobody ask. *That is how a drawing deceives: not in what one asks it, but in what one does not ask.* Two kinds of things should never be taken from it alone:

- in which order points stand on a line, and on which side of a line a point is;
- whether three points are exactly on one line, or two lengths exactly equal.

For the second kind take a triangle with the sides $7, 8, 9$. The centre of the inscribed circle seems to lie on the line through the circumcentre and the centroid. It misses this line by $\frac1{\sqrt{89}}$, which is about $0.106$, and only [a calculation][^miss] can say so for certain. [Another page](/read/dev.geo.triangle.formula.one-odd-power) shows that it misses the line in every triangle with three different sides.

[^miss]: Let $A = (0, 0)$, $B = (9, 0)$ and $C = \left(\frac{16}3, \frac{8\sqrt5}3\right)$, so that $|BC| = 7$ and $|CA| = 8$. The circumcentre is $\left(\frac92, \frac3{\sqrt5}\right)$ and the centroid is $\left(\frac{43}9, \frac{8\sqrt5}9\right)$. Both lie on the line $26x - 5\sqrt5\,y = 102$. The centre of the inscribed circle is $\frac{7A + 8B + 9C}{24} = (5, \sqrt5)$. Its distance from the line is $\frac{|130 - 25 - 102|}{\sqrt{676 + 125}} = \frac3{\sqrt{801}} = \frac1{\sqrt{89}}$.

This does not mean that one should do without drawings. One should take out of them each time what one uses, write it down as a sentence, and ask whether it holds for *all* triangles. A second drawing of a quite different triangle often does it. The cheapest test is a triangle with numbers.

::drills order

## A theorem with a crooked converse

In a triangle with two equal sides two [bisectors][^bisector] are equal, those from the ends of the third side. The mirror exchanges them. Is the converse true? *Must a triangle with two equal bisectors have two equal sides?*

[^bisector]: From here on the bisector at $A$ is only the segment from $A$ to the opposite side that halves the angle at $A$. Its length is $w_A$. (In the false proof we needed the whole ray, for $K$ is beyond the side.)

One would like to look for congruent triangles. The bisectors $w_A$ and $w_B$ are equal, the side $AB$ is common, and then an angle is missing. There is no mirror to begin with. This is what makes the converse hard. In 1840 C. L. Lehmus asked Charles Sturm for a purely geometric proof. Sturm passed the question on, and Jakob Steiner was one of the first who found an answer. People have been looking for shorter ones ever since.

First we need the length. Let $U = B - A$ and $V = C - A$, so $|U| = c$ and $|V| = b$.

:::pause
The arrows $bU$ and $cV$ are equally long. What does this say about their sum? Where does the bisector meet the side $BC$?
+++
Both have the length $bc$. So they are two sides of a rhombus, and the diagonal $bU + cV$ halves the angle. The point $A + \frac{bU + cV}{b + c} = \frac{bB + cC}{b + c}$ is on the ray from $A$ in the direction of this diagonal, because $\frac1{b + c} > 0$. And it is on the segment $BC$, because its weights are positive and have the sum $1$. So it is the end of the bisector.
:::

So $w_A = \frac{|bU + cV|}{b + c}$. The scalar product is known from the sides, $2\langle U, V\rangle = b^2 + c^2 - a^2$, and

$$\begin{gathered}
|bU + cV|^2 = 2b^2c^2 + bc(b^2 + c^2 - a^2) = bc\bigl((b + c)^2 - a^2\bigr), \\[2pt]
w_A^2 = bc - \frac{a^2bc}{(b + c)^2} .
\end{gathered}$$

:::pause
Do not ask when $w_A = w_B$. Ask instead what happens if $a < b$. Which bisector is longer? Write both squares under each other.
+++
$$w_A^2 = bc - abc \cdot \frac a{(b + c)^2}, \qquad w_B^2 = ac - abc \cdot \frac b{(a + c)^2} .$$

If $a < b$, then $bc > ac$. And $\frac a{(b + c)^2} < \frac b{(a + c)^2}$, since the numerator is smaller and the denominator larger. *From the larger number less is taken away.* So $w_A > w_B$.
:::

:::atom geo.triangles.steiner-lehmus | The longer side has the shorter bisector
Let a triangle have the sides $a, b, c$, and let $w_A$ and $w_B$ be the bisectors at $A$ and $B$. If $a < b$, then $w_A > w_B$. So if $w_A = w_B$, then $a = b$.
:::

The second sentence follows from the first: $a < b$ is impossible, and $b < a$ is impossible for the same reason. *We proved the equality by proving two inequalities.* They hold for all triangles, and so they are easier to find than something that holds only for a few.

## Could one do without inequalities?

One can also compute. If $a = b$, then $w_A^2 - w_B^2$ is $0$. So this expression should contain the factor $b - a$, and it does:

$$\begin{gathered}
w_A^2 - w_B^2 = (b - a) \cdot \frac{c\,(a + b + c)\,Q}{(a + c)^2(b + c)^2}, \\[2pt]
Q = ab(a + b) + 3abc + (a + b)c^2 + c^3 .
\end{gathered}$$

[Multiplying out proves it](/atom/geo.triangles.steiner-lehmus.proof-by-factoring-the-difference). The fraction is a product of positive numbers. So the difference is zero only for $a = b$.

::proofs two-ways

It looks as if this second proof were pure algebra. But at one place it says "positive". *Is this word necessary?*

An algebraic identity does not know what the letters mean. So put $-c$ in the place of $c$. The formula for $w_A^2$ becomes $\frac{bc\,(a^2 - (b - c)^2)}{(b - c)^2}$, and this is also a square of a length. It belongs to the bisector of the [exterior angle][^exterior] at $A$, measured from $A$ to the line $BC$ (if $b \ne c$). In the same way $w_B^2$ becomes the square for the exterior bisector at $B$ (if $a \ne c$). So for $b \ne c$ and $a \ne c$ the identity speaks about exterior bisectors, too. But now $Q$ contains minus signs.

[^exterior]: ![exterior]
  Two equal exterior bisectors $AD$ and $BE$ in a triangle with three different sides.

:::atom geo.triangles.false-exterior-bisectors.witness | A triangle that is not isosceles
The triangle with the sides $a = 19 + \sqrt{41}$, $b = 50$, $c = 40$ has two equal exterior bisectors, those at $A$ and at $B$. Its three sides are different.
:::

:::pause
Somebody announces a proof of the theorem on bisectors that uses only identities between the sides, and never that something is positive. Put $-c$ in the place of $c$ in every step. What must go wrong?
+++
An identity stays true wherever its two sides have a meaning. If this were so for all steps, the same proof would show the theorem for exterior bisectors. But there it is false. *So each proof must at some place use a sign*, or something else that is different for the exterior angles. That can be hidden in a division: to cancel the factor $Q$ one must know that it is not $0$, and for the triangle above it becomes $0$ when $c$ is replaced by $-c$.
:::

The same thing decided about the false proof at the beginning: a sum and a difference, that is, a sign.

::drills signs

:::write whole-proof proof | The bisectors, from memory
You may use that $w_A^2 = bc - \frac{a^2bc}{(b + c)^2}$, and the same with exchanged letters for $w_B$. Show without looking back that a triangle with $w_A = w_B$ has $a = b$.
+++ hint
Suppose $a < b$ and compare the two terms one by one.
+++
Suppose $a < b$. By exchanging letters $w_B^2 = ac - \frac{b^2ac}{(a + c)^2}$. The first terms satisfy $bc > ac$. The second ones are $abc \cdot \frac a{(b + c)^2}$ and $abc \cdot \frac b{(a + c)^2}$. The first of these is smaller, because $a < b$ and $b + c > a + c > 0$. So $w_A^2 > w_B^2$, and the bisectors are not equal. In the same way $b < a$ gives $w_B > w_A$. So if they are equal, only $a = b$ is left.
:::

:::recall fault
This is what you wrote about the first proof:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Test a proof on one example with numbers. If the result is false there, go through the steps with the numbers, and the wrong one shows itself.
- From a drawing one takes silently the order of points. Say it as a sentence, and ask whether it always holds.
- If a converse has no symmetry to start with, compare the unequal cases. If "smaller" always leads to "larger", then "equal" can only come from "equal".
- Ask of a proof where it uses a sign. Change a sign in all its steps, in the hypotheses too. If the changed hypotheses hold and every step keeps its meaning and stays valid, the changed conclusion is proved as well. If you know that this conclusion is false, look for the step that fails, for example a division by something that has become $0$.
:::

## Problems

:::write medians-and-altitudes proof | Two easier converses
Let a triangle have the sides $a$, $b$, $c$.

(a) Show that two equal altitudes, those from $A$ and from $B$, imply $a = b$.

(b) Show that the median from $A$ has the length $m_A$ with $4m_A^2 = 2b^2 + 2c^2 - a^2$, and that $m_A = m_B$ implies $a = b$.

(c) Is the longer side in both cases the one with the shorter line?
+++ hint
For (a) use the area. For (b) write the median as $\frac12(U + V)$.
+++
(a) The altitude $h_A$ from $A$ satisfies $a h_A = 2F$, and $b h_B = 2F$. So $a h_A = b h_B$, and $h_A = h_B > 0$ gives $a = b$.

(b) With $U = B - A$ and $V = C - A$ the arrow from $A$ to the middle of $BC$ is $\frac12(U + V)$. So $4m_A^2 = |U|^2 + |V|^2 + 2\langle U, V\rangle = c^2 + b^2 + (b^2 + c^2 - a^2)$. In the same way $4m_B^2 = 2a^2 + 2c^2 - b^2$. The difference is $4m_A^2 - 4m_B^2 = 3(b^2 - a^2)$. If it is $0$, then $a^2 = b^2$ and $a = b$, because the sides are positive.

(c) Yes. If $a < b$, then $h_A = \frac{2F}a > \frac{2F}b = h_B$, and $4m_A^2 - 4m_B^2 = 3(b^2 - a^2) > 0$. *For all three kinds of lines the longer side has the shorter line.* Only for the bisectors one has to work for it.
:::

:::write right-is-obtuse proof | Every obtuse angle is a right angle
Here is another proof. The angle at $A$ between $AB$ and $AD$ is right. The angle at $B$ between $BA$ and $BE$ is obtuse, $D$ and $E$ are on the same side of the line $AB$, and $|AD| = |BE|$. The perpendiculars in the middle of $AB$ and in the middle of $DE$ meet in a point $P$. Then $|PA| = |PB|$ and $|PD| = |PE|$. So the triangles $PAD$ and $PBE$ have equal sides, and the angles $PAD$ and $PBE$ are equal. In the triangle $PAB$ the angles at $A$ and $B$ are equal. Subtract them: the angles $BAD$ and $ABE$ are equal.

Test it with $A = (0, 0)$, $B = (2, 0)$, $D = (0, 5)$ and $E = (5, 4)$, and find the mistake.
+++ hint
Compute $P$. On which side of the line $BP$ are $A$ and $E$?
+++
The first perpendicular is $x_1 = 1$. The condition $|PD| = |PE|$ for $P = (1, y)$ is $1 + (y - 5)^2 = 16 + (y - 4)^2$, so $y = -3$ and $P = (1, -3)$. Then $|PA|^2 = |PB|^2 = 10$ and $|PD|^2 = |PE|^2 = 65$, and $|AD| = |BE| = 5$. So the two triangles are congruent, as the proof says. The angles $PAD$ and $PBE$ both have the cosine $\frac{-15}{5\sqrt{10}}$, so they are about $161.6^\circ$. The angles $PAB$ and $PBA$ are both about $71.6^\circ$.

At $A$ everything is right: the ray $AB$ lies between $AP$ and $AD$, and $161.6^\circ - 71.6^\circ = 90^\circ$. At $B$ the angle $ABE$ has the cosine $\frac{-6}{2 \cdot 5} = -\frac35$, so it is about $126.9^\circ$. Their sum, computed before rounding, is about $198.4^\circ$ and larger than $180^\circ$. So the ray $BA$ does *not* lie between $BP$ and $BE$ within the angle $PBE$. This angle opens to the other side, and it is $360^\circ$ minus the sum. *The subtraction at $B$ is wrong.* The sides can be computed, too: $\det(P - B, A - B) = -6$ and $\det(P - B, E - B) = 5$ have different signs, so $A$ and $E$ are on different sides of the line $BP$. The proof was silent about this.
:::
