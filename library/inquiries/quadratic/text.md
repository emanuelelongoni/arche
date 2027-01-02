title: What the signs keep
question: When are two quadratic forms the same?
design: quadratic
needs: matrices, linear maps, bases and dimension, determinant, polynomials, complex numbers, calculating modulo a number
colour: #3d4f10
form: chapters

# At the pass
@ How many kinds of level places are there?

You walk in the hills, and at some place the ground is exactly level. You may be on a summit, or at the bottom of a hollow, or on a pass, where it goes up in two directions and down in two others. Is there anything else?

Near such a place the height is, apart from smaller terms, a *quadratic form* in the two coordinates: a sum of numbers times $x^2$, $xy$ and $y^2$.

:::piece bowl
:::

The curves join places of equal height, the full ones above and the broken ones below the level of the middle. *Move the three numbers.* *How many really different pictures do you find? Which number decides about the change from one to the other?*

:::try pass
Let $q = x^2 + 6xy + y^2$. Along both axes the ground rises. Is this a hollow?
+++ A hint
Walk in the direction $(1, -1)$.
+++ Ours
No, $q(1, -1) = 1 - 6 + 1 = -4$. In this direction it goes down. So it is a pass, and the two axes only happened to lie on the rising sides.
:::

One should not look at the coefficients, then. They depend on the axes that somebody has chosen. With $u = x + y$ and $v = x - y$ the same ground has the formula
$$x^2 + 6xy + y^2 = 2u^2 - v^2 ,$$
and there one sees everything. We call two forms *the same* if one becomes the other by new coordinates: each old coordinate is a sum of multiples of the new ones, and one can also go back. The form is the ground, and the formula is only a way to describe it.

:::try fourforms
Which of these are the same over the real numbers: $xy$, $\;x^2 - 4y^2$, $\;x^2 + 2xy + 3y^2$, $\;x^2 + y^2$, $\;x^2 + 2xy + y^2$?
+++ Ours
$xy = u^2 - v^2$ for $x = u + v$, $y = u - v$. And $x^2 - 4y^2 = u^2 - v^2$ for $u = x$, $v = 2y$. So the first two are the same, a pass.

$x^2 + 2xy + 3y^2 = (x + y)^2 + 2y^2 = u^2 + v^2$ for $u = x + y$, $v = \sqrt2y$. So the third and the fourth are the same, a hollow.

The last is $(x + y)^2 = u^2$, a valley with a level floor. It is different from all others: it is never negative, as on a pass, and it is $0$ in some directions, which it is not in a hollow.
:::

[Every form](A:lin.forms.diagonal), in any number of letters, can be brought to the shape $a_1x_1^2 + \dots + a_nx_n^2$, as long as one can divide by $2$. Over the real numbers each $a_i$ that is not $0$ can be made $1$ or $-1$, by taking $\sqrt{|a_i|}\,x_i$ as the new letter. So only the numbers of plus signs, minus signs and zeros are left. And [these do not depend on the way](A:lin.forms.inertia): however one calculates, one gets the same three numbers. James Joseph Sylvester called this the *law of inertia*. We shall use it in one form again and again:

*The number of plus signs is the largest dimension of a subspace on which the form is positive at all places except $0$.* The same holds for minus.

So for real forms the question is settled. For two letters and no zero there are three kinds, the summit, the hollow and the pass. But "the same" depends on the numbers that one admits. If only fractions are admitted, $\sqrt2$ is missing.

:::law The determinant up to squares
Write $q = ax^2 + 2bxy + cy^2$, where $a$, $b$ and $c$ are from a field in which one can divide by $2$. If one passes to new coordinates, $ac - b^2$ is multiplied by a square of a number of the field, not $0$.
:::

:::try uptosquares
Prove it. Then show: with fractions only, $x^2 + y^2$ and $x^2 + 2y^2$ are not the same, but $x^2 + y^2$ and $5x^2 + 5y^2$ are. What about $x^2 + y^2$ and $3x^2 + 3y^2$?
+++ A hint
With the table $A = \begin{pmatrix} a & b\\ b & c\end{pmatrix}$ the form is $q(v) = v^{\mathsf T}Av$. What is its table in new coordinates?
+++ Another hint
For the last one: would $3$ be the sum of two squares of fractions?
+++ Ours
If $v = Pw$, then $q = w^{\mathsf T}P^{\mathsf T}APw$, so the new table is $P^{\mathsf T}AP$, with the determinant $\det(P)^2\det A$. And $\det P \ne 0$, since one can go back.

For the first pair the determinants are $1$ and $2$, and $2$ is no square of a fraction. So they are different.

$(x + 2y)^2 + (2x - y)^2 = 5x^2 + 5y^2$, and one can go back. So these are the same.

For the third pair the determinants are $1$ and $9$, and that forbids nothing. But if they were the same, $x^2 + y^2$ would take the value $3$ for fractions, because $3x^2 + 3y^2$ takes it at $(1, 0)$. With a common denominator, $r^2 + s^2 = 3t^2$ with whole numbers, not all of them divisible by $3$. A square leaves $0$ or $1$ on division by $3$. So $r$ and $s$ are divisible by $3$, then $r^2 + s^2$ is divisible by $9$, and so $t$ is divisible by $3$ too. That is a contradiction. So they are different.
:::

:::answer 0
A first answer. **When are two quadratic forms the same?** What can one change without changing the form, and what not?
:::

:::read R:dev.lin.forms.diagonal.table-of-squares | How is a form made diagonal?
There one brings any form to squares, also if it has no square to begin with.
:::

:::read R:dev.lin.forms.inertia.no-more-plus | What do the signs of a real form mean?
There the law of inertia is proved.
:::

:::found
- A form is the ground, and its formula depends on the axes
- Real forms are the same exactly if they have as many plus signs, minus signs and zeros
- With fractions only there are more differences, and the determinant up to squares shows some of them
:::

# Six distances
@ Can one tell from distances alone whether they are possible?

Somebody gives you the distances between four villages, as the crow flies, each to each. That is six numbers. Is there a map with these distances? If not, perhaps the villages lie in the mountains, and there is a model in space? Or are the numbers wrong?

:::piece towns
:::

*Press a distance to change it.* First see to it that in each triangle two sides are together longer than the third. *Is that enough?*

With three places it is. If in a triangle no side is longer than the two others together, one can draw it. With four places something new happens.

:::try fourplaces
Place $0$ has the distance $4$ from each of the places $1, 2, 3$, and these have the distance $7$ from each other. Show that there are no such points, neither in the plane nor in space. Do the triangles allow it?
+++ A hint
How far is it from the corners of a regular triangle with the side $7$ to the nearest point that has the same distance from all three?
+++ Ours
The triangles have the sides $4, 4, 7$ and $7, 7, 7$, so they can all be drawn.

A point of space with the same distance from the three corners lies exactly above the middle of the triangle. So its distance from the corners is at least that of the middle, which is $\frac7{\sqrt3} \approx 4.04$. This is more than $4$.
:::

How can one see such a thing in general, for more places and without a clever picture? Let the places be $0, 1, \dots, n$ and the distances $d_{ij}$. If the places were points, we could put the place $0$ at the origin, and the others would be vectors $v_1, \dots, v_n$. The distances then know all products: $|v_i - v_j|^2 = |v_i|^2 + |v_j|^2 - 2v_i \cdot v_j$, so
$$v_i \cdot v_j = \tfrac12\bigl(d_{0i}^2 + d_{0j}^2 - d_{ij}^2\bigr) .$$

Now we turn this round. Whatever the numbers $d_{ij}$ are, we can write down the quadratic form
$$q(x_1, \dots, x_n) = \sum_{i,j=1}^n\tfrac12\bigl(d_{0i}^2 + d_{0j}^2 - d_{ij}^2\bigr)\,x_ix_j .$$

:::law The signs of distances
Let positive numbers $d_{ij} = d_{ji}$ be given for $i \ne j$ from $0, \dots, n$, and $d_{ii} = 0$. There are points $p_0, \dots, p_n$ in the space with $r$ dimensions that have these distances if and only if $q$ has no minus sign and at most $r$ plus signs.
:::

:::try signsofdistances
Prove it.
+++ A hint
If there are points, what is $q(x)$ in terms of the vectors $v_i$?
+++ Another hint
If there is no minus sign, $q$ is a sum of at most $r$ squares of sums of multiples of the $x_i$. Read the coordinates of the points from these.
+++ Ours
If there are points, let $v_i = p_i - p_0$. Then $q(x) = \sum x_ix_j\,v_i \cdot v_j = |x_1v_1 + \dots + x_nv_n|^2$. This is never negative, so there is no minus sign. And if $q$ is positive on a subspace, except at $0$, the map $x \mapsto \sum x_iv_i$ is one to one there. So the subspace has at most the dimension $r$.

Conversely let $q = \ell_1^2 + \dots + \ell_r^2$, where each $\ell_k$ is a sum of multiples of the letters (some of them may be $0$). Let $p_0 = 0$, and let $p_i$ have the coordinates $\ell_1(e_i), \dots, \ell_r(e_i)$, where $e_i$ has $x_i = 1$ and all others $0$. Then
$$|p_i - p_j|^2 = q(e_i - e_j) = q(e_i) + q(e_j) - 2b(e_i, e_j)$$
with $b(e_i, e_j) = \frac12(d_{0i}^2 + d_{0j}^2 - d_{ij}^2)$. So this is $d_{0i}^2 + d_{0j}^2 - (d_{0i}^2 + d_{0j}^2 - d_{ij}^2) = d_{ij}^2$, and $|p_i - p_0|^2 = q(e_i) = d_{0i}^2$.
:::

So six numbers are turned into a form with three letters, and one counts signs. For the villages above
$$q = 16(x_1^2 + x_2^2 + x_3^2) - 17(x_1x_2 + x_1x_3 + x_2x_3) ,$$
and $q(1, 1, 1) = 48 - 51 = -3$. There is the minus sign. No space, of whatever dimension, has such points.

:::try airports
The distance from the pole of the earth to the equator is a quarter of the way round. Take a place at the pole and three places on the equator with equal distances. Measure all distances along the surface. Is there a flat map on which all six are right? Is there a model in space with straight lines of these lengths?
+++ A hint
Let the way round the earth be $12$. Then the distances are $3$ and $4$.
+++ Ours
With the pole as place $0$ the coefficients are $\frac12(9 + 9) = 9$ for the squares and $\frac12(9 + 9 - 16) = 1$ for each ordered pair. So
$$q = 9(x_1^2 + x_2^2 + x_3^2) + 2(x_1x_2 + x_1x_3 + x_2x_3) = 8(x_1^2 + x_2^2 + x_3^2) + (x_1 + x_2 + x_3)^2 .$$
It is positive except at $0$, so there are three plus signs. In space there is such a model, a pyramid. In the plane there is none. So no flat map shows even these four places with the right distances.
:::

:::try basepoint
One has chosen the place $0$. Show that it does not matter: $q$ is the same as the form
$$Q(x_0, \dots, x_n) = -\tfrac12\sum_{i,j=0}^nd_{ij}^2\,x_ix_j$$
on the space of all $(x_0, \dots, x_n)$ with $x_0 + \dots + x_n = 0$.
+++ Ours
On this space $x_0 = -(x_1 + \dots + x_n)$, and $x_1, \dots, x_n$ are coordinates. The terms with $x_0$ in $Q$ are $-\sum_id_{0i}^2x_0x_i = \sum_{i,j \ge 1}d_{0i}^2x_ix_j$. If one exchanges the names $i$ and $j$ in half of it, this is $\sum\frac12(d_{0i}^2 + d_{0j}^2)x_ix_j$. Together with the other terms, $-\frac12\sum d_{ij}^2x_ix_j$, it is $q$.
:::

Isaac Schoenberg and Karl Menger worked with such conditions around 1930. Today they are used every day. One can measure in a solution which atoms of a large molecule are near to each other, and from many such distances, with their errors, one has to find the shape. The errors appear as small minus signs.

:::found
- Distances between $n + 1$ places are a quadratic form in $n$ letters
- They fit into a space exactly if the form has no minus sign, and the number of plus signs is the dimension that one needs
- Four places may be impossible although each three of them are possible
:::

# What light knows
@ How much of a form do its zeros tell?

A form without minus signs and zeros, such as $x^2 + y^2$, is $0$ only at $0$. So its zeros say nothing. With a pass it is different. There are directions in which one stays level, and they separate the rising sides from the falling ones.

In physics there is such a form, and its zeros can be seen. Let $t$ be the time and $x$, $y$ the place on a plane, in units in which light has the speed $1$. A flash at the time $0$ at the place $0$ reaches exactly the places and times with
$$q = t^2 - x^2 - y^2 = 0, \qquad t \ge 0 .$$
Somebody passes by in a train, with their own clock and their own measure, and gives other numbers $t^\prime$, $x^\prime$, $y^\prime$ to the same event. Let us suppose only that these are sums of multiples of $t$, $x$, $y$, and that light has the speed $1$ for them too. How much does that say?

:::law The zeros know the form
Let $q$ be a quadratic form in finitely many real letters with at least one plus sign and at least one minus sign. Let $q^\prime$ be another form in the same letters that is $0$ wherever $q$ is $0$. Then $q^\prime = c\,q$ with a number $c$.
:::

:::try zeros
Prove it. Choose coordinates in which $q$ is a sum of squares with signs, and let $b^\prime$ be the symmetric product of $q^\prime$, so that $q^\prime(v + w) = q^\prime(v) + q^\prime(w) + 2b^\prime(v, w)$.
+++ A hint
Let $e$ be a basis vector with a plus sign and $f$ one with a minus sign. Then $q(e + f) = q(e - f) = 0$.
+++ Another hint
For two vectors $e_1, e_2$ with plus signs use $3^2 + 4^2 = 5^2$.
+++ Ours
From $q^\prime(e + f) = 0$ and $q^\prime(e - f) = 0$ come $q^\prime(e) + q^\prime(f) = 0$ and $b^\prime(e, f) = 0$. This holds for all pairs. So all basis vectors $e$ with a plus sign have the same value $c = q^\prime(e)$, and all $f$ with a minus sign have the value $-c$.

For $e_1$, $e_2$ with plus signs and $f$ with a minus sign $q(3e_1 + 4e_2 + 5f) = 9 + 16 - 25 = 0$. So $0 = 9c + 16c - 25c + 2 \cdot 12\,b^\prime(e_1, e_2)$, and $b^\prime(e_1, e_2) = 0$. In the same way $b^\prime(f_1, f_2) = 0$.

If there is a basis vector $z$ with the coefficient $0$, then $q^\prime(z) = 0$. And $q(e + f + z) = 0 = q(e - f + z)$ gives $b^\prime(e + f, z) = 0 = b^\prime(e - f, z)$, so $b^\prime(e, z) = b^\prime(f, z) = 0$. For two such vectors $q^\prime(z + z^\prime) = 0$ gives $b^\prime(z, z^\prime) = 0$.

So $q^\prime$ and $c\,q$ agree on all basis vectors and in all products of two of them. Hence they are equal.
:::

So whoever agrees about light agrees about the whole form, up to a factor: $t^{\prime2} - x^{\prime2} - y^{\prime2} = c\,(t^2 - x^2 - y^2)$. The factor cannot be negative, because of the signs: on the left there are one plus and two minus. If one also supposes that neither of the two observers is preferred, it is $1$.

:::try train
Leave $y$ aside. Find all coordinates $t^\prime, x^\prime$ with $t^{\prime2} - x^{\prime2} = t^2 - x^2$ for which the light to the right stays the light to the right, and for which the time does not run backwards. Where is the person who is always at $x^\prime = 0$, as seen from the platform?
+++ A hint
Use the coordinates $t + x$ and $t - x$. What is the form in them?
+++ Ours
With $u = t + x$ and $w = t - x$ the form is $uw$. Light to the right is $w = 0$, light to the left $u = 0$. Both lines are kept, so $u^\prime = ku$ and $w^\prime = lw$, and $kl = 1$. The time should run forwards, so $k > 0$. Hence
$$t^\prime + x^\prime = k(t + x), \qquad t^\prime - x^\prime = \tfrac1k(t - x) .$$
$x^\prime = 0$ means $k(t + x) = \frac1k(t - x)$, so $x = \frac{1 - k^2}{1 + k^2}\,t$. This is a person who moves with a fixed speed smaller than $1$, and each such speed occurs, for some $k$.
:::

Now to the clocks. If a person moves from one event straight to another one, their own clock shows the difference of their $t^\prime$, with $x^\prime = 0$. So it shows $\sqrt{q}$ of the vector between the two events.

:::piece trip
:::

Two sisters part at $0$ and meet again after ten years, by the clock at home. One of them has stayed. The other one has travelled to the event $P$ and back. *Pull $P$.* *How old can the traveller become at most on the journey, and how little time can it take for her?*

:::law Shorter by a detour
Let $q$ be a real form with exactly one plus sign and otherwise minus signs, and let $b$ be its symmetric product. If $q(v) > 0$ and $q(w) > 0$, then
$$b(v, w)^2 \ge q(v)\,q(w) ,$$
and equality holds only if $v$ and $w$ are multiples of each other. If $b(v, w) > 0$, then $\sqrt{q(v + w)} \ge \sqrt{q(v)} + \sqrt{q(w)}$.
:::

:::try detour
Prove it with the law of inertia. In what does it differ from what one knows from lengths?
+++ A hint
Let $v$ and $w$ span a plane. Which signs can $q$ have on it?
+++ Ours
Let $v$, $w$ be independent. On the plane that they span, $q$ cannot be positive at all places except $0$, since there is only one plus sign. So with $q(v) > 0$ it has on this plane one plus and, as the second sign, a minus or a zero. Its determinant $q(v)q(w) - b(v, w)^2$ is therefore not positive.

It is not zero either. For then there would be a vector $n \ne 0$ in the plane with $b(n, v) = b(n, w) = 0$, so also $q(n) = 0$. The vectors perpendicular to $v$ form a space on which $q$ has only minus signs, since $v$ has used up the plus sign. So $q(n) < 0$, a contradiction.

If they are dependent, both sides are equal.

If $b(v, w) > 0$, then $q(v + w) = q(v) + q(w) + 2b(v, w) \ge q(v) + q(w) + 2\sqrt{q(v)q(w)}$, and that is the square of $\sqrt{q(v)} + \sqrt{q(w)}$.

For lengths, where all signs are plus, both inequalities stand the other way round. There the straight way is the shortest. Here it is the one on which most time passes.
:::

So [the sister who travels](A:geo.spacetime.eg-twins) is the younger one when they meet. She can come as near to no time at all as she likes, if she flies nearly with the light. The one plus sign among minus signs does all this. It is the same fact that makes a pass differ from a hollow.

:::found
- If a form has both signs, its zeros determine it up to a factor
- Who agrees about the speed of light agrees about the form $t^2 - x^2 - y^2$, up to a factor
- With a single plus sign the straight way is the one on which the clock runs longest
:::

# Counting roots by signs
@ How many real solutions has an equation that nobody can solve?

The equation $t^5 - 5t + 2 = 0$ cannot be solved by roots. But one may ask how many real solutions it has. And for this there is a method that needs only adding, multiplying and dividing. It makes a quadratic form of the equation and counts its signs. Charles Hermite found it in the middle of the nineteenth century.

:::piece roots
:::

*Change $p$ and $q$.* On the left is the curve $t^3 + pt + q$, and on the right stand the signs of a form that we shall construct. *How are the signs connected with the places where the curve meets the axis?*

Let $f$ be a real polynomial of degree $n$ with the highest term $t^n$, and let $t_1, \dots, t_n$ be its complex zeros, each as often as it occurs. We do not know them. For real numbers $y_0, \dots, y_{n-1}$ let
$$H(y) = \sum_{k=1}^n\bigl(y_0 + y_1t_k + y_2t_k^2 + \dots + y_{n-1}t_k^{n-1}\bigr)^2 .$$

:::try powersums
Show that $H$ is a real quadratic form whose coefficients one knows without knowing the zeros. Calculate them for $f = t^3 + pt + q$.
+++ A hint
If one multiplies out, one finds the sums $s_m = t_1^m + \dots + t_n^m$. What does the equation say about them?
+++ Ours
Multiplied out, $H(y) = \sum_{i,j}s_{i+j}\,y_iy_j$. The zeros that are not real come in pairs $t, \bar t$, so the sums $s_m$ are real. And they follow from the coefficients. For the cubic $s_0 = 3$, and $s_1 = 0$, since there is no term with $t^2$. From $(t_1 + t_2 + t_3)^2 = s_2 + 2(t_1t_2 + t_1t_3 + t_2t_3)$ comes $s_2 = -2p$. Each zero satisfies $t_k^3 = -pt_k - q$. If one adds this up, $s_3 = -ps_1 - 3q = -3q$, and after multiplying by $t_k$ also $s_4 = -ps_2 - qs_1 = 2p^2$. So
$$H = 3y_0^2 - 4p\,y_0y_2 - 2p\,y_1^2 - 6q\,y_1y_2 + 2p^2y_2^2 .$$
For higher degrees let $g(x) = (1 - t_1x)\cdots(1 - t_nx)$. Its coefficients are those of $f$ in the reverse order. Each factor contributes $\frac{t_kx}{1 - t_kx} = t_kx + t_k^2x^2 + \dots$ to $-x\frac{g^\prime(x)}{g(x)}$, so $-xg^\prime(x) = g(x)(s_1x + s_2x^2 + \dots)$. If one compares the coefficients, one finds $s_1, s_2, \dots$ one after the other. These are Newton's formulas.
:::

:::law Hermite's count
The number of plus signs of $H$ minus the number of minus signs is the number of different real zeros of $f$. The number of plus signs and minus signs together is the number of all different complex zeros.
:::

:::try hermite
Prove it.
+++ A hint
What does a pair $t, \bar t$ contribute to $H$? Write $y_0 + y_1t + \dots = A + iB$.
+++ Another hint
The different zeros be $z_1, \dots, z_m$. Show that the sums $y_0 + y_1z_k + \dots + y_{n-1}z_k^{n-1}$ for $k = 1, \dots, m$ can take any values.
+++ Ours
Let $z_1, \dots, z_m$ be the different zeros, and let $z_k$ occur $c_k$ times. Put $L_k(y) = y_0 + y_1z_k + \dots + y_{n-1}z_k^{n-1}$. That is the value of a polynomial of degree less than $n$ at $z_k$. Since $m \le n$, there is exactly one polynomial of degree less than $m$ with given complex values at $z_1, \dots, z_m$. If the values at conjugate places are conjugate, and real at real places, its coefficients are real, because the polynomial with the conjugate coefficients has the same values.

A real zero contributes $c_kL_k^2$, a square with a plus sign. A pair $z, \bar z$ with $L = A + iB$ contributes $c\,(A + iB)^2 + c\,(A - iB)^2 = 2cA^2 - 2cB^2$, one plus and one minus. So $H$ is a sum of squares with signs of $m$ real expressions: the $L_k$ for the real zeros and $A$, $B$ for each pair. By what we said above they can take any $m$ real values together. So they are independent and can be completed to coordinates.

By the law of inertia the signs are now known, in whatever way one calculates them. If there are $r$ different real zeros and $s$ pairs, there are $r + s$ plus signs and $s$ minus signs. The difference is $r$, and the sum $r + 2s = m$.
:::

:::try cubic
For the cubic the determinant of the table of $H$ is $-4p^3 - 27q^2$. What can you conclude if it is positive, and if it is negative?
+++ Ours
If the determinant is not $0$, there are three signs, so three different zeros. If it is positive, the number of minus signs is even, $0$ or $2$. But with $2$ minus signs the difference would be $1 - 2 = -1$, and the number of real zeros is not negative. So there are three plus signs, and three real zeros. If it is negative, there is an odd number of minus signs, so one, since three would give $-3$. Then there is $2 - 1 = 1$ real zero.
:::

With one more letter in the sum one can also ask *where* the zeros are.

:::try beyond
Let $a$ be a real number with $f(a) \ne 0$, and let $H_a(y) = \sum_k(t_k - a)\bigl(y_0 + y_1t_k + \dots + y_{n-1}t_k^{n-1}\bigr)^2$. What do its signs count? How does one get the number of different zeros between $a$ and $c$?
+++ A hint
What does a pair $z, \bar z$ contribute now? A complex number has a square root.
+++ Ours
A real zero contributes a plus sign if it is larger than $a$, and a minus sign if it is smaller. For a pair let $z - a = \beta^2$. Then the contribution is $c\,(\beta L)^2$ plus its conjugate, and with $\beta L = A + iB$ this is again one plus and one minus. As $\beta \ne 0$, the numbers $A$ and $B$ can still take any values. So the number of plus signs minus that of minus signs is the number of the different real zeros above $a$ minus the number of those below.

Call this $D(a)$. If $a < c$ and neither is a zero, then $D(a) - D(c)$ is twice the number of the different zeros between $a$ and $c$: each of them counts $+1$ in the first and $-1$ in the second.
:::

So one can enclose each real zero as narrowly as one likes and be sure that none has been forgotten. All that is needed is to make a form diagonal. That the forms are the same, whether one writes them with unknown zeros or with known sums, is the whole secret.

:::answer 1
**When are two quadratic forms the same?** What can one find out about a thing by making a form of it and counting signs?
:::

:::found
- From the coefficients of an equation one gets a form whose signs count the real solutions
- One form, written in two ways, carries what one knows over to what one looks for
:::

# Even or odd
@ What takes the place of the signs if there are only $0$ and $1$?

At a party there are six people, and some pairs know each other. You choose some of the guests, any number from none to all, and count the pairs of acquaintances among the chosen ones. Is this number even or odd? There are $64$ ways to choose.

:::piece guests
:::

*Press two guests one after the other to make them acquainted, or strangers again.* *Which numbers of even choices do you find? Are they spread at random?*

Let $x_i = 1$ if the guest $i$ is chosen, and $x_i = 0$ if not. Then the number of pairs among the chosen ones is the sum of $x_ix_j$ over all pairs that know each other. If we only ask whether it is even or odd, we calculate modulo $2$, and have a quadratic form $q$ over the field with the two elements $0$ and $1$.

In this field one cannot divide by $2$, and the theorem on sums of squares breaks down. [The form $xy$ has no such shape](A:lin.forms.false-characteristic-two), since $x^2 + y^2 = (x + y)^2$. So we need something else to compare forms by. Let us take the most simple thing that one could think of: *let the vectors vote.*

:::law The vote
Let $q$ be the form of a party with $m$ guests, and let $S$ be the number of even choices minus the number of odd ones. Then $S = 0$ or $S = \pm2^{(m+r)/2}$, where $r$ is a whole number between $0$ and $m$.
:::

:::try vote
Prove it, and say what $r$ is. Let $b(v, w) = q(v + w) - q(v) - q(w)$, and calculate $S^2$.
+++ A hint
$S = \sum_v(-1)^{q(v)}$. So $S^2 = \sum_{v,w}(-1)^{q(v) + q(v + w)}$.
+++ Another hint
For a fixed $w$, what is the sum of $(-1)^{b(v, w)}$ over all $v$?
+++ Ours
If $v$ runs through all vectors, so does $v + w$. Hence $S^2 = \sum_w\sum_v(-1)^{q(v) + q(v+w)}$. We have $q(v) + q(v + w) = q(w) + b(v, w)$ modulo $2$, as $2q(v) = 0$. So
$$S^2 = \sum_w(-1)^{q(w)}\sum_v(-1)^{b(v,w)} .$$
$b$ is linear in $v$. If $b(v, w) = 0$ for all $v$, the inner sum is $2^m$. Otherwise it is $0$, since $b(v, w)$ is $0$ for one half of the $v$ and $1$ for the other.

Let $R$ be the space of all $w$ with $b(v, w) = 0$ for all $v$, and $r$ its dimension. On $R$ the form is additive: $q(w + w^\prime) = q(w) + q(w^\prime)$. So the sum of $(-1)^{q(w)}$ over $R$ is $2^r$ if $q$ is $0$ on $R$, and otherwise $0$. Therefore $S^2 = 2^{m+r}$ or $S = 0$.
:::

So for six guests the number of even choices, $32 + \frac S2$, can only be $32$, $28$, $36$, $24$, $40$, $16$, $48$ or $64$ (and $0$ is impossible, as the empty choice is even). And if $r = 0$, if there is no such $w$ except $0$, it is always nearly a tie: $28$ to $36$ or $36$ to $28$. There is never a clear majority and never an exact balance.

Now the surprise. In this case the winner of the vote decides everything.

:::law The winner decides
Two quadratic forms in $m$ letters over the field with two elements, for both of which $r = 0$, are the same if and only if in both the same side wins, even or odd.
:::

Here the two basic forms in two letters are $h = xy$ and $k = x^2 + xy + y^2$. The first has the values $0, 0, 0, 1$, the second $0, 1, 1, 1$. So $S = 2$ for $h$ and $S = -2$ for $k$.

:::try winner
Prove the law. (a) Show that a form with $r = 0$ is a sum of forms $h$ and $k$ in separate pairs of letters. (b) Show that $k + k$ and $h + h$, each in four separate letters, are the same. (c) Finish.
+++ A hint
For (a) use this: [there is a basis](A:lin.forms.alternating) $e_1, f_1, \dots, e_n, f_n$ with $b(e_i, f_i) = 1$, in which all other products are $0$.
+++ Another hint
For (b) let $e, f$ and $e^\prime, f^\prime$ be the basis vectors of the two forms $k$. Look at $e + e^\prime$ and $f + e^\prime$.
+++ Ours
(a) $b(v, v) = q(2v) - 2q(v) = 0$, and $r = 0$, so there is such a basis, and $m = 2n$. As the products between different pairs are $0$, $q$ is the sum of its parts on the planes of $e_i, f_i$. On such a plane $q(e + f) = q(e) + q(f) + 1$. So among the three values at $e$, $f$, $e + f$ there is an odd number of ones. If it is one, take the two vectors with the value $0$ as a basis, and the form is $xy$, that is $h$. If it is three, the form is $k$.

(b) For $k + k$ let $u = e + e^\prime$ and $v = f + e^\prime$. Both have the value $1 + 1 = 0$, and $b(u, v) = b(e, f) = 1$, as $b(e^\prime, e^\prime) = 0$. Then let $u^\prime = e + f + f^\prime$ and $v^\prime = e + f + e^\prime + f^\prime$. Their values are $1 + 1 = 0$ too, and $b(u^\prime, v^\prime) = b(f^\prime, e^\prime) = 1$. All products between the two pairs are $0$, for example $b(u, u^\prime) = b(e, f) + b(e^\prime, f^\prime) = 0$ and $b(v, v^\prime) = b(f, e) + b(e^\prime, f^\prime) = 0$; in the same way $b(u, v^\prime) = b(v, u^\prime) = 0$. So in this basis the form is $h + h$.

(c) By (b) two parts $k$ can always be replaced by two parts $h$. So $q$ is the same as $h + \dots + h$ or as $h + \dots + h + k$. For a sum in separate letters the numbers $S$ are multiplied, since $(-1)^{q + q^\prime} = (-1)^q(-1)^{q^\prime}$. So $S = 2^n$ in the first case, and the even ones win, and $S = -2^n$ in the second, and the odd ones win. New coordinates only give the voters new names and do not change the count. So the two cases are different, and the winner tells which one it is.
:::

The Turkish mathematician Cahit Arf found what decides in this case, and more generally in fields with $1 + 1 = 0$. His portrait, with a formula for the number that bears his name, [is on the note of ten lira](https://en.wikipedia.org/wiki/Cahit_Arf). That one finds it by a vote makes it easy to remember.

:::read R:dev.lin.forms.finite.circle-on-a-clock | What are the forms over a finite field?
There the number of elements is odd, and the determinant decides.
:::

:::found
- The even and the odd choices at a party are either equally many, or they differ by a power of $2$ or its negative
- For forms with $r = 0$ over the field with two elements, the winner of the vote says which form it is
:::

# Values that multiply
@ Why are $2$, $4$, $8$ and $16$ squares better than $3$?

The product of two sums of two squares [is a sum of two squares](A:nt.squares.brahmagupta): $5 \cdot 13 = 65 = 64 + 1$. For four squares [there is a formula](A:nt.squares.euler-four) too. For three there is none, as an example shows.

:::try threesquares
$3 = 1 + 1 + 1$ and $5 = 4 + 1 + 0$ are sums of three squares. Show that $15$ is not, not even with fractions.
+++ A hint
[A number $4^a(8b + 7)$](A:nt.squares.not-three) is never a sum of three squares of whole numbers.
+++ Ours
If $15$ were a sum of three squares of fractions with the common denominator $t$, then $15t^2$ would be one of whole numbers. Write $t = 2^as$ with an odd $s$. Then $15t^2 = 4^a \cdot 15s^2$, and $15s^2$ leaves $7$ on division by $8$, since $s^2$ leaves $1$. So it is of the forbidden kind.
:::

Formulas for eight squares exist as well. Then it ends: one can show that [such a formula](A:ring.clifford.hurwitz), in which the squares on the right are those of sums of products of the letters, exists for $n$ squares only if $n$ is $1$, $2$, $4$ or $8$. That sounds final. But Albrecht Pfister noticed in the sixties of the last century that it is not the end of the story, if one does not insist on formulas without denominators. And he found it not by calculating but by asking when two forms are the same.

:::law Sixteen squares and more
Let $K$ be a field, and let $c \ne 0$ be a sum of $2^n$ squares of numbers from $K$. Then the forms
$$x_1^2 + x_2^2 + \dots + x_{2^n}^2 \qquad\text{and}\qquad c\,x_1^2 + c\,x_2^2 + \dots + c\,x_{2^n}^2$$
are the same. So if $c$ and $d$ are sums of $2^n$ squares, then $cd$ is one too.
:::

Everything comes from forms with two letters.

:::try binary
Let one be able to divide by $2$ in $K$, and let $a$, $b$ and $a + b$ be different from $0$. Show that $ax^2 + by^2$ is the same as $(a + b)x^2 + ab(a + b)y^2$.
+++ A hint
Where does the first form take the value $a + b$? Which vectors are perpendicular to this one?
+++ Ours
At $(1, 1)$ it has the value $a + b$. The product that belongs to it is $ax x^\prime + by y^\prime$, and $(b, -a)$ is perpendicular to $(1, 1)$, because $ab - ba = 0$. Its value is $ab^2 + ba^2 = ab(a + b)$. The two vectors are independent, as $a + b \ne 0$. In this basis the form is $(a + b)x^2 + ab(a + b)y^2$.
:::

:::try pfister
Prove the law by induction on $n$. Let $\varphi$ be the sum of $2^n$ squares in separate letters, and write $c\varphi$ for the form multiplied by $c$, and $\varphi + \psi$ for a sum in separate letters. Let $c = a + b$, where $a$ and $b$ are sums of $2^n$ squares.
+++ A hint
The sum of $2^{n+1}$ squares is $\varphi + \varphi$. Where may one replace $\varphi$ by $a\varphi$?
+++ Another hint
$a\varphi + b\varphi$ consists of $2^n$ forms $ax^2 + by^2$.
+++ Ours
If $1 + 1 = 0$ in $K$, a sum of squares is a square, $c = s^2$, and one takes the new letters $sx_i$. So let $1 + 1 \ne 0$.

For $n = 0$ we have $c = s^2$, and it is the same. Let the law hold for $n$, and let $c = a + b \ne 0$.

If $a \ne 0$ and $b \ne 0$, then $\varphi$ is the same as $a\varphi$ and as $b\varphi$, by the law for $n$. So $\varphi + \varphi$ is the same as $a\varphi + b\varphi$. By the last task, applied to each pair of letters, this is the same as $c\varphi + abc\varphi$. Now $\varphi$ is the same as $b\varphi$, so $a\varphi$ is the same as $ab\varphi$, and hence $ab\varphi$ is the same as $\varphi$. So $abc\varphi$ is the same as $c\varphi$. Altogether $\varphi + \varphi$ is the same as $c\varphi + c\varphi$, which was to be proved.

If $a = 0$, then $c = b$ is a sum of $2^n$ squares, and $\varphi$ is the same as $c\varphi$. So $\varphi + \varphi$ is the same as $c\varphi + c\varphi$. For $b = 0$ it is the same.

For the last sentence let $d = y_1^2 + \dots + y_{2^n}^2$. Then $cd$ is a value of $c\varphi$, if $c \ne 0$. The same form $\varphi$ takes the same values. And for $c = 0$ it is clear.
:::

So the product of two sums of sixteen squares is a sum of sixteen squares, over each field. There is even a formula, but with denominators. Nobody would have liked to look for it by multiplying out.

This has a strange consequence. In the complex numbers $-1$ is a square. In other fields it is no sum of squares at all, as in the real numbers. In others again it is a sum of two squares, but not a square. So for each field one may ask how many squares one needs for $-1$.

:::law Always a power of two
Let $K$ be a field in which $-1$ is a sum of squares, and let $s$ be the smallest number of squares that suffice. Then $s$ is a power of $2$.
:::

:::try level
Show first that it cannot be $3$. Then prove the law.
+++ A hint
If $-1 = a^2 + b^2 + c^2$, then $1 + a^2 = -(b^2 + c^2)$.
+++ Another hint
Let $2^n \le s < 2^{n+1}$. Split $1 + a_1^2 + \dots + a_s^2 = 0$ into two parts.
+++ Ours
Let $-1 = a^2 + b^2 + c^2$. Then $1 + a^2 = -(b^2 + c^2)$. If this is $0$, already $-1 = a^2$. Otherwise
$$-1 = \frac{1 + a^2}{b^2 + c^2} = \frac{(1 + a^2)(b^2 + c^2)}{(b^2 + c^2)^2} ,$$
and the numerator is a sum of two squares. So two suffice.

In general let $2^n \le s < 2^{n+1}$ and $0 = 1 + a_1^2 + \dots + a_s^2$. Let $A$ be the sum of the first $2^n$ of these $s + 1$ squares, where the first is $1 = 1^2$, and $B$ the sum of the others. These are $s + 1 - 2^n \le 2^n$ squares. Then $A = -B$. And $A \ne 0$, since otherwise $-1$ would be a sum of $2^n - 1$ squares, fewer than $s$. So
$$-1 = \frac AB = \frac{AB}{B^2} ,$$
and $AB$ is a sum of $2^n$ squares by the law. So $2^n$ squares suffice for $-1$, and $s = 2^n$.
:::

So a question about single numbers, whether $-1$ is a sum of squares, has an answer that nobody would expect from the numbers. It comes from doubling: if a form is the same as its multiples by its own values, the form put beside itself is so too.

:::found
- If $c \ne 0$ is a sum of $2^n$ squares, multiplying by $c$ does not change the form of $2^n$ squares
- So sums of $2^n$ squares can be multiplied, over any field
- The number of squares that one needs for $-1$ is always a power of $2$, if there is one
:::

# Along the river
@ What if only whole numbers are allowed?

Now the strictest case. The new letters should be sums of *whole* multiples of the old ones, and the old ones of the new ones. Then a form is the same as its list of values on all pairs of whole numbers, if one also knows how the pairs are added. John Conway drew this as a landscape.

Two vectors $u$ and $w$ form a *basis* if each pair of whole numbers is $ku + lw$ with whole $k$ and $l$. Then $u$ and $u + w$ are also a basis, as are $w$ and $u + w$, $u$ and $u - w$, $w$ and $u - w$.

:::piece river
:::

Each region belongs to a vector and bears the value of the form there. In the middle one sees the border between the regions of $u$ and $w$. At its ends are the regions of $u + w$ and $u - w$. *Press one of the four roads to go on.* *Where are the smallest values? What happens with the form $x^2 - 7y^2$, which has both signs?*

:::try fourvalues
How does one find the value in the fourth region from the three others?
+++ Ours
$q(u + w) + q(u - w) = 2\bigl(q(u) + q(w)\bigr)$. The products of $u$ and $w$ cancel, and it is the rule for the sides and the diagonals of a parallelogram. So one can go through the whole landscape by adding alone.
:::

First let all values be positive except at $0$. Then there is a deepest place, and there one can read off everything.

:::law The lowest place
Let $q = ax^2 + hxy + cy^2$ with whole numbers $a, h, c$ be positive except at $0$. It is the same, over the whole numbers, as exactly one form with $0 \le h \le a \le c$.
:::

:::try lowest
Prove it. For the second part show that for such a form $a$ is the smallest value other than $0$, and $c$ the smallest value at vectors that are not multiples of one chosen vector with the value $a$.
+++ A hint
Choose $u$ with the smallest value, and then $w$ with the smallest value among all vectors that form a basis with $u$.
+++ Another hint
For $x, y \ne 0$ show that $ax^2 - h|xy| + cy^2 \ge a - h + c$.
+++ Ours
Among the whole numbers that occur as values there is a smallest positive one, $a = q(u)$. The two coordinates of $u$ have no common divisor $t > 1$, since otherwise $q\bigl(\frac ut\bigr)$ would be smaller. So $u$ belongs to a basis $u, w$. All other $w$ that do are $\pm w + ku$. Choose one with the smallest value $c$. Then $c \ge a$. Let $h = q(u + w) - a - c$. As $q(w \pm u) = a \pm h + c \ge c$, we have $|h| \le a$. If $h < 0$, take $-w$ for $w$.

Now let $0 \le h \le a \le c$ and $x, y \ne 0$. If $|x| \ge |y|$, then $ax^2 - h|xy| = |x|(a|x| - h|y|) \ge |y|(a|y| - h|y|) = (a - h)y^2$. So $q(x, y) \ge (a - h + c)y^2 \ge a - h + c$. If $|x| \le |y|$, one gets in the same way $cy^2 - h|xy| \ge (c - h)x^2$ and the same result. And $a - h + c \ge c$. At $(x, 0)$ the values are $ax^2$, at $(0, y)$ they are $cy^2$. So the smallest value is $a$. If one leaves out all multiples of a vector with the value $a$, the smallest value that remains is $c$: for the multiples of $(1, 0)$ this is clear now, and if another vector has the value $a$, then $c = a$, and both $(1, 0)$ and the other one have this value, but are not multiples of each other.

So $a$ and $c$ depend only on the values, and not on the coordinates. The number $4ac - h^2$ does not change either, because it is multiplied by the square of a determinant that is $\pm1$. So $h \ge 0$ is fixed as well.
:::

:::try threeforms
Which of the forms $x^2 + 5y^2$, $\;2x^2 + 2xy + 3y^2$, $\;x^2 + y^2$, $\;10x^2 + 14xy + 5y^2$ are the same over the whole numbers?
+++ Ours
The first three are at their lowest places, and they are different. The numbers $4ac - h^2$ are $20$, $20$, $4$ and $200 - 196 = 4$. So the last one can only be the same as $x^2 + y^2$, or as another form with $4ac - h^2 = 4$. From $h \le a \le c$ comes $4 = 4ac - h^2 \ge 3a^2$, so $a = 1$, then $h = 0$, as $4c - h^2 = 4$ needs an even $h$, and $c = 1$. So there is only one such form, and the last is the same as $x^2 + y^2$. Indeed $10x^2 + 14xy + 5y^2 = (x + y)^2 + (3x + 2y)^2$.

The first two have the same determinant. Over the real numbers they are the same, but not here: the first takes the value $1$ and the second does not.
:::

Now let the form have both signs, but let it never be $0$ at a pair of whole numbers other than $(0, 0)$, as $x^2 - 7y^2$. Then there are regions with positive and regions with negative values, and between them a line of borders. Conway called it the *river*. One can go along it: if $q(u) > 0 > q(w)$, then $q(u + w)$ is not $0$. If it is positive, let $u + w$ take the place of $u$, and if it is negative, that of $w$. So on both banks there is again one sign.

:::law The river repeats itself
Let $q = ax^2 + hxy + cy^2$ with whole numbers, $a > 0 > c$, and let $q$ be $0$ only at $(0, 0)$. If one goes along the river from $(1, 0)$, $(0, 1)$, the numbers $q(u)$, $q(w)$, $q(u + w)$ repeat periodically, from the beginning on.
:::

:::try riverlaw
Prove it. What does it say about the equation $x^2 - dy^2 = 1$, where $d > 0$ is a whole number that is not a square?
+++ A hint
In the basis $u, w$ let the form be $a^\prime x^2 + h^\prime xy + c^\prime y^2$. Which number is the same everywhere? How many possibilities are there?
+++ Another hint
Can one also go back along the river, without having to choose?
+++ Ours
The number $D = h^2 - 4ac$ is the same in each basis. Along the river $a^\prime > 0 > c^\prime$, so $D = h^{\prime2} + 4a^\prime|c^\prime|$. All terms are positive or $0$. So there are only finitely many triples $(a^\prime, h^\prime, c^\prime)$ for this $D$, and some triple comes twice.

The triple determines the next step. It also determines the one before. If one has come to $u, w$, the basis before was $u - w, w$ or $u, w - u$. In the first case $q(u - w) > 0$, in the second $q(w - u) < 0$. As these are the same number, only one of the cases fits. So if two triples agree, those before them agree as well, back to the first one. Hence the first triple comes again.

For $x^2 - dy^2$ one starts with $u = (1, 0)$ and the value $1$. After one period one is at a basis $u, w$ with the same triple, so $q(u) = 1$. Each step adds vectors whose coordinates are not negative, and so $u$ and $w$ never come back to the first ones: the sum of all their coordinates grows in each step. So after each further period one has another basis $u$, $w$ with the same triple, and a linear map that takes $(1, 0), (0, 1)$ to it and keeps the form. In this way one gets infinitely many solutions of $x^2 - dy^2 = 1$. (Only finitely many periods could give the same $u$: if $u$ stayed the same from some place on, $w$ would be changed by $u$ again and again, and $q(w + ku)$ would be positive for large $k$.)
:::

For $d = 7$ the river leads from $(1, 0)$ to $(8, 3)$, and $64 - 7 \cdot 9 = 1$.

So for two letters the question is settled also for whole numbers. With more letters it gets richer. Two forms that are the same take the same values equally often. Is the reverse also true? For positive forms in at most three letters it is, as Alexander Schiemann proved in 1994. In four letters he had found two different forms that take each value equally often. The first such pair had been noticed by John Milnor in 1964, in sixteen letters. One can [hear these forms](https://arxiv.org/abs/2110.09457) as drums without a rim, and in four dimensions two different drums can have the same sound.

:::answer 2
**When are two quadratic forms the same?** How does the answer change if one passes from real numbers to fractions, to remainders modulo $2$ and to whole numbers?
:::

:::found
- Over the whole numbers a positive form in two letters is known by its lowest place
- A form with both signs that is never $0$ has a river, and along it everything repeats
- So $x^2 - dy^2 = 1$ has infinitely many solutions, if $d$ is positive and not a square
:::

# Your turn
@ Which forms are hidden in other things?

## Four problems

:::try products
**All products.** How many plus signs, minus signs and zeros has the sum of all products $x_ix_j$ with $i < j$, in $n \ge 2$ real letters? And what are the signs of the form $X \mapsto \operatorname{tr}(X^2)$ on the space of all real tables with $n$ rows and $n$ columns?
+++ A hint
For the first: what is the form on the vectors with $x_1 + \dots + x_n = 0$?
+++ Another hint
For the second: each table is the sum of one that is symmetric and one that changes its sign under reflection.
+++ Ours
The sum is $\frac12\bigl((x_1 + \dots + x_n)^2 - x_1^2 - \dots - x_n^2\bigr)$. On the vectors with the sum $0$ it is negative except at $0$, and this is a space of dimension $n - 1$. So there are at least $n - 1$ minus signs. At $(1, \dots, 1)$ it is positive. So there is one plus sign, and no zero.

Let $X = A + B$ with $A^{\mathsf T} = A$ and $B^{\mathsf T} = -B$. Then $\operatorname{tr}(A^2)$ is the sum of the squares of all entries of $A$, and $\operatorname{tr}(B^2)$ is minus the sum of those of $B$. And $\operatorname{tr}(AB) = \operatorname{tr}\bigl((AB)^{\mathsf T}\bigr) = -\operatorname{tr}(BA)$, so $\operatorname{tr}(AB + BA) = 0$. Hence there are $\frac{n(n+1)}2$ plus signs, $\frac{n(n-1)}2$ minus signs and no zeros.
:::

:::try odddistances
**Four points with odd distances.** Show that there are no four points in the plane whose six distances are all odd whole numbers.
+++ A hint
Take the form $2q$ from the chapter on distances and calculate its determinant modulo $8$.
+++ Ours
The square of an odd number leaves $1$ on division by $8$. The table of $2q$ has the entries $d_{0i}^2 + d_{0j}^2 - d_{ij}^2$. On the diagonal this is $2d_{0i}^2$, which leaves $2$, and outside $1 + 1 - 1 = 1$. So modulo $8$ the determinant is that of $\begin{pmatrix} 2 & 1 & 1\\ 1 & 2 & 1\\ 1 & 1 & 2\end{pmatrix}$, which is $4$. So it is not $0$, and $q$ has three signs. For points in the plane it would have at most two.
:::

:::try allfriends
**Everybody knows everybody.** At a party with $m$ guests all know each other. Of how many choices does one get an even number of pairs? Calculate the difference $S$ of the vote for each $m$.
+++ A hint
With $k$ chosen guests there are $\frac{k(k-1)}2$ pairs. For which $k$ is this even?
+++ Another hint
The signs for $k = 0, 1, 2, 3, \dots$ are $+, +, -, -, +, +, \dots$ Write them with the powers of $i$.
+++ Ours
The number is even if $k$ leaves $0$ or $1$ on division by $4$. The sign is $(-1)^{k(k-1)/2} = \operatorname{Re}\bigl((1 - i)\,i^k\bigr)$: for $k = 0, 1, 2, 3$ this is $1, 1, -1, -1$. So
$$S = \sum_k\binom mk\operatorname{Re}\bigl((1 - i)\,i^k\bigr) = \operatorname{Re}\bigl((1 - i)(1 + i)^m\bigr) .$$
For $m \ge 1$ this is $2\operatorname{Re}\,(1 + i)^{m-1}$, as $(1 - i)(1 + i) = 2$. So for $m = 1, 2, 3, \dots$ one gets $2, 2, 0, -4, -8, -8, 0, 16, \dots$, and after eight guests more everything is multiplied by $16$. The number of even choices is $2^{m-1} + \frac S2$. For eight guests it is $128 + 8 = 136$.
:::

:::try circles
**A form of circles.** To the circle with the centre $(u, v)$ and the radius $\varrho > 0$ belongs the vector $(u, v, \varrho)$, and the form is $q = u^2 + v^2 - \varrho^2$. Let $C$ and $C^\prime$ be two circles with the vectors $z$ and $z^\prime$. What does $q(z - z^\prime) = 0$ mean? And what does $q(z - z^\prime) > 0$ mean, and $q(z - z^\prime) < 0$?
+++ Ours
Let $d$ be the distance of the centres. Then $q(z - z^\prime) = d^2 - (\varrho - \varrho^\prime)^2$. So $q = 0$ means $d = |\varrho - \varrho^\prime|$: one circle touches the other from inside, or they are equal. If $q > 0$, then $d > |\varrho - \varrho^\prime|$, and neither of the circles lies inside the other one. If $q < 0$, one of them lies completely inside the other and does not touch it.

So circles that touch from inside are like events that are joined by light, with the radius as time. And by the law on zeros a linear map of the vectors $(u, v, \varrho)$ that keeps the touching keeps the form up to a factor.
:::

## Still open

**How many squares does one need?** Let $f$ be a fraction of real polynomials in $n$ letters that is never negative where it is defined. Emil Artin proved in 1927 that $f$ is a sum of squares of such fractions. Pfister showed with his forms that $2^n$ squares are always enough. For two letters one really needs four, as John Cassels, William Ellison and Pfister found out. For three letters one knows that $5$ are sometimes needed and that $8$ always suffice. Whether it is $5$, $6$, $7$ or $8$ nobody knows. In general one knows only that the number lies between $n + 2$ and $2^n$, and [it is not even known](https://arxiv.org/abs/2302.11425) whether it grows like the one or like the other.

:::answer 3
**When are two quadratic forms the same?** Answer for the last time. Say what one may change, what remains, and what one can use it for.
:::

:::ours
**Our answer.** Two forms are the same if one becomes the other by new letters. What is allowed as new letters depends on the numbers. So there is not one answer but one for each kind of numbers.

Over the real numbers only the signs remain: how many plus, how many minus, how many zeros. With fractions the determinant up to squares remains too, and there are further differences. Modulo $2$, for forms with $r = 0$, a vote among the vectors decides. Over the whole numbers, for two letters and positive values, it is the lowest place.

The use lies in the two directions of the word "same". If two forms are the same, what one sees in one way of writing holds in the other. So distances tell whether there are points, the coefficients of an equation tell the number of its real solutions, and a sum of $2^n$ squares, compared with its own multiples, tells that such sums can be multiplied. If they are not the same, some number shows it, and to find this number is the real work.
:::

:::found
- Three kinds of level places without a level direction: summit, hollow and pass
- A form that says whether distances are possible
- Light, which knows a form by its zeros, and the clock that runs longest on the straight way
- The number of real solutions as a difference of signs
- A vote that decides between forms modulo $2$
- Products of sums of $2^n$ squares
- A landscape of whole numbers with a lowest place or a river
:::
