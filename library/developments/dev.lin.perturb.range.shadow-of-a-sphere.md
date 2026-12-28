---
id: dev.lin.perturb.range.shadow-of-a-sphere
title: Which values does a matrix take on unit vectors?
status: draft
commission: the reading "what-values-form-any-matrix" of the inquiry "perturb" in docs/proposals/levels (issue 1651)
checks: dev.lin.perturb.range.shadow-of-a-sphere/checks/
mathematics: dev.lin.perturb.range.shadow-of-a-sphere/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

For a Hermitian matrix the value $\langle Av, v \rangle$ at a unit vector $v$ is an average of the eigenvalues, with weights that are not negative and have the sum $1$. Now take a matrix that is not Hermitian:

$$N = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix} .$$

Its only eigenvalue is $0$. If the values were averages of the eigenvalues, they would all be $0$. But at $v = \frac1{\sqrt2}(1, 1)$ the value is $1$.

:::write guess line | Write your guess
Let $v$ run through all complex unit vectors with two coordinates. Which numbers are the values $\langle Nv, v \rangle$?
:::

## The values of one matrix

For two complex vectors we take the inner product $\langle u, v \rangle = \sum_i u_i\overline{v_i}$. The values of a complex matrix $A$ with $n \ge 1$ rows and columns are the complex numbers

$$\langle Av, v \rangle = \sum_{i, j} a_{ij}\,\overline{v_i}\,v_j$$

at the vectors $v$ with $\sum_i |v_i|^2 = 1$.

:::pause
Calculate the value of $N$ at $(v_1, v_2)$. How large can its absolute value be? Which numbers are reached?
+++
It is $2\,\overline{v_1}\,v_2$. From $(|v_1| - |v_2|)^2 \ge 0$ we get $2|v_1||v_2| \le |v_1|^2 + |v_2|^2 = 1$. So no value has an absolute value above $1$.

And every number $z$ with $|z| \le 1$ is reached. With $v_1 = \cos t$, $v_2 = e^{is}\sin t$ and $0 \le t \le \frac\pi4$ the value is $e^{is}\sin 2t$, and here $\sin 2t$ runs through all numbers from $0$ to $1$.
:::

The values of $N$ fill the disc with the radius $1$ around $0$. One eigenvalue, and a whole disc of values. The disc must know something about $N$ that the eigenvalue does not say.

:::recall guess
This was your guess about the values:
:::

What shapes are possible for other matrices? One could fear the worst: the unit vectors of $\mathbb{C}^2$ form a surface of three dimensions in a space of four, and it is pressed into a plane. But for size two one can look at it.

## The lines are the points of a sphere

If one multiplies $v$ by a number $e^{is}$, the value does not change, since $e^{is}\,\overline{e^{is}} = 1$. So all unit vectors on one complex line through $0$ have the same value. Three real numbers say which line it is:

$$\begin{aligned} x + iy &= 2\,\overline{v_1}\,v_2, \\ z &= |v_1|^2 - |v_2|^2 . \end{aligned}$$

:::pause
Calculate $x^2 + y^2 + z^2$ for a unit vector. Which vectors belong to $(0, 0, 1)$ and to $(0, 0, -1)$?
+++
$$\begin{aligned} & 4|v_1|^2|v_2|^2 + \bigl(|v_1|^2 - |v_2|^2\bigr)^2 \\ & \quad = \bigl(|v_1|^2 + |v_2|^2\bigr)^2 = 1 . \end{aligned}$$

So $(x, y, z)$ lies on the unit sphere. For $z = 1$ we have $v_2 = 0$, so this is the line of $(1, 0)$. For $z = -1$ it is the line of $(0, 1)$.
:::

Every point of the sphere occurs. If $z > -1$, take $v_1 = \sqrt{\frac{1 + z}2}$ and $v_2 = \frac{x + iy}{2v_1}$. If $z = -1$, take $(0, 1)$. And only one line belongs to each point: if $z > -1$, then $v_1 \ne 0$, and one can multiply $v$ by a number $e^{is}$ so that $v_1$ becomes positive. Then $v_1$ and $v_2$ must be the numbers just given. If $z = -1$, then $v_1 = 0$. *The complex lines through $0$ in $\mathbb{C}^2$ are the points of a sphere.* In quantum mechanics it is called the Bloch sphere.

What becomes of the value? Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with complex entries.

:::pause
Express $|v_1|^2$, $|v_2|^2$, $\overline{v_1}v_2$ and $v_1\overline{v_2}$ by $x$, $y$ and $z$. What does the value look like?
+++
Because of $|v_1|^2 + |v_2|^2 = 1$ we have $|v_1|^2 = \frac{1 + z}2$ and $|v_2|^2 = \frac{1 - z}2$. And $\overline{v_1}v_2 = \frac{x + iy}2$, $v_1\overline{v_2} = \frac{x - iy}2$. So

$$\begin{aligned} \langle Av, v \rangle = \tfrac12\bigl( & a + d + (a - d)z \\ & {} + (b + c)x + i(b - c)y \bigr) . \end{aligned}$$
:::

No squares are left. The value is a constant plus multiples of $x$, $y$ and $z$ by fixed complex numbers. So *the set of values is the shadow of a sphere*: the image of the sphere in the plane under a linear map, moved by a constant.

## The shadow of the sphere is that of the ball

A set is convex if with any two points it contains the segment between them. A sphere is hollow, and so it is not convex. But a shadow does not show this.

:::pause
A linear map from the space of three dimensions to the plane sends some line through $0$ to $0$. Why? What follows for the images of the ball and of the sphere?
+++
Three dimensions do not fit into two, so there is a vector $w \ne 0$ that is sent to $0$. Let $p$ be a point of the closed ball. All points $p + tw$ have the same image. This line meets the sphere, for it begins in the ball and leaves it. So the image of $p$ is also the image of a point of the sphere.
:::

So the sphere and the closed ball have the same image. The ball is convex. A linear map sends the points between two others to points between their images, and adding a constant only moves everything. *So the set of values is convex*, for every matrix of size two.

One can say more. The shadow of a ball is an ellipse with its interior, or, if the map is not onto the plane, a segment or a point. Every matrix of size two has the form $\begin{pmatrix} \alpha & b \\ 0 & \delta \end{pmatrix}$ with a real $b \ge 0$ [in a suitable orthonormal basis][^form], and the set of values does not depend on the orthonormal basis. So these matrices show all the shapes that are possible.

[^form]: Take a unit eigenvector as the first vector and a unit vector perpendicular to it as the second. If one multiplies the second one by a number $e^{is}$, the entry $b$ is multiplied by $e^{is}$ too. So one can make it real and not negative.

::live lin-perturb/shadow

## Every size

Now let $A$ have $n \ge 2$ rows and columns, and let $v$ and $w$ be two unit vectors with different values. Is every number on the segment between the two values again a value?

:::pause
Why are $v$ and $w$ linearly independent? How does the question become one of size two?
+++
If $w$ were a multiple of $v$, it would be $e^{is}v$, with the same value. So they span a plane $E$. Choose an orthonormal basis $e_1, e_2$ of $E$. For $u = c_1e_1 + c_2e_2$ we have $\langle Au, u \rangle = \sum_{i, j} \langle Ae_j, e_i \rangle\,\overline{c_i}\,c_j$. These are the values of a matrix of size two at $c$, and $u$ is a unit vector exactly if $c$ is one. They form a convex set that contains the two given values, and so the whole segment between them.
:::

:::atom lin.inequalities.numerical-range | The numerical range is convex
Let $A$ be a complex matrix with $n \ge 1$ rows and columns. The set

$$W(A) = \{\langle Av, v \rangle : v \in \mathbb{C}^n,\ \|v\| = 1\}$$

is convex, closed and bounded, and it contains all eigenvalues of $A$. If $A$ is normal, it is the smallest convex set that contains the eigenvalues.

For the matrix $N$ it is the closed disc with the radius $1$ around $0$.
:::

The set $W(A)$ is called the numerical range of $A$. That it contains the eigenvalues is seen at once: at a unit eigenvector the value is the eigenvalue. It is closed and bounded because the unit vectors form a closed and bounded set and the value is continuous.

Otto Toeplitz studied this set in 1918 and Felix Hausdorff proved in 1919 that it is convex. The way over size two and a linear image was described by Chandler Davis in 1971.

With real vectors alone the set of values need not contain the eigenvalues. For [a quarter turn](/read/dev.lin.invariant.field.quarter-turn) such as $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ every *real* vector is perpendicular to its image, so all values at real unit vectors are $0$. But the eigenvalues are $i$ and $-i$, and with complex vectors one gets the whole segment between them, because a quarter turn is normal.

## What a normal matrix shows

[A normal matrix][^normal] has an orthonormal basis $e_1, \dots, e_n$ of eigenvectors, with the eigenvalues $\lambda_1, \dots, \lambda_n$. For $v = \sum c_je_j$ the value is $\sum |c_j|^2\lambda_j$, an average of the eigenvalues, now of complex ones. All averages occur. So the set of values is [the smallest convex set that contains the eigenvalues](/read/dev.geo.between.hull.the-dog-is-home): a polygon with its interior, whose corners are eigenvalues, or a segment, or a point. Here the set tells nothing new.

[^normal]: A complex matrix $A$ is normal if it commutes with its conjugate transpose $A^*$. These are exactly the matrices with an orthonormal basis of eigenvectors. [How does one see that an operator has an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.normal.row-and-column)

:::pause
Suppose that $W(A)$ is the smallest convex set that contains the eigenvalues. Must $A$ be normal? Look at the matrix of size five that is built from the diagonal matrix with $1$, $\omega$, $\omega^2$, where $\omega = e^{2\pi i/3}$, and the block $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$.
+++
No. The values of the block fill the disc with the radius $\frac12$ around $0$. A unit vector has a part for each block, and the value is an average of a value of the one and a value of the other. The triangle with the corners $1$, $\omega$, $\omega^2$ contains this disc: its sides have exactly the distance $\frac12$ from $0$. So the values of the whole matrix fill the triangle and nothing more. The eigenvalues are its corners and $0$. But the matrix is not normal, because $0$ has only one line of eigenvectors in the block.
:::

*A large set of values can hide what a small block does.* For a matrix of size two this cannot happen. Write it as $\begin{pmatrix} \alpha & b \\ 0 & \delta \end{pmatrix}$ with $b \ge 0$, as above. If it is not normal, then $b > 0$, and the values with $z = 0$ alone form a circle of the radius $\frac b2$. This does not fit into the segment between the two eigenvalues.

::drills values

## Growing before it dies out

What does the set say that the eigenvalues do not? Let a state $x(t)$ change by the law $x' = Ax$. If all eigenvalues of $A$ have negative real parts, [every state dies out in the end](/read/dev.ana.ode.stability.worse-before-better). But on the way it can grow.

:::pause
Calculate the derivative of $\|x\|^2 = \langle x, x \rangle$. When does the length of no state ever grow?
+++
$$\begin{aligned} \frac{d}{dt}\langle x, x \rangle &= \langle Ax, x \rangle + \langle x, Ax \rangle \\ &= 2\operatorname{Re}\langle Ax, x \rangle . \end{aligned}$$

If $x \ne 0$ and $v = \frac{x}{\|x\|}$, this is $2\|x\|^2\operatorname{Re}\langle Av, v \rangle$. So if no value of $A$ has a positive real part, the length never grows. And if the value at some unit vector $v$ has a positive real part, the length grows at first when one begins at $v$.
:::

*The eigenvalues decide whether every state dies out. The values on unit vectors decide whether some state can grow.* For $A = \begin{pmatrix} -1 & 10 \\ 0 & -1 \end{pmatrix}$ the only eigenvalue is $-1$, and everything dies out. But the values fill the disc with the radius $5$ around $-1$, and it reaches as far as $4$. So there are states that grow at first.

::drills use

:::write shadow proof | The shadow, from memory
Let $a, b, c, d$ be complex numbers, and for $(x, y, z) \in \mathbb{R}^3$ let

$$\begin{aligned} L(x, y, z) = \tfrac12\bigl( & a + d + (a - d)z \\ & {} + (b + c)x + i(b - c)y \bigr) . \end{aligned}$$

(a) Show that for every point $p$ of the closed unit ball there is a point $q$ of the unit sphere with $L(q) = L(p)$.

(b) Conclude that the image of the unit sphere under $L$ is convex.
+++ hint
(a) Is there a direction in which $L$ does not change? (b) Which set has the same image?
+++
(a) The map $L - L(0)$ is linear over the real numbers, from a space of dimension $3$ to $\mathbb{C}$, which has the dimension $2$ over the real numbers. So there is a vector $w \ne 0$ with $L(p + tw) = L(p)$ for all real $t$ and all $p$. For $\|p\| \le 1$ the function $t \mapsto \|p + tw\|$ is continuous, at most $1$ at $t = 0$, and larger than $1$ for large $t$. So it is $1$ for some $t$. Take $q = p + tw$.

(b) By (a) the image of the sphere is the image of the closed ball. Let $L(p)$ and $L(p')$ be two points of it, with $p$ and $p'$ in the ball, and let $0 \le s \le 1$. Then $(1 - s)L(p) + sL(p') = L((1 - s)p + sp')$, since the constant in $L$ is counted $(1 - s) + s = 1$ times. The point $(1 - s)p + sp'$ lies in the ball, because $\|(1 - s)p + sp'\| \le (1 - s) + s = 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The values $\langle Av, v \rangle$ of a complex matrix at complex unit vectors form a convex set that contains all eigenvalues.
- For size two it is the shadow of a sphere, whose points are the complex lines in $\mathbb{C}^2$: an ellipse with its interior, a segment or a point. For larger sizes one looks at two vectors at a time.
- For a normal matrix it is the smallest convex set that contains the eigenvalues. For other matrices it can be larger, but it need not be.
- If no value of $A$ has a positive real part, no solution of $x' = Ax$ ever grows in length. That the eigenvalues have negative real parts is not enough for this.
:::

## Problems

:::write ellipse proof | Half-axes and foci
Let $A = \begin{pmatrix} 1 & b \\ 0 & -1 \end{pmatrix}$ with a real $b > 0$.

(a) Show that its value at a unit vector is $z + \frac b2(x + iy)$ with the coordinates of the sphere.

(b) Show that the values fill an ellipse with its interior, with the half-axes $\sqrt{1 + \frac{b^2}4}$ and $\frac b2$.

(c) Where are the foci? What happens as $b$ tends to $0$?
+++ hint
(b) The real part is $z + \frac b2x$. This is $\sqrt{1 + \frac{b^2}4}$ times the coordinate of the point in a certain direction of space. Which one? Is it perpendicular to the direction of $y$? (c) The square of the distance of a focus from the centre is the difference of the squares of the half-axes.
+++
(a) Put $a = 1$, $d = -1$ and $c = 0$ into the formula: $\frac12(2z + bx + iby)$.

(b) Let $h = \sqrt{1 + \frac{b^2}4}$. The vector $\frac1h(\frac b2, 0, 1)$ has the length $1$. Let $t = \frac1h(z + \frac b2x)$ be the coordinate of $(x, y, z)$ in its direction. This direction is perpendicular to that of $y$. So if $(x, y, z)$ runs through the sphere, or through the ball, $(t, y)$ runs through the whole disc $t^2 + y^2 \le 1$. The value is the point with the real part $ht$ and the imaginary part $\frac b2y$. So the values fill the disc, stretched by $h$ in one direction and by $\frac b2$ in the other.

(c) The centre is $0$, and the longer half-axis lies on the real line. The difference of the squares is $1 + \frac{b^2}4 - \frac{b^2}4 = 1$. So the foci are $1$ and $-1$, *the two eigenvalues*, whatever $b$ is. As $b$ tends to $0$, the ellipse shrinks to the segment between them. For $b = 0$ the matrix is normal.
:::

:::write halves proof | Two Hermitian halves
Let $A$ be a complex matrix with $n \ge 1$ rows and columns, $A^*$ its conjugate transpose, and let $C = \frac12(A + A^*)$ and $D = \frac1{2i}(A - A^*)$. So $A = C + iD$.

(a) Show that $C$ and $D$ are Hermitian. What are the real and the imaginary part of $\langle Av, v \rangle$?

(b) Show that all values of $A$ at unit vectors are real only if $A$ is Hermitian.

(c) Show that the real part of every eigenvalue of $A$ lies between the smallest and the largest eigenvalue of $C$.

(d) Which numbers does this give for $\begin{pmatrix} -1 & 10 \\ 0 & -1 \end{pmatrix}$?
+++ hint
What do you know about the values of a Hermitian matrix at unit vectors? When are all of them $0$?
+++
(a) $C^* = \frac12(A^* + A) = C$, and $D^* = -\frac1{2i}(A^* - A) = D$. The values of a Hermitian matrix are real. So $\langle Av, v \rangle = \langle Cv, v \rangle + i\langle Dv, v \rangle$ has the real part $\langle Cv, v \rangle$ and the imaginary part $\langle Dv, v \rangle$.

(b) If all values of $A$ are real, $\langle Dv, v \rangle = 0$ for all unit vectors $v$. So all eigenvalues of $D$ are $0$. A Hermitian matrix has an orthonormal basis of eigenvectors, so $D = 0$ and $A = C$.

(c) Let $v$ be a unit eigenvector of $A$ for $\lambda$. Then $\operatorname{Re}\lambda = \operatorname{Re}\langle Av, v \rangle = \langle Cv, v \rangle$, and this is an average of the eigenvalues of $C$.

(d) $C = \begin{pmatrix} -1 & 5 \\ 5 & -1 \end{pmatrix}$ has the eigenvalues $4$ and $-6$. So the real parts lie between $-6$ and $4$. In fact the only eigenvalue is $-1$. *The $4$ is useful all the same: it is the largest real part of a value, and it says how fast a state can grow at first.*
:::
