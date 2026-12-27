---
id: dev.lin.spectral.orthogonal.two-turns
title: What does an orthogonal map look like?
status: draft
commission: the reading "what-orthogonal-map-look-like" of the inquiry "spectral" in docs/proposals/levels (issue 1297)
checks: dev.lin.spectral.orthogonal.two-turns/checks/
mathematics: dev.lin.spectral.orthogonal.two-turns/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Hold a ball. Give it a quarter turn about the vertical axis, and then a quarter turn about the axis that points towards you. Now do both once more, and once more again. After these six quarter turns every point of the ball is back where it was.

So the two quarter turns together act like *one third* of a full turn. A third of a turn about what? The axis is neither of the two, and it is not in the middle between them. And why should there be an axis at all?

:::write guess line | Look for the axis
Take a ball, an orange, or a cube, and do the two quarter turns. Is there a point on the surface that comes back to its place? Try to say where it is. Would you find one if the two turns had other angles, and other axes through the centre?
:::

## Nothing is stretched

A turn about an axis through the centre is a linear map $T$ of $\mathbb{R}^3$, and it keeps all lengths: $\|Tv\| = \|v\|$. Begin with this property, in any dimension. It says more than it seems to.

:::pause
Let $T$ be linear with $\|Tv\| = \|v\|$ for all $v$ of a real inner product space. Compare $\|T(v + w)\|^2$ with $\|v + w\|^2$. What follows for $\langle Tv, Tw \rangle$?
+++
$\|v\|^2 + 2\langle v, w \rangle + \|w\|^2$ and $\|Tv\|^2 + 2\langle Tv, Tw \rangle + \|Tw\|^2$ are equal, and so are the first terms and the last ones. So $\langle Tv, Tw \rangle = \langle v, w \rangle$. *Whoever keeps all lengths keeps all right angles too.*
:::

:::atom lin.spectral.isometry | Keeping lengths is keeping inner products
Let $T$ be an operator on an inner product space $V$ of finite dimension over $\mathbb{R}$ or $\mathbb{C}$. The following are equivalent.

(a) $\|Tv\| = \|v\|$ for all $v \in V$.

(b) $\langle Tv, Tw \rangle = \langle v, w \rangle$ for all $v, w \in V$.

(c) $T^*T = 1$.

(d) $T$ maps every orthonormal basis of $V$ to an orthonormal basis.

(e) $T$ maps some orthonormal basis of $V$ to an orthonormal basis.

If they hold, every eigenvalue of $T$ has the absolute value $1$, and so has $\det T$.
:::

Over $\mathbb{C}$ the pause gives equal real parts, and $iw$ in the place of $w$ gives the imaginary parts. From (b) to (c) one moves $T$ [to the other side][^adjoint]: $\langle v, T^*Tw \rangle = \langle Tv, Tw \rangle = \langle v, w \rangle$ for all $v$, so $T^*Tw = w$. Read backwards, this gives (b) from (c). By (b), $T$ maps orthonormal vectors to orthonormal vectors, which gives (d), and (e) follows from (d). And if (e) holds, then for $v = \sum x_ie_i$ both $\|v\|^2$ and $\|Tv\|^2$ are $\sum |x_i|^2$, which gives (a). For the last sentence: $\|v\| = \|Tv\| = |\lambda|\,\|v\|$ for an eigenvector $v$, and $|\det T|^2 = \det(T^*T) = 1$.

[^adjoint]: $T^*$ is the adjoint of $T$. In an orthonormal basis its matrix is the conjugate transpose. See [What is the adjoint of an operator?](/read/dev.lin.spectral.adjoint.tests-for-an-equation)

Over $\mathbb{R}$ such an operator is called [*orthogonal*][^unitary]. For a real matrix $A$ the condition is $A^{\mathsf T}A = I$: *the columns have length $1$, and any two of them are perpendicular.* The orthogonal $n$ by $n$ matrices form [a group][^group], $O(n)$. Those with the determinant $1$ form the smaller group $SO(n)$.

:::aloud
$O(n)$ | O of n, or: the orthogonal group of size n
$SO(n)$ | S O of n, or: the special orthogonal group of size n
:::

[^unitary]: Over $\mathbb{C}$ it is called unitary. A matrix whose columns are only perpendicular to each other is not called orthogonal.

[^group]: Products and inverses of such matrices are again such matrices. A map of $\mathbb{R}^n$ that keeps all distances need not be linear, since it may move the origin. But that is all: it is an orthogonal map followed by a translation. See [Which maps keep distances?](/read/dev.geo.motions.isometry.seven-trees)

In finite dimension an operator that keeps lengths is injective, and so it is invertible, with $T^{-1} = T^*$.

:::pause
On the infinite lists $(x_0, x_1, x_2, \dots)$ of real numbers with only finitely many entries other than $0$, with $\langle x, y \rangle = \sum x_iy_i$, find an operator that keeps all lengths and is not invertible.
+++
Push every entry one place to the right: $T(x_0, x_1, \dots) = (0, x_0, x_1, \dots)$. The sum of the squares stays the same. But no list whose first entry is not $0$ is reached.
:::

::drills columns

## Lines and planes

A quarter turn of the plane is orthogonal and has no real eigenvector. So one cannot always split $\mathbb{R}^n$ into lines that $T$ keeps, that is, maps into themselves. But a quarter turn keeps the whole plane. Is a plane always enough?

Let $T$ be orthogonal, on a real space of finite dimension. Here is a trick that finds a plane or a line. $T + T^{-1} = T + T^*$ is self-adjoint. So [it has an eigenvector][^symmetric], if the space is not $\{0\}$.

[^symmetric]: Self-adjoint means that the operator is its own adjoint. Every self-adjoint operator on a real space of finite dimension has an orthonormal basis of eigenvectors. See [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.symmetric.tilted-ellipse)

:::pause
Let $Tv + T^{-1}v = cv$ with $v \ne 0$. Show that $T$ keeps the space spanned by $v$ and $Tv$. What are $T + T^{-1}$ and $c$ for the turn of the plane by the angle $\theta$?
+++
Apply $T$ to the equation: $T(Tv) = cTv - v$. So $T$ sends both $v$ and $Tv$ to combinations of $v$ and $Tv$. For a turn by $\theta$ the inverse is the turn by $-\theta$. In the sum the sines cancel, and $T + T^{-1} = 2\cos\theta$. So $c = 2\cos\theta$, and every vector other than $0$ is an eigenvector.
:::

So there is a line or a plane $U$ that $T$ keeps. And then $T$ keeps $U^\perp$, the space of the vectors perpendicular to $U$: since $T$ is injective, it maps $U$ onto $U$. So each $u \in U$ is some $Tu'$ with $u' \in U$, and for $w \in U^\perp$ we get $\langle Tw, u \rangle = \langle Tw, Tu' \rangle = \langle w, u' \rangle = 0$. On $U^\perp$, which has a smaller dimension, $T$ keeps lengths too. So go on there, until nothing is left.

:::atom lin.spectral.orthogonal-form | What an orthogonal operator looks like
Let $V$ be an inner product space of finite dimension over $\mathbb{R}$, and let $T$ be an operator on $V$ with $T^*T = 1$. Then $V$ is the direct sum of subspaces that $T$ keeps and that are perpendicular to each other, each of one of these kinds:

(a) a line on which $T$ is $1$ or $-1$,

(b) a plane with an orthonormal basis in which $T$ has the matrix $\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$ for some real $\theta$.
:::

On a kept line $T$ multiplies by an eigenvalue, which is $1$ or $-1$. What happens inside a plane that $T$ keeps? Take the matrix of $T$ there in an orthonormal basis. Its first column is a unit vector $(a, b)$. The second is perpendicular to it and has length $1$, so there are only two choices.

:::pause
Which two? What does $T$ do with the plane in the second case?
+++
$(-b, a)$ and $(b, -a)$. In the first case $a = \cos\theta$ and $b = \sin\theta$ for some $\theta$, and $T$ is a turn. In the second case the matrix is $\begin{pmatrix} a & b \\ b & -a \end{pmatrix}$. It is symmetric, so there are perpendicular eigenvectors. The determinant is $-1$, so the eigenvalues are $1$ and $-1$. This is [a reflection][^mirrors], and the plane splits into two lines of the kind (a).
:::

[^mirrors]: A turn of the plane by $\theta$ is made of two reflections, in two lines with the angle $\frac\theta2$ between them. In dimension $n$ a reflection reverses one line and fixes every vector perpendicular to it. Every orthogonal map is made of at most $n$ reflections.

*There is nothing else: in finite dimension a real orthogonal map turns some planes, reverses some lines and fixes some lines, all perpendicular to each other.* [The complex numbers][^complex] tell the same story in one line.

[^complex]: On $\mathbb{C}^n$ a real orthogonal matrix has an orthonormal basis of eigenvectors. See [Which complex operators have an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.normal.row-and-column) The eigenvalues that are not real come in pairs $e^{i\theta}, e^{-i\theta}$, and each pair gives one plane of $\mathbb{R}^n$.

::drills pieces

Two mirrors of your own show how reflections make a turn.

::live lin-spectral/two-mirrors

## The axis

Now back to the ball. In dimension three there are not many possibilities: three lines, or a line and a plane. Let the determinant be $1$, as for every turn. If there is a plane with a turn, whose determinant is $1$, then on the line $T$ is $1$. If there are three lines, the number of the signs $-1$ is even, so it is $0$ or $2$, and on at least one line $T$ is $1$. In each case some line stays fixed, point by point.

There is a second way, without any splitting.

:::pause
Let $A$ be orthogonal, of size three, with $\det A = 1$. Compare $A^{\mathsf T}(A - I)$ with $(A - I)^{\mathsf T}$, and take determinants.
+++
$A^{\mathsf T}(A - I) = I - A^{\mathsf T} = -(A - I)^{\mathsf T}$. On the left the determinant is $\det(A - I)$, because $\det A^{\mathsf T} = 1$. On the right it is $(-1)^3\det(A - I)$. So $\det(A - I) = 0$, and there is a vector $u \ne 0$ with $Au = u$.
:::

The elements of $SO(3)$ are called rotations of space. The theorem justifies the name.

:::atom grp.linear.euler-rotation-theorem | Every rotation of space has an axis
Let $A \in SO(3)$.

(1) There is a unit vector $u \in \mathbb{R}^3$ with $Au = u$.

(2) Complete $u$ to an orthonormal basis $u, v, w$ such that the matrix with these columns has the determinant $1$. Then there is a real number $t$ with $Av = \cos t\,v + \sin t\,w$ and $Aw = -\sin t\,v + \cos t\,w$.

(3) The sum of the diagonal entries of $A$ is $1 + 2\cos t$.

(4) If $A \ne I$, the vectors that $A$ fixes form the line of $u$. It is called the *axis* of $A$.
:::

Part (1) was the pause. $A$ keeps the plane perpendicular to $u$ and has the determinant $1$ there, so it is a turn of this plane. If it is not the identity, it fixes only $0$ in the plane. This gives the rest.

Part (3) is a gift: [the trace][^trace] does not depend on the basis. So one reads the angle, from $0$ to $180$ degrees, from the matrix without knowing the axis. (The trace does not tell the direction of the turn.) [Euler found in 1775](https://scholarlycommons.pacific.edu/euler-works/478/) that there is an axis. Products of rotations are rotations. So however often one turns a ball about axes through its centre, a single turn would have done the same.

[^trace]: The trace is the sum of the diagonal entries. Matrices of the same operator in two bases have the same trace. See [What does an eigenvalue depend on?](/read/dev.lin.invariant.field.quarter-turn)

:::pause
The two quarter turns of the beginning are, for one choice of the directions, $(x, y, z) \mapsto (-y, x, z)$ and then $(x, y, z) \mapsto (x, -z, y)$. Find the matrix of the two together, its angle and its axis.
+++
$(x, y, z) \mapsto (-y, -z, x)$. The matrix has only $0$ on the diagonal, so $1 + 2\cos t = 0$, and the turn is by $120$ degrees in one direction or the other. The axis: $x = -y$, $y = -z$ and $z = x$ give the multiples of $(1, -1, 1)$. [This is a diagonal][^ball] of a cube with its centre at the origin and its faces perpendicular to the coordinate axes. *The turn passes the three edges at one corner of the cube round in a ring.*
:::

[^ball]: ![ball]
  The ball with the coordinate axes. The quarter turns are about $z$ and $x$. The dark line is the axis of the two together, and the two dots are the points that come back.

::proofs to-the-axis

::drills axis

Now choose two turns of your own.

::live lin-spectral/own-turns

:::write whole-proof proof | Pieces, and an axis
Let $V$ be a real inner product space of finite dimension, and $T$ an operator on $V$ with $T^*T = 1$. Prove without looking back:

(a) If $V \ne \{0\}$, then $T$ keeps a subspace $U$ of dimension $1$ or $2$.

(b) $T$ keeps $U^\perp$ too.

(c) If $\dim V = 3$ and $\det T = 1$, there is a vector $u \ne 0$ with $Tu = u$.

(You may use that a self-adjoint operator on a real space of finite dimension other than $\{0\}$ has an eigenvector.)
+++ hint
(a) $T + T^{-1}$ is self-adjoint. (c) Compare $T^*(T - 1)$ with $T - 1$.
+++
(a) $T$ is injective, and the dimension is finite, so $T^{-1} = T^*$. $T + T^*$ is self-adjoint, so there are $v \ne 0$ and a real $c$ with $Tv + T^{-1}v = cv$. Then $T(Tv) = cTv - v$. So $T$ keeps the span of $v$ and $Tv$, which has the dimension $1$ or $2$.

(b) $T$ is injective and maps $U$ into $U$, so $T(U) = U$. Let $w \in U^\perp$ and $u \in U$, and write $u = Tu'$ with $u' \in U$. Then $\langle Tw, u \rangle = \langle Tw, Tu' \rangle = \langle w, u' \rangle = 0$.

(c) $T^*(T - 1) = 1 - T^* = -(T - 1)^*$. An operator on a real space and its adjoint have the same determinant. So $\det(T - 1) = \det T^* \cdot \det(T - 1) = (-1)^3\det(T - 1)$. So $\det(T - 1) = 0$, and $T - 1$ is not injective.
:::

:::recall guess
This was your first idea about the ball:
:::

Two points of the surface come back: the two ends of the axis. In the coordinates above they lie in the directions $(1, -1, 1)$ and $(-1, 1, -1)$. With other angles and other axes there are two such points as well, or all points come back.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear map that keeps all lengths keeps all inner products. In finite dimension this says $T^*T = 1$, and in an orthonormal basis the columns of the matrix are orthonormal.
- In finite dimension a real orthogonal map is made of turns in planes and of lines with $1$ or $-1$, all perpendicular to each other. One finds the pieces with $T + T^{-1}$.
- In space an orthogonal map with the determinant $1$ is a turn about an axis. The axis consists of the solutions of $Au = u$, if $A \ne I$. If $A$ turns by the angle $t$, its trace is $1 + 2\cos t$.
:::

## Problems

:::write half-turns proof | Two half turns
For a unit vector $u$ of $\mathbb{R}^3$ let $H_u$ be the turn by $180$ degrees about the line of $u$. Let $P_u$ be the orthogonal projection onto this line.

(a) Show that $H_u = 2P_u - 1$.

(b) Let $u$ and $w$ be unit vectors that are not multiples of each other, and $\alpha$ the angle between them. Show that $H_wH_u$ is a turn about the line perpendicular to both. By which angle?

(c) Show that every rotation of space is made of two half turns.

(d) When do $H_u$ and $H_w$ commute? Find a group of four rotations in which each is its own inverse.
+++ hint
(b) What do $H_u$ and $H_w$ do with a vector that is perpendicular to both $u$ and $w$? And what do they do in the plane of $u$ and $w$?
+++
(a) Both sides fix $u$, and both send each vector perpendicular to $u$ to its negative. These vectors span $\mathbb{R}^3$.

(b) Let $n$ be perpendicular to $u$ and $w$. Then $H_un = -n$ and $H_wn = -n$, so $H_wH_un = n$. In the plane of $u$ and $w$ the two maps are the reflections in the lines of $u$ and of $w$. Together they make a turn, because the determinant is $1$. It sends $u$ first to $u$ and then to its mirror image in the line of $w$, which is at the angle $2\alpha$ from $u$. So $H_wH_u$ turns by $2\alpha$, in the direction from $u$ to $w$.

(c) Let the rotation turn by $t$ about the line of $n$, with $0 \le t < 360$ degrees. Take $u$ perpendicular to $n$, and let $w$ be the vector that one gets from $u$ by the turn by $\frac t2$ about $n$. By (b) $H_wH_u$ is the turn by $t$. (For $t = 0$ this means $w = u$: a half turn done twice is the identity.)

(d) $H_uH_w$ is the inverse of $H_wH_u$. So they commute exactly if the turn by $2\alpha$ is its own inverse, that is, if $4\alpha$ is a multiple of $360$ degrees. For $0 \le \alpha \le 180$ degrees this gives the same line or perpendicular ones. The half turns about the three coordinate axes and the identity form a group: the product of any two different half turns among them is the third. *Two mirrors make a turn, and so do two half turns.*
:::

:::write crystal proof | Which turns fit a crystal?
In a crystal the atoms repeat in three directions. Let $b_1, b_2, b_3$ be a basis of $\mathbb{R}^3$, and let $L$ be the set of all combinations of the three vectors with whole numbers, which may be negative. Let $A \in SO(3)$ map $L$ into itself.

(a) Show that the trace of $A$ is a whole number.

(b) By which angles can $A$ turn?

(c) Show that $A^k = I$ for one of the numbers $k = 1, 2, 3, 4, 6$. Give an example in which $4$ is the smallest such $k$, and one in which it is $6$.

(d) A pentagon returns to itself after a fifth of a turn. Can a crystal do the same?
+++ hint
(a) Which matrix has $A$ in the basis $b_1, b_2, b_3$?
+++
(a) $Ab_j$ lies in $L$, so it is a combination of $b_1, b_2, b_3$ with whole numbers. These are the entries of the matrix of $A$ in this basis. So its trace is a whole number, and the trace does not depend on the basis.

(b) $1 + 2\cos t$ is a whole number between $-1$ and $3$. So $2\cos t$ is one of $-2, -1, 0, 1, 2$, and $t$ is $180$, $120$, $90$, $60$ or $0$ degrees, in one direction or the other.

(c) The turns by $0$, $180$, $120$, $90$ and $60$ degrees give $I$ after $1$, $2$, $3$, $4$ and $6$ times. For $k = 4$ take the quarter turn about the third axis, and for $L$ all vectors with whole entries. For $k = 6$ take $b_1$ and $b_2$ of the same length with an angle of $60$ degrees between them, and $b_3$ perpendicular to both. The turn by $60$ degrees about $b_3$, in the direction from $b_1$ to $b_2$, sends $b_1$ to $b_2$ and $b_2$ to $b_2 - b_1$. The squares of these two examples turn by $180$ and $120$ degrees. So all five angles occur.

(d) No. Let $L$ consist of all the shifts that bring the crystal back to itself. The atoms do not come arbitrarily close to each other, and so $L$ is again the set of all combinations of three vectors with whole numbers. (We use this without proof.) A turn that brings the crystal back maps such shifts to such shifts, so it maps $L$ into itself. But for $72$ degrees $2\cos t$ is about $0.62$, which is not a whole number. In 1982 [Dan Shechtman](https://doi.org/10.1103/PhysRevLett.53.1951) sent electrons through an alloy of aluminium and manganese, and saw a pattern with this forbidden symmetry. The atoms were in order, but in an order that does not repeat. *One whole number, the trace, decides which turns are possible.*
:::

::problem x.lin.spectral.cayley
