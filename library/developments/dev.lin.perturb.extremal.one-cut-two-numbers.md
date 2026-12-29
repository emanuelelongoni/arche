---
id: dev.lin.perturb.extremal.one-cut-two-numbers
title: How does an extremal principle find an eigenvalue?
status: draft
commission: the reading "how-extremal-principle-find-eigenvalue" of the inquiry "perturb" in docs/proposals/levels (issue 1651)
checks: dev.lin.perturb.extremal.one-cut-two-numbers/checks/
mathematics: dev.lin.perturb.extremal.one-cut-two-numbers/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

An ellipsoid has the half-axes $3$, $2$ and $1$. Cut it with a knife through its centre. The cut is an ellipse, and it has two half-axes of its own, a longer one and a shorter one, or two that are equal.

Of course both lie between $1$ and $3$. You may hold the knife as you like. Can you make the longer half-axis smaller than $2$?

:::write guess line | Write your guess
How long and how short can the two half-axes of a cut through the centre be? Is there a cut that is a circle?
:::

## Two planes share a line

Give the ellipsoid coordinates along its axes, so that it is the surface

$$\frac{x^2}9 + \frac{y^2}4 + z^2 = 1 .$$

One cut is easy to know completely: the plane $z = 0$ of the two longer axes. There the ellipse has the half-axes $3$ and $2$, and [every point of it][^long] has at least the distance $2$ from the centre.

[^long]: ![share]
  The ellipse of the two longer axes, seen from above. No point of it lies inside the circle with the radius $2$. The knife leaves this plane along a line, and this line meets the ellipse.

Now hold the knife in any other plane $E$ through the centre.

:::pause
What have $E$ and the plane $z = 0$ in common? What does this say about the longer half-axis of the cut?
+++
Two planes through one point of space share a line. On this line lies a point of the ellipsoid that has at least the distance $2$ from the centre, and it is a point of the cut. So the longer half-axis of the cut is at least $2$.
:::

The same trick works from below. In the plane $x = 0$ of the two shorter axes no point of the ellipsoid is further away than $2$. The knife shares a line with this plane too. So the shorter half-axis of the cut is *at most* $2$. *The middle axis stands between the two numbers of every cut, although the knife knows nothing about it.*

::live lin-perturb/knife

And the circle? Its two half-axes are equal. So the only possible radius is $2$.

:::pause
Subtract $\frac14(x^2 + y^2 + z^2) = 1$, the sphere with the radius $2$, from the equation of the ellipsoid. In which planes through the centre are the two surfaces the same?
+++
What remains is $-\frac5{36}x^2 + \frac34z^2 = 0$, that is, $27z^2 = 5x^2$. This is a product:

$$\bigl(\sqrt{27}\,z - \sqrt5\,x\bigr)\bigl(\sqrt{27}\,z + \sqrt5\,x\bigr) = 0 .$$

It is $0$ in two planes, and both contain the middle axis. With any half-axes $a > b > c$ the same subtraction, for the radius $b$, leaves

$$\Bigl(\frac1{a^2} - \frac1{b^2}\Bigr)x^2 + \Bigl(\frac1{c^2} - \frac1{b^2}\Bigr)z^2 = 0 .$$

The first bracket is negative and the second is positive. So there are again two planes. *If the three axes of an ellipsoid are different, exactly two of its cuts through the centre are circles.*
:::

:::recall guess
This was your guess about the cuts:
:::

The bounds have a converse. If one number lies between $2$ and $3$ and another between $1$ and $2$, then some cut has these two half-axes. The last problem shows it, for every ellipsoid with three different axes.

::drills cuts

## The same count for every operator

What we have used is a count of dimensions, and it works in every dimension. Let $T$ be a self-adjoint operator on an inner product space $V$ of dimension $n$, with the eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$ and [an orthonormal basis of eigenvectors][^basis] $e_1, \dots, e_n$. For a unit vector $u = \sum c_ie_i$

$$\langle Tu, u \rangle = \sum_i \lambda_i|c_i|^2, \qquad \sum_i |c_i|^2 = 1 .$$

*The value at a unit vector is an average of the eigenvalues.* The largest value is therefore $\lambda_1$, and it is reached at $e_1$. This is an extremal principle for the first eigenvalue: no eigenvector occurs in it, only a largest value.

[^basis]: Each eigenvalue is listed as often as this basis requires. See [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.symmetric.tilted-ellipse) Over the complex numbers the same is true.

And the second? One would like to say: the largest value on the unit vectors that are perpendicular to $e_1$. This is right. But to use it, one must have found $e_1$ first. The ellipsoid shows a better way. [Do not fix the plane, but let it be chosen.][^turned]

[^turned]: The ellipsoid is the surface $\langle Tx, x \rangle = 1$. It belongs to the operator with the eigenvalues $1$, $\frac14$ and $\frac19$. In the direction of a unit vector $u$ its distance from the centre is $r$ with $r^{-2} = \langle Tu, u \rangle$. So a *long* half-axis belongs to a *small* eigenvalue.

In a subspace $U$ of dimension $k$ look at the *least* value of $\langle Tu, u \rangle$ on unit vectors. Somebody wants to make this least value as large as possible, and may choose $U$. How far do they get?

:::pause
Which subspace $U$ of dimension $k$ would you take, and which least value does it have? Why can no other one do better? Look at the span $W$ of $e_k, e_{k + 1}, \dots, e_n$.
+++
Take the span of $e_1, \dots, e_k$. The values there are averages of $\lambda_1, \dots, \lambda_k$, so the least one is $\lambda_k$, at $e_k$.

Let $U$ be any subspace of dimension $k$. The dimension of $W$ is $n - k + 1$, and $k + (n - k + 1) > n$. So [$U$ and $W$ share a unit vector][^meet] $u$. As a vector of $W$ it gives an average of $\lambda_k, \dots, \lambda_n$, and this is at most $\lambda_k$. So the least value on $U$ is at most $\lambda_k$.
:::

[^meet]: Two subspaces whose dimensions add up to more than $n$ have a vector other than $0$ in common. [How much must two subspaces share?](/read/dev.lin.dimension.meeting.forced-to-share)

:::atom lin.spectral.courant-fischer | The extremal principle of Courant and Fischer
Let $T$ be a self-adjoint operator on an inner product space $V$ of dimension $n$ over $\mathbb{R}$ or $\mathbb{C}$, with the eigenvalues $\lambda_1 \ge \dots \ge \lambda_n$, each listed as often as an orthonormal basis of eigenvectors requires. For $1 \le k \le n$

$$\lambda_k = \max_{\dim U = k}\ \min_{u \in U,\ \|u\| = 1} \langle Tu, u \rangle ,$$

where $U$ runs through the subspaces of dimension $k$.
:::

There is a second form, with the roles exchanged. It is the first one for $-T$, whose list of eigenvalues begins with $-\lambda_n$ and ends with $-\lambda_1$, so that $-\lambda_k$ has the number $n - k + 1$ in it:

$$\lambda_k = \min_{\dim W = n - k + 1}\ \max_{w \in W,\ \|w\| = 1} \langle Tw, w \rangle .$$

For the ellipsoid $n = 3$ and $k = 2$, and both forms speak of planes. The first one says that every plane has a value of at most $\frac14$, so a point at a distance of at least $2$. The second one says that every plane also has a value of at least $\frac14$, so a point at a distance of at most $2$.

## One good subspace is a proof

An eigenvector must be found exactly. For the principle, [anything will do][^bound]: *each subspace of dimension $k$ gives a number that $\lambda_k$ cannot fall below.*

[^bound]: ![bounds]
  Every subspace $U$ of dimension $k$ pushes from below, every $W$ of dimension $n - k + 1$ from above. At $\lambda_k$ they meet.

Somebody has a real symmetric matrix with ten rows. They show you only the corner on the upper left:

$$A = \begin{pmatrix} 5 & 1 & \cdots \\ 1 & 5 & \cdots \\ \vdots & \vdots & \ddots \end{pmatrix} .$$

:::pause
What can you say about the eigenvalues of $A$?
+++
On the unit vectors $(x, y, 0, \dots, 0)$ the value is $5x^2 + 2xy + 5y^2$. The corner has the eigenvalues $6$ and $4$, so these values lie between $4$ and $6$. The vectors form a plane $U$, together with their multiples. So $\lambda_2 \ge 4$. One vector in it has the value $6$, so $\lambda_1 \ge 6$. Take the same plane as $W$ in the second form: $\lambda_9 \le 6$. And one vector has the value $4$, so $\lambda_{10} \le 4$. *All other entries may be what they like.*
:::

::drills subspaces

## Take one row away

Now we see less than the whole matrix, but almost all of it. Let $A$ now be any real symmetric or complex Hermitian matrix with $n \ge 2$ rows. Remove one row, and the column with the same number. What becomes of the eigenvalues?

:::pause
Let $B$ be the smaller matrix. Where among the values $\langle Ax, x \rangle$ of $A$ does one find the values of $B$?
+++
At the vectors whose coordinate with the removed number is $0$. For them the entries of the removed row and column are multiplied by $0$. These vectors form a subspace $H$ of dimension $n - 1$. Leaving out the zero changes neither the value nor the length.
:::

So $B$ is $A$, cut by a hyperplane: the ellipsoid and the knife once more. Let $\mu_1 \ge \dots \ge \mu_{n - 1}$ be the eigenvalues of $B$. By the principle, $\mu_k$ is the largest of the least values on the subspaces of $H$ of dimension $k$, and $\lambda_k$ is the largest of the least values on *all* subspaces of dimension $k$. *Whoever may choose from fewer does not get more.* So $\mu_k \le \lambda_k$.

The second form gives the other side. There $\mu_k$ is the smallest of the largest values on the subspaces of $H$ of dimension $(n - 1) - k + 1 = n - k$. And $\lambda_{k + 1}$ is the smallest of the largest values on all subspaces of dimension $n - k$. So $\mu_k \ge \lambda_{k + 1}$.

:::atom lin.spectral.interlacing | Eigenvalues of a part lie between those of the whole
Let $A$ be a real symmetric or complex Hermitian matrix of size $n \ge 2$, and let $B$ be obtained from $A$ by removing one row and the column with the same number. Let $\lambda_1 \ge \dots \ge \lambda_n$ and $\mu_1 \ge \dots \ge \mu_{n - 1}$ be the eigenvalues of $A$ and $B$. Then

$$\lambda_1 \ge \mu_1 \ge \lambda_2 \ge \mu_2 \ge \dots \ge \mu_{n - 1} \ge \lambda_n .$$
:::

::live lin-perturb/take-away

If an eigenvalue of $A$ is there twice, the number between the two has no room, and it must be the same. More generally, *what is there $m$ times in the whole is there at least $m - 1$ times in the part*.

::drills rows

:::write principle proof | The principle, from memory
Let $T$ be self-adjoint on a space of dimension $n$, with an orthonormal basis $e_1, \dots, e_n$, where $Te_i = \lambda_ie_i$ and $\lambda_1 \ge \dots \ge \lambda_n$. Let $1 \le k \le n$. Prove:

(a) There is a subspace of dimension $k$ on whose unit vectors $\langle Tu, u \rangle \ge \lambda_k$.

(b) Every subspace of dimension $k$ contains a unit vector $u$ with $\langle Tu, u \rangle \le \lambda_k$.
+++ hint
What is $\langle Tu, u \rangle$ for $u = \sum c_ie_i$? For (b) you need a second subspace. How large must it be?
+++
For $u = \sum c_ie_i$ with $\|u\| = 1$ we have $\langle Tu, u \rangle = \sum \lambda_i|c_i|^2$ and $\sum |c_i|^2 = 1$.

(a) Take the span of $e_1, \dots, e_k$. For its unit vectors only $c_1, \dots, c_k$ can be other than $0$. So the value is an average of $\lambda_1, \dots, \lambda_k$, and it is at least $\lambda_k$.

(b) Let $U$ have the dimension $k$, and let $W$ be the span of $e_k, \dots, e_n$. Its dimension is $n - k + 1$. The sum of the dimensions is $n + 1$, so $U$ and $W$ share a vector other than $0$, and we may give it the length $1$. Its value is an average of $\lambda_k, \dots, \lambda_n$, and it is at most $\lambda_k$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For a self-adjoint operator on a space of finite dimension the value $\langle Tu, u \rangle$ at a unit vector is an average of the eigenvalues.
- $\lambda_k$ is the best least value that a subspace of dimension $k$ can have. In this sentence no eigenvector occurs.
- The reason is a count: a subspace of dimension $k$ and the span of $e_k, \dots, e_n$ share at least a line.
- One subspace of dimension $k$ proves a lower bound for $\lambda_k$. One of dimension $n - k + 1$ proves an upper bound.
- If one removes a row and the same column of a real symmetric or a Hermitian matrix, the new eigenvalues lie between the old ones.
:::

## Problems

:::write hold-one-bead proof | Hold one bead
Three equal beads sit at equal distances on a light string that is stretched between two walls. For small movements across the string, and in suitable units, the squares of the frequencies of its pure tones are the eigenvalues of

$$A = \begin{pmatrix} 2 & -1 & 0 \\ -1 & 2 & -1 \\ 0 & -1 & 2 \end{pmatrix} ,$$

and an eigenvector says how far each bead swings. To hold a bead still means to remove its row and its column.

(a) Find the eigenvalues. Try the vectors $(1, t, 1)$ and $(1, 0, -1)$.

(b) Find the new eigenvalues if the middle bead is held, and if an outer one is held. Compare the lists.

(c) Now take $n \ge 2$ beads and any real symmetric matrix whose eigenvalues are all positive. One bead is held. Can the lowest tone become lower? Can the highest become higher?

(d) Suppose that in some pure tone the held bead did not move anyway. Show that this tone remains.
+++ hint
(a) What must $t$ satisfy so that $A(1, t, 1)$ is a multiple of $(1, t, 1)$? (d) Write down what $Av = \lambda v$ says in the other rows.
+++
(a) $A(1, t, 1) = (2 - t, 2t - 2, 2 - t)$. This is $(2 - t)(1, t, 1)$ if $2t - 2 = 2t - t^2$, that is, $t^2 = 2$. And $A(1, 0, -1) = 2(1, 0, -1)$. So the eigenvalues are $2 + \sqrt2$, $2$ and $2 - \sqrt2$, about $3.41$, $2$ and $0.59$.

(b) Without the middle bead the matrix is $\begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}$, with $2$ and $2$. Without an outer one it is $\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$, with $3$ and $1$. Both times $3.41 \ge \mu_1 \ge 2 \ge \mu_2 \ge 0.59$.

(c) No, and no. The least new eigenvalue is $\mu_{n - 1} \ge \lambda_n$, and the largest is $\mu_1 \le \lambda_1$. *Whoever holds a bead can raise the lowest tone, but never make it lower.*

(d) Let $Av = \lambda v$ and let the coordinate of $v$ at the held bead be $0$. In every other row the removed column was multiplied by $0$. So the vector $v^\prime$ without this coordinate satisfies $Bv^\prime = \lambda v^\prime$. It is not $0$, because $v$ is not. In (b) this is the tone $(1, 0, -1)$ with the eigenvalue $2$ when the middle bead is held.
:::

:::write every-cut proof | Every cut that is allowed exists
Let $\lambda_1 > \lambda_2 > \dots > \lambda_n$ with $n \ge 2$ be the eigenvalues of a self-adjoint operator $T$, with orthonormal eigenvectors $e_1, \dots, e_n$. For a unit vector $w = \sum w_ie_i$ let $H$ be the space of the vectors perpendicular to $w$. The restriction of the values $\langle Tu, u \rangle$ to $H$ belongs to a self-adjoint operator $T_H$ on $H$. You may use that for all real $t$

$$\det(T_H - t) = \sum_i |w_i|^2 \prod_{j \ne i} (\lambda_j - t) .$$

Let $\lambda_1 \ge \mu_1 \ge \lambda_2 \ge \dots \ge \mu_{n - 1} \ge \lambda_n$ be given. Show that there is a $w$ for which $T_H$ has the eigenvalues $\mu_1, \dots, \mu_{n - 1}$. What does this say about the ellipsoid?
+++ hint
Both sides should be $\prod_j (\mu_j - t)$. Put $t = \lambda_i$. What must $|w_i|^2$ be? Is it at least $0$? And is the sum of all of them $1$?
+++
Let $p(t) = \prod_j (\mu_j - t)$. At $t = \lambda_i$ all terms of the sum but one are $0$. So we need

$$|w_i|^2 = \frac{\prod_j (\mu_j - \lambda_i)}{\prod_{j \ne i} (\lambda_j - \lambda_i)} .$$

The factors in the denominator are negative for $j > i$, and these are $n - i$. In the numerator $\mu_j \ge \lambda_i$ for $j < i$ and $\mu_j \le \lambda_i$ for the $n - i$ numbers $j \ge i$. So either the numerator is $0$, or it has the same sign as the denominator. So the number on the right is at least $0$, and we can let $w_i$ be its square root.

With these $w_i$ the polynomial $\sum_i w_i^2 \prod_{j \ne i} (\lambda_j - t)$ agrees with $p$ at the $n$ places $\lambda_1, \dots, \lambda_n$. Both have a degree of at most $n - 1$, so they are the same polynomial. Compare the coefficients of $t^{n - 1}$: they are $(-1)^{n - 1}\sum w_i^2$ and $(-1)^{n - 1}$. So $\sum w_i^2 = 1$, and $w$ is a unit vector. By the formula $\det(T_H - t) = p(t)$, and the eigenvalues are the $\mu_j$.

The ellipsoid with the half-axes $3$, $2$ and $1$ belongs to the eigenvalues $1$, $\frac14$ and $\frac19$, and a cut with the half-axes $\ell \ge s$ to $\mu_1 = s^{-2}$ and $\mu_2 = \ell^{-2}$. So whatever numbers $\ell$ from $2$ to $3$ and $s$ from $1$ to $2$ you wish for, some cut through the centre has exactly these half-axes.
:::
