---
id: dev.lin.wedge.maps.nine-minors
title: What does a matrix do to areas?
status: draft
commission: the reading "what-map-do-to-products" of the inquiry "grassmann" in docs/proposals/levels/designs/grassmann.yaml
mathematics: dev.lin.wedge.maps.nine-minors/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A matrix with three rows and three columns has nine *minors* with two rows. These are the determinants with two rows that one can cut out of it, one for each choice of two rows and two columns. Write them into a new matrix of the same size, in the order $12$, $13$, $23$. For example
$$\begin{aligned}A&=\begin{pmatrix}1&1&0\\0&1&1\\0&0&1\end{pmatrix}\\ \text{gives}\quad&\begin{pmatrix}1&1&1\\0&1&1\\0&0&1\end{pmatrix} .\end{aligned}$$
In the corner above on the right stands the determinant of the rows $1,2$ and the columns $2,3$, which is $1\cdot1-0\cdot1$.

:::pause
Square the second matrix. Then square $A$, and write down its nine minors. What do you see?
+++
$$\begin{aligned}\begin{pmatrix}1&1&1\\0&1&1\\0&0&1\end{pmatrix}^2&=\begin{pmatrix}1&2&3\\0&1&2\\0&0&1\end{pmatrix} ,\\ A^2&=\begin{pmatrix}1&2&1\\0&1&2\\0&0&1\end{pmatrix} .\end{aligned}$$
The minors of $A^2$ are the entries of the matrix above. For example the rows $1,2$ and the columns $2,3$ give $2\cdot2-1\cdot1=3$.
:::

:::write guess line
So the minors of a product come from the minors of the factors by the same multiplication of matrices. Is this always so, and why? If the new matrix belongs to a linear map, what could this map act on? Guess.
:::

::live lin-wedge/minors

## Send every factor

The matrix $A$ sends vectors to vectors. What does it do with [a product of two vectors](/read/dev.lin.wedge.two.three-shadows)? The only thing one can think of is
$$v\wedge w\;\longmapsto\;Av\wedge Aw .$$

:::pause
Is this well defined? The same product can come from many pairs. And is it linear on the whole space of products?
+++
The map $(v,w)\mapsto Av\wedge Aw$ is linear in each argument, and it is $0$ for $v=w$. So [it comes from exactly one linear map](/read/dev.lin.wedge.two.three-shadows) on the space of products. This answers both questions at once.
:::

We call it $\Lambda^2A$, and in the same way $\Lambda^kA$ for $k$ factors. Its matrix is easy to find. The vector $e_i\wedge e_j$ goes to the product of the columns $i$ and $j$ of $A$, and the coordinates of this product are the determinants with two rows. *So the matrix of $\Lambda^2A$ is the matrix of the minors.*

And now the opening needs no calculation. If first $B$ and then $A$ is applied, then $v\wedge w$ goes to $Bv\wedge Bw$ and then to $ABv\wedge ABw$. So
$$\Lambda^2(AB)=\Lambda^2A\cdot\Lambda^2B .$$

:::recall guess
It is always so. The nine minors are the matrix of a linear map, and it acts on the products of two vectors.
:::

:::atom lin.wedge.maps | What a matrix does to products
Let $f\colon V\to W$ be linear, with the matrix $A$. There is exactly one linear map $\Lambda^kf\colon\Lambda^kV\to\Lambda^kW$ with
$$v_1\wedge\dots\wedge v_k\;\longmapsto\;f(v_1)\wedge\dots\wedge f(v_k) .$$

- $\Lambda^k(g\circ f)=\Lambda^kg\circ\Lambda^kf$.
- The entry in the row $S$ and the column $T$ is the minor of $A$ with the rows in $S$ and the columns in $T$.
- If $f$ has the rank $r$, then $\Lambda^kf$ has the rank $\binom rk$.
- If $V=W$ has the dimension $n$, then $\Lambda^nf$ is the multiplication by $\det f$.
:::

:::pause
Let $A$ have $m$ rows and $n$ columns, and $B$ have $n$ rows and $m$ columns. What does the rule for $AB$ say for $k=m$?
+++
$\Lambda^m(AB)$ is a single number, $\det(AB)$. $\Lambda^mA$ is a row with one entry $\det A_S$ for each choice $S$ of $m$ columns, and $\Lambda^mB$ is a column with the entries $\det B_S$. So
$$\det(AB)=\sum_S\det A_S\,\det B_S .$$
This is [the formula of Cauchy and Binet](/read/dev.lin.det.clever.seventy-seven-years). It says that two maps are applied one after the other.
:::

:::write rank proof | How the rank is seen
Prove the claim on the rank. Conclude that the rank of $A$ is the largest $k$ for which some minor with $k$ rows is not $0$.
+++ hint
Choose a basis of $V$ that contains a basis of the kernel.
+++
Let $e_{r+1},\dots,e_n$ be a basis of the kernel, and extend it by $e_1,\dots,e_r$ to a basis of $V$. Then $f(e_1),\dots,f(e_r)$ are independent. Extend them to a basis of $W$. A product of $k$ of the vectors $e_i$ goes to $0$ if one of them lies in the kernel. The products $e_{i_1}\wedge\dots\wedge e_{i_k}$ with $1\le i_1<\dots<i_k\le r$ go to different elements of the basis of $\Lambda^kW$. There are $\binom rk$ of them.

So $\Lambda^kf\ne0$ exactly if $k\le r$. And a matrix is $0$ exactly if all its entries are $0$, which are the minors with $k$ rows. [We knew this](/read/dev.lin.rank.minors.root-in-the-answer), and now it is one case of a count.
:::

::drills act

## Each plane has its own factor

In the plane there is only one plane, and a real matrix multiplies [all areas by the same factor](/read/dev.lin.det.maps.same-factor): areas with a sign by its determinant, and ordinary areas by the absolute value of it. In space there are many planes.

:::pause
Let $A$ stretch the three axes by $3$, $2$ and $1$. By which factor are areas multiplied in the plane of the first two axes? In the two other coordinate planes? In the plane of $(1,0,0)$ and $(0,1,1)$?
+++
$e_1\wedge e_2$ goes to $6\,e_1\wedge e_2$, so the factor is $6$. For the others it is $3$ and $2$.

$e_1\wedge(e_2+e_3)=e_1\wedge e_2+e_1\wedge e_3$ goes to $6\,e_1\wedge e_2+3\,e_1\wedge e_3$. The area was $\sqrt2$, and now it is $\sqrt{45}$. So the factor is $\sqrt{45/2}$, about $4.74$. And [this plane does not stay where it is][^planes].
:::

[^planes]: ![planes]
  The unit square over the first two axes, and a sheet over the vectors $(1,0,0)$ and $(0,1,1)$, before and after the stretching.

The coordinate planes are kept by this $A$. In general, a plane with the product $\omega=v\wedge w$ is kept exactly if $\Lambda^2A\,\omega$ is a multiple of $\omega$, at least if $A$ is invertible, for [a product determines its plane](/read/dev.lin.wedge.two.three-shadows). The product depends on the pair that one takes from the plane, but only by a factor. *So a kept plane is a line of eigenvectors that are products.*

:::pause no
"Let $K$ be a field. If $\omega\ne0$ in $\Lambda^2K^4$ is an eigenvector of $\Lambda^2A$, then it belongs to a plane that $A$ keeps." Is this right?
+++
No. It must be a product. Let $A$ be the identity. Then *every* $\omega\ne0$ is an eigenvector. And in four dimensions [there are $\omega$ that are no product](/atom/lin.wedge.false-sum) of two vectors. The next page is about them.
:::

::drills planes

## Stay or move

Now look at the numbers that do not change if one changes the basis. The trace is one, the determinant is another one. Between them lie the traces of the $\Lambda^kA$.

:::pause
Calculate $\det(1+tA)$ for a matrix with two rows. The first $1$ is the identity matrix. Where do you see the trace and the determinant? What do you expect for three rows?
+++
$(1+ta)(1+td)-t^2bc=1+t\,(a+d)+t^2\,(ad-bc)$.

For three rows one gets $1+t\operatorname{tr}A+t^2(\dots)+t^3\det A$. For the middle one may guess a sum of minors with two rows.
:::

Do not multiply out a determinant. Apply $1+tA$ to the product of the whole basis. The result is $\det(1+tA)$ times this product:
$$\begin{aligned}&(e_1+tAe_1)\wedge(e_2+tAe_2)\\ &\quad\wedge\dots\wedge(e_n+tAe_n) .\end{aligned}$$

*Every vector of the basis either stays or is moved.* If exactly the vectors with the numbers in $S$ are moved, the factor is $t^{|S|}$.

:::write stay-or-move proof | The terms with two moved vectors
Take $n=3$. Find the term in which $e_1$ and $e_2$ are moved and $e_3$ stays. Then say what the term for a set $S$ is.
+++ hint
What does a part of $Ae_1$ in the direction $e_3$ contribute?
+++
The term is $t^2\,Ae_1\wedge Ae_2\wedge e_3$. A part of $Ae_1$ or $Ae_2$ in the direction $e_3$ contributes nothing, because $e_3$ is there already. So only the entries in the rows $1,2$ count, and the term is $t^2(a_{11}a_{22}-a_{12}a_{21})\,e_1\wedge e_2\wedge e_3$.

In general, if the vectors in $S$ are moved, only the rows in $S$ count, for the other directions are taken. This leaves $t^{|S|}\det A_{S,S}$, where $A_{S,S}$ has the rows *and* the columns in $S$.
:::

:::atom lin.wedge.characteristic | The numbers between trace and determinant
Let $A$ be a square matrix with $n$ rows. Then
$$\det(1+tA)=\sum_{k=0}^n\operatorname{tr}(\Lambda^kA)\;t^k ,$$
and $\operatorname{tr}(\Lambda^kA)$ is the sum of the minors $\det A_{S,S}$ over all sets $S$ of $k$ numbers.

If the characteristic polynomial of $A$ has the roots $\lambda_1,\dots,\lambda_n$, with multiplicities, then that of $\Lambda^kA$ has the roots $\prod_{i\in S}\lambda_i$, one for each $S$.
:::

So one has $\det(x-A)=\sum_k(-1)^k\operatorname{tr}(\Lambda^kA)\,x^{n-k}$. Up to signs, the traces $\operatorname{tr}(\Lambda^kA)$ are [the coefficients of the characteristic polynomial](/atom/lin.invariant.roots) of $A$. With the roots $\lambda_i$, the trace is the *sum* of the products $\prod_{i\in S}\lambda_i$ over all $S$ with $k$ numbers. So all coefficients have a meaning now. For a real matrix take a unit cube of dimension $k$ in each coordinate plane of dimension $k$, apply $A$, and project the image back onto the same plane. *$\operatorname{tr}(\Lambda^kA)$ adds up these volumes, each with a sign.* The sign is negative if the orientation is reversed. What goes over into other planes does not count.

Why are the roots of $\Lambda^kA$ the products? Enlarge the field, if necessary, such that it contains all $\lambda_i$. Then there is a basis in which $A$ is triangular. Look at $k=2$. If $Ae_j=\lambda_je_j$ plus earlier basis vectors, then $e_i\wedge e_j$ with $i<j$ goes to $\lambda_i\lambda_j\,e_i\wedge e_j$ plus terms in which at least one of the two numbers has become smaller and none larger. If the two numbers have become equal, the term is $0$. Otherwise its sum of the two numbers is smaller than $i+j$. So $\Lambda^2A$ is triangular too, if the pairs are ordered by $i+j$, and the products stand on the diagonal. For larger $k$ it is the same, with the sum of the $k$ numbers.

:::pause
A rotation of space through the angle $\alpha$ has the eigenvalues $1$, $e^{i\alpha}$ and $e^{-i\alpha}$. What are the eigenvalues on the products of two vectors? What does this have to do with the cross product?
+++
$e^{i\alpha}$, $e^{-i\alpha}$ and $e^{i\alpha}e^{-i\alpha}=1$. They are the same three numbers. This must be so, since for a rotation $v\times w$ [goes along with its plane](/read/dev.lin.wedge.two.three-shadows).
:::

::drills characteristic

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A matrix acts on the products of $k$ vectors, factor by factor. The entries of this action are its minors with $k$ rows.
- That the minors of $AB$ come from those of $A$ and $B$ only says that two maps are applied one after the other.
- On products of $k$ vectors the rank is $\binom rk$. If the field contains all roots $\lambda_1,\dots,\lambda_n$ of the characteristic polynomial of a square matrix, listed with multiplicities, then the eigenvalues are the products over any $k$ different places of this list.
- In $\det(1+tA)$ every vector of the basis stays or moves. This gives the sums of the minors on the diagonal.
- In space the factor for areas can change from plane to plane. On the products of $n$ vectors every matrix with $n$ rows and columns has one factor for everything, its determinant.
:::

## Problems

::problem x.lin.wedge.compound

:::write inverse proof | What the inverse does
Let $A$ be an invertible matrix with $n$ rows. Let $\sigma_k(A)$ be the sum of all minors $\det A_{S,S}$ with $k$ rows, for $1\le k\le n$, and $\sigma_0(A)=1$.

1. Show that $\sigma_{n-k}(A)=\det A\cdot\sigma_k(A^{-1})$ for $0\le k\le n$.
2. Let $n=3$ and $\det A=1$, and let $A$ have the same trace as $A^{-1}$. Show that $1$ is an eigenvalue of $A$.
3. Conclude that every rotation of space, that is, every real matrix with $A^{\mathsf T}A=1$ and $\det A=1$ with three rows, has an axis.
+++ hint
$1+tA=tA\,(1+t^{-1}A^{-1})$.
+++
1. Take determinants: $\det(1+tA)=t^n\det A\cdot\det(1+t^{-1}A^{-1})$. The coefficient of $t^{n-k}$ on the left is $\sigma_{n-k}(A)$. On the right it is $\det A$ times the coefficient of $(t^{-1})^k$, which is $\sigma_k(A^{-1})$.

2. $\det(x-A)=x^3-\sigma_1x^2+\sigma_2x-1$, and $\sigma_2(A)=\sigma_1(A^{-1})=\sigma_1(A)$. At $x=1$ this is $1-\sigma_1+\sigma_1-1=0$.

3. $A^{-1}=A^{\mathsf T}$ has the same trace as $A$. So there is a vector $v\ne0$ with $Av=v$. Its line stays point by point where it is.
:::
