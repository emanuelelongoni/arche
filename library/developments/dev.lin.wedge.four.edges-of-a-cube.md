---
id: dev.lin.wedge.four.edges-of-a-cube
title: How many lines meet four lines?
status: draft
commission: the reading "how-many-lines-meet-four" of the inquiry "grassmann" in docs/proposals/levels/designs/grassmann.yaml
mathematics: dev.lin.wedge.four.edges-of-a-cube/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take a cube with the corners $(x,y,z)$, where each coordinate is $0$ or $1$. [Three of its edges][^edges] do not meet, and no two are parallel:

- $L_1$: $y=0$, $z=1$.
- $L_2$: $z=0$, $x=1$.
- $L_3$: $x=0$, $y=1$.

Make them endless in both directions.

[^edges]: ![edges]
  Three edges of a cube, and one line that meets all three. The edges do not meet each other. Where two of them cross in the picture, one runs behind the other.

:::write guess line
How many lines meet all three? Now choose a fourth line, for example the diagonal $x=y=z$. How many lines meet all four? Guess.
:::

## One line for each point

Start at a point $(a,0,1)$ of $L_1$. A line through this point and through $(1,b,0)$ on $L_2$ shall also hit $L_3$ in a point $(0,1,c)$.

:::pause
Why is there exactly one such line, for almost every $a$? Do not calculate. Think of the plane through the point and $L_2$.
+++
All lines through the point $P$ that meet $L_2$ lie in the plane through $P$ and $L_2$. The line $L_3$ meets this plane in exactly one point $Q$, if it is not parallel to it. So the only possible line is $PQ$, and it meets $L_2$ if it is not parallel to it, for both lie in the plane.

For $a=1$ the line $L_3$ is parallel to the plane, and for $a=0$ the line $PQ$ is parallel to $L_2$. These are the only exceptions. If one [adds the points at infinity](/read/dev.lin.wedge.sums.two-ropes), so that parallel lines and planes meet too, there is no exception at all, because $L_3$ cannot lie in the plane: then it would meet $L_2$.
:::

So the lines that meet all three are as many as the points of $L_1$. Move the point, and look at the whole family.

::live lin-wedge/cube

The lines sweep out a surface, [a hyperboloid][^surface], as an equation will show later. A fourth line can meet this surface in two points, in one point or in none, or lie on it. Over the complex numbers, with the points at infinity, there are in general exactly two points. This already looks like the answer. But we want to understand it from the inside.

[^surface]: ![surface]
  The lines that meet the three edges. They fill a surface of degree two, and the three edges lie on it too.

::drills family

## Two axes

Write each point $(x,y,z)$ as the vector $(1,x,y,z)$ in $K^4$, or as any multiple of it other than $0$. Then [a line in space becomes a plane](/read/dev.lin.wedge.sums.two-ropes), a subspace of dimension $2$. For example $L_1$, with the points $(x,0,1)$, becomes the span of $(1,0,0,1)$ and $(0,1,0,0)$. We use the same letter for the line and for the subspace. Two lines without a common point are two planes $L_1$ and $L_2$ with $L_1\cap L_2=0$. So
$$K^4=L_1\oplus L_2 .$$
*Two skew lines are a system of coordinates.* Each vector of $K^4$ is a pair $(x,y)$ with $x\in L_1$ and $y\in L_2$.

:::pause
Let $L_3$ be a plane that has only $0$ in common with $L_1$ and with $L_2$. What does it look like in these coordinates? Think of a line in the usual plane that is none of the axes.
+++
It is the graph of a bijective linear map from $L_1$ to $L_2$. For $x\in L_1$ there is exactly one $y$ with $(x,y)\in L_3$: the projection of $L_3$ to $L_1$ has the kernel $L_3\cap L_2=0$, so it is bijective, and in the same way the one to $L_2$.
:::

This map identifies $L_1$ with $L_2$. Let us call both of them $K^2$. Then
$$\begin{aligned}L_1&=\{(v,0)\} ,\quad L_2=\{(0,v)\} ,\\ L_3&=\{(v,v)\} .\end{aligned}$$
*Any three lines of which no two meet look like this.* There is only one configuration of three lines, up to a change of the basis. The cube was no special case.

:::write transversals proof | The lines that meet three
Let $P$ be a plane in $K^4$ that has a vector different from $0$ in common with each of $L_1$, $L_2$, $L_3$. Show that there is a line $\ell$ through $0$ in $K^2$ with $P=\{(x,y):x,y\in\ell\}$.
+++ hint
$P$ contains $(a,0)$, $(0,b)$ and $(c,c)$. How are $a$, $b$ and $c$ related?
+++
$(a,0)$ and $(0,b)$ are independent, so they span $P$. So $(c,c)=s(a,0)+t(0,b)$, which means $c=sa$ and $c=tb$. So $a$, $b$ and $c$ lie on one line $\ell$ of $K^2$. And $P$ consists of all $(x,y)$ with $x,y\in\ell$. Conversely each such $P_\ell$ meets all three.
:::

So the lines that meet all three are numbered by the lines $\ell$ through $0$ in $K^2$. [This is again a projective line](/read/dev.grp.linear.lines.fourth-line), as many as the points of $L_1$.

:::pause
Which vectors $(x,y)$ lie on one of these $P_\ell$? Find an equation.
+++
$x$ and $y$ must lie on one line of $K^2$. So $x_1y_2-x_2y_1=0$. *This is the surface*, and it has the degree two. If $(x,y)\ne0$ satisfies the equation, there is only one line $\ell$ that contains $x$ and $y$. So through each point of the surface there runs exactly one line of the family.
:::

::drills axes

## The fourth line is a matrix

Let $L_4$ meet neither $L_1$ nor $L_2$. Then it is a graph too,
$$L_4=\{(v,Mv)\} ,$$
with an invertible matrix $M$ with two rows. When does $P_\ell$ meet it? There must be a $v\ne0$ with $v\in\ell$ and $Mv\in\ell$. This says that $v$ is an eigenvector of $M$.

:::atom lin.wedge.four-lines | Lines that meet four lines
Let $L_1,L_2,L_3$ be three lines in the projective space over a field $K$, no two of them with a common point, and let $L_4$ be a line that meets neither $L_1$ nor $L_2$. In coordinates in which $L_1,L_2$ are the axes and $L_3$ is the graph of the identity, $L_4$ is the graph of an invertible matrix $M$ with two rows. The lines that meet all four belong to the lines through $0$ in $K^2$ that $M$ keeps.

So there are $0$, $1$ or $2$ of them, or $M$ is a multiple of the identity, and then all lines that meet the first three also meet the fourth.
:::

*A question about lines in space has become a question about eigenvectors.* All cases that we know for matrices occur:

- Two different eigenvalues in $K$: two lines.
- One eigenvalue, but $M$ is not a multiple of the identity: one line.
- No eigenvalue in $K$: no line. This can happen for real numbers, but not for complex ones.

:::pause no
"Over the real numbers two lines meet any four lines of which no two meet." Is this right?
+++
No. Take for $M$ [a quarter turn of the plane](/atom/lin.wedge.false-two). It has no real eigenvector.
:::

Now the diagonal of the cube. One can find $M$ from the coordinates. But the surface is quicker. Write the points with four coordinates $(w,x,y,z)$, where $w=1$ for the usual points and $w=0$ at infinity. Then $L_1$ is $y=0$, $z=w$, and $L_2$ is $z=0$, $x=w$, and $L_3$ is $x=0$, $y=w$. Take the two pairs
$$(z,\;x+z-w)\quad\text{and}\quad(y+z-w,\;z-w)$$
as new coordinates. From them one gets back $z$, then $w$, $x$ and $y$. The second pair is $0$ on $L_1$, the first one is $0$ on $L_2$, and on $L_3$ the two are equal. So these are the good coordinates, and the surface is where the two pairs are dependent. Multiplied out, this is
$$xy+yz+zx-w(x+y+z)+w^2=0 .$$
For $w=1$ it is
$$xy+yz+zx-x-y-z+1=0 .$$
So a point lies on a line of the family exactly if it satisfies this equation. The lines for $a=1$, with $x=1$ and $y=0$, and for the point at infinity of $L_1$, with $y=1$ and $z=0$, belong to it too.

Which surface is it? Move the origin to the centre of the cube, with $X=x-\frac12$, $Y=y-\frac12$, $Z=z-\frac12$. Then the equation is $XY+YZ+ZX+\frac14=0$. Now turn the axes, so that $s=\frac{X+Y+Z}{\sqrt3}$ is measured along the diagonal and $u,v$ perpendicular to it. As $2(XY+YZ+ZX)=(X+Y+Z)^2-(X^2+Y^2+Z^2)=3s^2-(u^2+v^2+s^2)$, one gets
$$u^2+v^2-2s^2=\tfrac12 .$$
Over the real numbers this is a hyperboloid of one sheet.

:::pause
Check that the three edges lie on this surface. Then put in the points $(t,t,t)$ of the diagonal.
+++
For $y=0$, $z=1$ the left side is $x-x-1+1=0$. The two others go in the same way, since the equation does not change if $x,y,z$ are permuted.

On the diagonal one gets $3t^2-3t+1=0$. The discriminant is $9-12<0$. There is no real solution. The point at infinity of the diagonal is $(0,1,1,1)$, and there the left side is $3$. And each line that meets the three edges and the diagonal would meet the diagonal in a point of the surface.
:::

:::recall guess
Infinitely many lines meet the three edges, one through each point of an edge, if one counts the point at infinity. And *no* real line meets the diagonal as well. One can also see a reason for it. There are at most two such lines, because the equation has degree two. A third of a turn about the diagonal permutes the three edges, so it carries such a line to such a line. Among at most two lines a turn that gives the identity after three times cannot move any. But a third of a turn keeps no line except its axis and the line at infinity in the planes perpendicular to it, and neither meets the edges.

Why are there no others? A real direction that is kept can only be that of the axis, since the plane perpendicular to it is turned by $120^\circ$. So a line that is kept is parallel to the axis, and it meets the perpendicular plane through the origin in a point that does not move. Only the origin does not move, so the line is the axis. A line at infinity stands for a family of parallel planes. If it is kept, the direction perpendicular to these planes is kept, and this is the direction of the axis.
:::

Over the complex numbers there are two such lines. The equation $3t^2-3t+1=0$ has two different solutions, through each of the two points runs one line of the family, and they are different, for a line with both points would be the diagonal, which does not lie on the surface. The number of solutions of an equation of degree two over the complex numbers is what the words "two lines meet four lines" speak about.

::drills matrix

## Four conditions

There is another way to the number two. It needs no good coordinates, and it uses that [lines are points](/read/dev.lin.wedge.sums.two-ropes). Each line has six numbers $p_{ij}$ with
$$p_{12}p_{34}-p_{13}p_{24}+p_{14}p_{23}=0 .$$
This relation says that the six numbers belong to a line at all. Conversely, six numbers that satisfy it and are not all $0$ belong to exactly one line. And two lines meet exactly if the product $p\wedge q$ is $0$. For a given line $q$ this is *one linear equation* for the $p_{ij}$.

:::write four-conditions proof | Six minus four
Let $L_1,\dots,L_4$ be four lines over the complex numbers such that their four linear equations are independent. Show that there are one or two lines that meet all of them, or infinitely many.
+++
The four equations leave a subspace $U$ of dimension $6-4=2$ in $K^6$. Let $p,q$ be a basis of $U$. For $sp+tq$ the relation of degree two becomes $\alpha s^2+\beta st+\gamma t^2=0$. Over the complex numbers it has one or two solutions up to a common factor of $s$ and $t$, if $\alpha,\beta,\gamma$ are not all $0$. If they are all $0$, every element of $U$ other than $0$ belongs to a line, and up to factors there are infinitely many.
:::

One can say from the four lines what happens. Let $\omega_1,\dots,\omega_4\in\Lambda^2K^4$ be their products. For two products $p=a\wedge b$ and $q=c\wedge d$ let $\langle p,q\rangle$ be the determinant with the rows $a,b,c,d$. It is $0$ exactly if the two lines meet. In coordinates it is linear in $p$ and in $q$, so it is defined for all elements of $\Lambda^2K^4$. Write the sixteen numbers $G_{ij}=\langle\omega_i,\omega_j\rangle$ into a symmetric matrix $G$.

:::atom geo.classical-varieties.four-lines | Four general lines
Let $K$ be the field of complex numbers. If $\det G\ne0$, then exactly two lines meet $L_1,\dots,L_4$. If $\det G=0$, then exactly one line or infinitely many lines meet them.
:::

The reason, in short: if $\det G\ne0$, the four products $\omega_i$ are independent, and $\langle\cdot,\cdot\rangle$ is nondegenerate on the subspace that they span. It is nondegenerate on all of $\Lambda^2K^4$ too. So it is also nondegenerate on the space $U$ of everything perpendicular to the $\omega_i$, which has the dimension $2$. So $\alpha s^2+\beta st+\gamma t^2$ has two different zeros. The link has the whole proof.

:::pause
Let the four lines be $(v,0)$, $(0,v)$, $(v,v)$ and $(v,Mv)$, with the obvious bases. Then $G_{12}=G_{13}=G_{23}=G_{24}=1$, $G_{14}=\det M$ and $G_{34}=\det(M-1)$. If one multiplies it out, the determinant of $G$ is $(a-b-c)^2-4bc$ with $a=G_{12}G_{34}$, $b=G_{13}G_{24}$, $c=G_{14}G_{23}$. What do you get?
+++
$\det(M-1)=\det M-\operatorname{tr}M+1$. So $a-b-c=-\operatorname{tr}M$, and
$$\det G=(\operatorname{tr}M)^2-4\det M .$$
This is the discriminant of the characteristic polynomial of $M$. *The two ways meet.* And we see more than before: over the real numbers there are two lines if $\det G>0$, and none if $\det G<0$. For other bases of the four lines $\det G$ is only multiplied by a square.
:::

The first way shows the structure: the common lines are the lines of $K^2$ that a matrix keeps. The second way shows the reason for the number: *four linear equations, and one of degree two.* And the four equations can also be written down if the first way does not begin, for example if all four lines run through one point.

::drills conditions

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If no two of three lines meet, there are coordinates $K^2\oplus K^2$ in which two of them are the axes and the third one is the graph of the identity. A fourth line that meets neither axis is then the graph of an invertible matrix $M$.
- The lines that meet the first three belong to the lines $\ell$ of $K^2$, and they fill a surface of degree two.
- Such a line meets the fourth one exactly if $M$ keeps $\ell$. So there are as many as $M$ has lines of eigenvectors: none, one, two, or all.
- Lines are points on a surface of degree two in a space of five dimensions, and to meet a line is linear. For four general lines over the complex numbers this is the reason for the number two.
:::

## Problems

::problem x.lin.wedge.cube

:::write prescribed proof | Count over a small field
Let $K$ be the field with $q$ elements. Fix three lines in the projective space over $K$, no two of them with a common point.

1. How many lines meet all three?
2. How many lines meet neither $L_1$ nor $L_2$?
3. How many of these are met by *all* the lines from the first part?
4. How many lines meet none of the lines from the first part? Do it for $q=2$ with a list of the matrices.
+++ hint
Lines that meet neither $L_1$ nor $L_2$ are invertible matrices. For the last part, a line that meets none of the $P_\ell$ meets neither $L_1$ nor $L_2$, because each point of $L_1$ lies on some $P_\ell$.
+++
1. As many as there are lines through $0$ in $K^2$, so $q+1$.

2. As many as there are invertible matrices with two rows, $(q^2-1)(q^2-q)$.

3. The multiples of the identity, so $q-1$. $L_3$ is one of them. Together with $L_1$ and $L_2$ these are $q+1$ lines. So the surface carries two families of $q+1$ lines, and each line of one family meets each line of the other one.

4. These are the invertible matrices without an eigenvector in $K^2$. For $q=2$ there are $6$ invertible matrices, and $K^2$ has three lines through $0$, one for each vector that is not $0$. A matrix permutes these three vectors, and each of the $6$ permutations belongs to exactly one matrix. No line is kept exactly if the three vectors are moved in a circle. There are two such permutations. With the rows one after the other, the six matrices are $10/01$, $01/10$, $11/01$, $10/11$, $01/11$ and $11/10$. The first keeps all three lines, each of the next three keeps one, and the last two keep none. So there are $2$ lines that meet none of the three.
:::
