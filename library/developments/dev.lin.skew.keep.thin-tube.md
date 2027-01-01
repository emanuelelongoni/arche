---
id: dev.lin.skew.keep.thin-tube
title: Can a ball be pressed into a thin tube?
status: draft
commission: the reading "what-symplectic-matrices-preserve" of the inquiry "symplectic" in docs/proposals/levels/designs/symplectic.yaml
mathematics: dev.lin.skew.keep.thin-tube/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A lump of clay can be rolled out to a thread, as thin as you like. Its volume stays the same.

In mechanics one describes bodies by their places $q_1,q_2,\dots$ and their momenta $p_1,p_2,\dots$. If the forces only depend on the places and come from a potential, the momentum in a direction of the usual coordinates is the mass times the velocity in this direction, with its sign. (In a magnetic field the momentum that belongs to the place is a different one.) A state is a point with the coordinates $(q,p)$. If one does not know the state exactly, one has a cloud of possible states, for example a ball. As time goes on, each state moves, and the cloud is deformed. With friction it may shrink to a point. But we look at motions without friction, as Hamilton described them, in places and the momenta that belong to them. For them one of the first theorems says that the volume of the cloud stays the same.

:::write guess line
So can one, by clever forces of this kind, deform the cloud such that both $q_1$ and $p_1$ become almost certain? This would mean to press a ball into a thin tube around the space of the other coordinates. Guess.
:::

We look at this for motions that are linear maps.

## Keep the volume

Take two places and two momenta, and order the coordinates as $q_1,q_2,p_1,p_2$. Let $0<\varepsilon<1$.

:::pause
Find a linear map with the determinant $1$ that presses the ball $|x|\le1$ into the tube $q_1^2+p_1^2\le\varepsilon^2$.
+++
Multiply $q_1$ and $p_1$ by $\varepsilon$, and $q_2$ and $p_2$ by $\frac1\varepsilon$.
:::

So the volume alone allows it. But the motions that Hamilton described keep more than the volume. For every pair of vectors $x=(q,p)$ and $y=(q',p')$ they keep
$$\begin{aligned}\omega(x,y)={}&(q_1p_1'-p_1q_1')\\ &+(q_2p_2'-p_2q_2')+\cdots .\end{aligned}$$
We do not derive this here, and take it as the rule of the game for linear motions. Each bracket is [the area of a shadow](/read/dev.lin.wedge.two.three-shadows): the parallelogram of $x$ and $y$ is projected to the plane of a place and *its own* momentum. The form $\omega$ adds these areas with their signs. It is alternating, and $q_k$ and $p_k$ [are partners](/read/dev.lin.skew.even.stakes).

A real matrix $A$ with $2n$ rows is called *symplectic* if $\omega(Ax,Ay)=\omega(x,y)$ for all $x,y$. With $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ in blocks of $n$ rows this says $A^{\mathsf T}JA=J$.

:::pause
Which diagonal matrices are symplectic? Is the one from above? What does the condition say for $n=1$?
+++
If $q_k$ is multiplied by $a_k$ and $p_k$ by $b_k$, then the bracket with the number $k$ is multiplied by $a_kb_k$. So one needs $a_kb_k=1$ for all $k$. In the matrix above $q_1$ and $p_1$ are both multiplied by $\varepsilon$, and $\varepsilon^2\ne1$. It is not symplectic.

For $n=1$ there is one bracket, and it is the determinant with two rows. So the symplectic matrices are those with the determinant $1$.
:::

*What a place loses its own momentum has to gain.* For diagonal matrices this is clear. But a symplectic matrix can also mix all coordinates. Perhaps one can cheat in this way.

::drills test

## The volume is not forgotten

First we should see that symplectic matrices really keep the volume.

:::pause
Take determinants in $A^{\mathsf T}JA=J$. What do you learn, and what not?
+++
$(\det A)^2=1$, so $\det A=1$ or $\det A=-1$. The sign remains open.
:::

:::write volume proof | The sign
The coordinates $q_k$ and $p_k$ are linear functions, so they are vectors in the space of all linear functions. For two of them let $f\wedge g$ stand for the form $f(x)g(y)-g(x)f(y)$. Then $\omega=q_1\wedge p_1+q_2\wedge p_2+\cdots$, an element of the second exterior power of this space. Show that $\det A=1$.
+++ hint
[Take the highest power.](/read/dev.lin.skew.square.six-numbers)
+++
The product of $n$ factors $\omega$ is $n!\;q_1\wedge p_1\wedge\dots\wedge q_n\wedge p_n$. This is a multiple of the volume, and it is not $0$. If $A$ keeps $\omega$, it keeps each power of it. Here $A$ acts on a linear function $f$ by $f(x)\mapsto f(Ax)$. This is the transposed matrix, and on products of $2n$ factors it is the multiplication by $\det A$. So $\det A=1$.

One can also use Pfaffians: $J=A^{\mathsf T}JA$ gives $\operatorname{Pf}J=\det A\cdot\operatorname{Pf}J$, and $\operatorname{Pf}J\ne0$.
:::

:::atom geo.mechanics.symplectic-determinant | Symplectic matrices have determinant one
If $A$ is a real symplectic matrix, then $\det A=1$.
:::

The highest power of $\omega$ that is not $0$ is $\omega^n$, and up to the sign it is $n!$ times the volume. So who keeps $\omega$ keeps the volume, and for $n\ge2$ the converse is false.

## The shadow

Now try to press the ball into the tube $q_1^2+p_1^2\le\varepsilon^2$ by any symplectic matrix. To see how thick the image is in these two directions, look at its shadow on the plane of $q_1$ and $p_1$. The points of the shadow are $(a\cdot x,\,c\cdot x)$, where $a$ and $c$ are the rows of $A$ for $q_1$ and $p_1$, and $x$ runs through the ball.

:::write ellipse proof | The area of the shadow
Let $a,c\in\mathbb R^m$ be independent, and let $x$ run through the ball $|x|\le r$. Show that the points $(a\cdot x,\,c\cdot x)$ fill a region with the area $\pi r^2\,|a\wedge c|$, where $|a\wedge c|$ is the area of the parallelogram of $a$ and $c$.
+++ hint
Which $x$ go to $0$? Split $x$ into two parts.
+++
Vectors perpendicular to $a$ and $c$ go to $0$. So one may take only the $x$ in the plane of $a$ and $c$, and there they fill a disc of radius $r$. Choose an orthonormal basis of this plane. The map has the matrix with the rows $a$ and $c$, written in this basis. The absolute value of its determinant is the area of the parallelogram. So the area $\pi r^2$ of the disc is multiplied by $|a\wedge c|$.
:::

So how small can the parallelogram of two rows be? For $n=1$ its area is $|\det A|$, so it is $1$ if $A$ keeps the volume. For $n\ge2$ and a matrix that only keeps the volume it can be as small as you like, as the first example shows. For symplectic matrices we know something about the rows.

:::pause
Show that $A^{\mathsf T}$ is symplectic if $A$ is. What does this say about the rows $a$ and $c$?
+++
$J^2=-1$, so $A^{\mathsf T}JA=J$ gives $(-JA^{\mathsf T}J)\,A=1$. So $-JA^{\mathsf T}J$ is the inverse of $A$, and one may exchange the factors: $A\,(-JA^{\mathsf T}J)=1$. Multiply by $J$ from the right: $AJA^{\mathsf T}=J$. The entry for the rows $a$ and $c$ says $\omega(a,c)=1$.
:::

It remains to compare $\omega(a,c)$ with the area. The form adds the shadows of the parallelogram on the planes of the pairs, with signs, and it forgets all other shadows. Could the sum be larger than the whole area? The area is not the sum of the shadows, but [the root of the sum of their squares](/read/dev.lin.wedge.two.three-shadows), so this is not obvious.

:::write wirtinger proof | The form sees at most the whole area
Show that $|\omega(v,w)|\le|v\wedge w|$ for all $v,w\in\mathbb R^{2n}$.
+++ hint
One may assume that $v$ is perpendicular to $w$. Why?
+++ hint
$\omega(v,w)=v\cdot Jw$. How long is $Jw$?
+++
If one adds a multiple of $w$ to $v$, neither side changes. So for $w\ne0$ one may assume that $v$ is perpendicular to $w$. Then $|v\wedge w|=|v||w|$. The matrix $J$ only exchanges coordinates and changes signs, so $|Jw|=|w|$. By the inequality of Cauchy and Schwarz $|\omega(v,w)|=|v\cdot Jw|\le|v||w|$.
:::

:::atom lin.skew.shadow | The shadow on the plane of partners does not get smaller
For all $v,w\in\mathbb R^{2n}$ one has $|\omega(v,w)|\le|v\wedge w|$. If $v$ and $w$ are independent, equality holds exactly if $J$ maps their plane to itself.

Let $A$ be symplectic. The shadow of the image of a ball of radius $r$ on the plane of $q_1$ and $p_1$ has at least the area $\pi r^2$.
:::

:::recall guess
One cannot, not even with a symplectic matrix that mixes everything. If a ball of radius $r$ is mapped into the tube $q_1^2+p_1^2\le R^2$ with the radius $R\ge0$, its shadow lies in a disc of radius $R$. So $\pi r^2\le\pi R^2$, and $r\le R$.
:::

But for $n\ge2$ the ball *can* be pressed into the tube $q_1^2+q_2^2\le\varepsilon^2$. The two places can both become almost certain, if one pays with the momenta. [The picture][^shadows] shows the matrix that halves both places and doubles both momenta. *The shape of the tube is not what counts. It counts whether the thin directions are partners.*

[^shadows]: ![shadows]
  The shadows of the image of a ball. The dashed circle is the edge of the shadow that the ball had before. On the plane of a pair the area is the same, and on the plane of the two places it is a quarter.

::live lin-skew/tube

::drills shadow

## Eigenvalues with partners

The partners appear in the eigenvalues too. Let $Ax=\lambda x$ and $Ay=\mu y$. As $A$ is real, $\lambda$ may still be complex, and then one uses the same formula for $\omega$ with complex vectors.

:::pause
Calculate $\omega(Ax,Ay)$ in two ways. What follows if $\lambda\mu\ne1$?
+++
$\omega(x,y)=\omega(Ax,Ay)=\lambda\mu\,\omega(x,y)$. If $\lambda\mu\ne1$, then $\omega(x,y)=0$. *Eigenvectors see each other only if their eigenvalues are inverse to each other.*
:::

Suppose that there is a basis of eigenvectors. An eigenvector for $\lambda$ must see some vector of this basis, because $\omega$ is nondegenerate. So $\frac1\lambda$ is an eigenvalue too. In general one takes [the larger spaces](/read/dev.lin.canonical.primary.four-derivatives) on which $A-\lambda$ is nilpotent, and the argument is similar.

:::atom geo.mechanics.eigenvalues | Eigenvalues of symplectic matrices
Let $A$ be a real symplectic matrix. As a root of the characteristic polynomial, $\lambda$ has the same multiplicity as $\frac1\lambda$ and as $\bar\lambda$. The multiplicities of $1$ and $-1$ are even.

So if the powers $A,A^2,A^3,\dots$ stay bounded, all eigenvalues have the absolute value $1$.
:::

The last sentence has a meaning for planets and for beams of particles. A motion that is repeated again and again, for example one turn in a ring, is called *stable* here if the powers of its matrix stay bounded. *And nothing can shrink on and on without something else growing.* For let $x\ne0$ and $A^kx\to0$. Choose a $y$ with $\omega(x,y)=1$. Then $1=|\omega(A^kx,A^ky)|\le|A^kx|\,|A^ky|$, so $|A^ky|$ grows beyond every bound.

In a stable ring a beam may become thinner for some turns. But if its states form a bounded set, its width comes as close to the first width as you like, again and again, after as many turns as you like. For among the bounded powers there is a sequence $A^{n_1},A^{n_2},\dots$ with $n_{j+1}>n_j$ that converges. Its limit has the determinant $1$, so it is invertible. Let $k_j=n_{2j}-n_j$. This is at least $j$, and $A^{k_j}=A^{n_{2j}}(A^{n_j})^{-1}$ converges to the identity. If all states of the beam satisfy $|x|\le M$, then each state $A^{k_j}x$ has at most the distance $M\,\|A^{k_j}-1\|$ from $x$, where $\|B\|$ is the largest length $|Bx|$ for $|x|\le1$. So the width in any direction changes by at most twice this number.

:::write quadruple proof | Four at a time
Let $A$ be a real symplectic matrix with four rows, and let $\lambda$ be an eigenvalue that is neither real nor of the absolute value $1$. Find all eigenvalues. Show that the characteristic polynomial of any symplectic matrix with four rows has the form $x^4-sx^3+tx^2-sx+1$.
+++
$\lambda$, $\bar\lambda$, $\frac1\lambda$ and $\frac1{\bar\lambda}$ are eigenvalues, and they are different, for $\lambda\ne\bar\lambda$ and $\lambda\bar\lambda\ne1$, and $\lambda=\frac1\lambda$ only for $\pm1$. So these are all four.

In general the roots $\lambda_1,\dots,\lambda_4$ with multiplicities are the same as their inverses. The coefficients are, up to the signs, the sums over products of one, two, three and four roots. The product of all is $\det A=1$. The products of three are the inverses of the roots, so their sum is $\sum\frac1{\lambda_i}=\sum\lambda_i=s$.
:::

::drills eigenvalues

## How far it reaches

We have only spoken about linear maps. In 1985 Mikhail Gromov proved that the theorem on the tube [holds for many more maps](/atom/geo.mechanics.squeezing) $F$ of the ball, however much they bend. $F$ has to be smooth and to send different points to different points, and at every point $x$ its derivative $DF_x$ has to be symplectic, so $\omega(DF_xu,DF_xv)=\omega(u,v)$ for all vectors $u,v$. This is much harder. It was one of the beginnings of a new field, symplectic topology.

In quantum mechanics there is a famous sentence that sounds the same: place and momentum in one direction cannot both be known exactly. This is another theorem with another proof, about waves and not about points. But the partners are the same, and it says nothing against two *places*.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For each two vectors take the shadows of their parallelogram on the planes of a place and its own momentum. A symplectic matrix keeps the sum of the areas of these shadows, with signs.
- The highest power of this form is a multiple of the volume, and not $0$. So symplectic matrices have the determinant $1$, and the converse is false for $n\ge2$.
- If a symplectic matrix acts on a ball, the area of the shadow on the plane of a place and its own momentum does not become smaller. So it does not fit into a thinner tube around the others, if the two thin directions are partners.
- With $\lambda$ also $\frac1\lambda$ is an eigenvalue. If the powers of the matrix send a vector $x\ne0$ to $0$, they stretch another one without a bound.
:::

## Problems

::problem x.lin.skew.tubes

:::write lenses proof | Mirrors and lenses
Look at the rays of light in one plane that contains the axis of a telescope, and only at rays near the axis with a small slope. One describes such a ray by its height $q$ over the axis, which may be negative, and by its slope $p$. If it runs on by the length $d$, measured along the axis, then $(q,p)$ becomes $(q+dp,\,p)$. An ideal thin lens with the focal length $f\ne0$ changes it to $(q,\,p-\frac qf)$.

1. Show that every arrangement of free ways and thin lenses is a matrix with the determinant $1$.
2. A telescope turns parallel rays into parallel rays. What does this say about the matrix? Show that if the slopes become larger by the factor $m>1$, not looking at their signs, then a beam of parallel rays becomes thinner by the factor $m$.
3. Let $a_0>0$ and $b_0>0$. A beam consists of all rays with $|q|\le a_0$ and $|p|\le b_0$. Can one build an instrument from such parts after which all its rays satisfy $|q|\le a_1$ and $|p|\le b_0$, with some $a_1<a_0$?
+++ hint
In the second part $p'$ may not depend on $q$.
+++
1. Both matrices, $\begin{pmatrix}1&d\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\-1/f&1\end{pmatrix}$, have the determinant $1$, and so have their products.

2. Let $p'=cq+gp$ and $q'=aq+bp$. Rays that come in with the same slope $p$ and different $q$ must leave with the same slope. So $c=0$, and then $ag=1$. The slopes are multiplied by $g$, and the difference of the heights of two parallel rays by $a=\frac1g$. With $m=|g|$ the beam becomes thinner by the factor $m$. (The sign of $g$ may be negative. Then the picture is upside down.)

3. No. The beam fills a rectangle with the area $4a_0b_0$ in the plane of $q$ and $p$. A matrix with the determinant $1$ keeps this area, and it would have to fit into a rectangle with the area $4a_1b_0$. A beam of rays that run towards each other does get thinner on its way. But these rays fill only a slanted part of such a rectangle.

*If a telescope makes the slopes larger, a parallel beam leaves it thinner than it came in, by the same factor.* This is why the light that leaves binoculars is thinner than the light that enters.
:::
