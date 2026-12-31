---
id: dev.mod.glue.corner.find-the-shear
title: When can the corner of a block matrix be cleared?
status: draft
commission: the reading "when-can-corner-be-cleared" of the inquiry "extensions-modules" in docs/proposals/levels/designs/extensions-modules.yaml
mathematics: dev.mod.glue.corner.find-the-shear/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Here is a matrix with three rows, in four blocks. The upper left block has two rows, the lower right one has one, and the corner is the column of $s$ and $t$:

$$\left(\begin{array}{cc|c}0&1&s\\0&0&t\\\hline0&0&0\end{array}\right).$$

Let $t=0$. Then one can clear the corner: add a suitable multiple of the second basis vector to the third one, and $s$ disappears. Such a change of basis is called a *shear*. Now let $t=1$. Then no change of basis at all gives a matrix with the same two blocks and zeros everywhere else. For the square of such a matrix is $0$, and the square of this one is not.

This was easy. Now somebody has a matrix with $200$ rows, two blocks and a corner. With a computer they find a change of basis after which both blocks are as before and everything outside of them is $0$. But this change mixes everything with everything.

:::write guess line
Must there also be a *shear* that clears the corner? What do you think, and how could one know?
:::

## What a shear does

Let $m,n\ge1$. Let $A$ be a matrix with $m$ rows and columns, $B$ one with $n$ rows and columns, and $X$ one with $m$ rows and $n$ columns, over a field. Let
$$M_X=\begin{pmatrix}A&X\\0&B\end{pmatrix}.$$
[Such a matrix](/read/dev.lin.invariant.blocks.deck-of-cards) belongs to an operator that keeps the space of the first $m$ coordinates. There it acts by $A$, and on the quotient it acts by $B$. A shear adds to each of the last $n$ basis vectors a combination of the first $m$. It leaves $A$ and $B$ as they are.

:::pause
Let $S=\begin{pmatrix}1&Y\\0&1\end{pmatrix}$. Find $X'$ with $SM_X=M_{X'}S$.
+++
$SM_X$ has the corner $X+YB$, and $M_{X'}S$ has the corner $AY+X'$. The other blocks agree. So $X'=X-(AY-YB)$.
:::

*So with shears one can take away from the corner exactly the matrices $AY-YB$.* Whether the corner can be cleared is a linear equation for $Y$. It is called *Sylvester's equation*.

In the opening, $A=\begin{pmatrix}0&1\\0&0\end{pmatrix}$, $B=(0)$, and $Y$ is a column with the entries $y_1,y_2$. Then $AY-YB$ is the column with the entries $y_2,0$. One can [move the point $(s,t)$][^plane] to the side, and never up or down.

[^plane]: ![plane]
  The corners $(s,t)$ of the opening. A shear moves a point along the horizontal line through it. So the classes are the horizontal lines, and the corner can be cleared only on one of them.

Now think of a space with an operator [as a module](/read/dev.lin.annihilate.module.times-t) over the polynomials, where the variable acts by the operator. Then $M_X$ is an *extension*: the module of $B$ stands on the module of $A$. The corner tells what becomes of [the relations](/read/dev.mod.glue.one-rule.sixfold-is-two) if one lifts the basis vectors of the top, and a shear is another choice of the lifts.

:::atom mod.glue.corner | The corner of a block matrix
Let $A$ and $B$ be square matrices over a field, with $m$ and $n$ rows.

- Two corners $X$ and $X'$ give equivalent extensions exactly if $X-X'=AY-YB$ for some $Y$. The [sum of two extensions](/read/dev.mod.glue.sum.where-did-they-go) has the corner $X+X'$.
- The space of all corners modulo the matrices $AY-YB$ has the same dimension as the space of all $Y$ with $AY=YB$.
- $X$ can be cleared by a shear exactly if $\operatorname{tr}(ZX)=0$ for all $Z$ with $ZA=BZ$.
:::

::drills shear

## How many corners are there?

The map $Y\mapsto AY-YB$ goes from the space of all $m\times n$ matrices to itself.

:::pause
Prove the second claim. Then find out how many dimensions of corners there are for $A=B=1$, the unit matrix with $n$ rows.
+++
Let $V$ be the space of all $m\times n$ matrices, and $L(Y)=AY-YB$. The dimensions of the kernel and of the image of $L$ have the sum $\dim V=mn$. The classes of corners form the space $V/L(V)$. It has the dimension $mn-\dim L(V)$, and this is the dimension of the kernel. The kernel is the space of all $Y$ with $AY=YB$.

For $A=B=1$ we have $AY-YB=0$ for every $Y$. So no corner except $0$ can be cleared, and there are $n^2$ dimensions.
:::

*What cannot be cleared is as much as what the two blocks have in common.* What if they have nothing in common?

:::pause
Let $p$ be a polynomial with $p(A)=0$. Let $AY=YB$. Show that $Y\,p(B)=0$. Conclude: if $A$ and $B$ have no common eigenvalue in any larger field, then every corner can be cleared.
+++
From $AY=YB$ we get $A^2Y=AYB=YB^2$, and so on. So $p(A)Y=Y\,p(B)$, and the left side is $0$. Calculate in a larger field in which the characteristic polynomials of $A$ and $B$ are products of linear factors. Take for $p$ the characteristic polynomial of $A$. It is the product of the $t-\lambda$ over the eigenvalues of $A$, with multiplicities. [Then $p(A)=0$](/read/dev.lin.annihilate.own.four-zeros). The matrix $p(B)$ is the product of the $B-\lambda$. Each factor is invertible, because $\lambda$ is no eigenvalue of $B$. So $Y=0$. This holds for $Y$ with entries in the larger field, and so also for those with entries in the first one. The kernel is $0$, and so each matrix is of the form $AY-YB$.
:::

The converse holds too. Let $\lambda$ be a common eigenvalue, perhaps in a larger field. Take a column $v\ne0$ with $Av=\lambda v$ and a row $w\ne0$ with $wB=\lambda w$. There is such a row, because $B$ and its transpose have the same characteristic polynomial. Then $Y=vw$ is not $0$, and $AY=\lambda vw=YB$. So in the larger field the kernel is not $0$. The map $Y\mapsto AY-YB$ has a square matrix with entries in the first field. Its determinant is $0$, and it is the same number in both fields. So there is a $Y\ne0$ in the kernel with entries in the first field too, and some corner stays.

The first direction is the theorem on [coprime parts](/read/dev.mod.glue.sum.where-did-they-go) once more, now with the two characteristic polynomials in the place of numbers. The converse needed the matrix $vw$.

## A test

Solving for $Y$ shows that a corner can be cleared. How does one show that it *cannot* be cleared? One looks for a number that no shear can change and that is $0$ for the empty corner.

For the opening it was $t$. In general take a matrix $Z$ with $n$ rows and $m$ columns, and look at the trace $\operatorname{tr}(ZX)$. It is a sum of the entries of $X$ with fixed factors, and each such sum can be written like this.

:::write trace-test proof | Which numbers no shear can change
1. Show that $\operatorname{tr}(Z(AY-YB))=\operatorname{tr}((ZA-BZ)Y)$.
2. Conclude that $\operatorname{tr}(ZX)$ is the same for all corners of a class exactly if $ZA=BZ$.
3. Show that these numbers decide: if all of them are $0$ for $X$, then $X=AY-YB$ for some $Y$.
+++ hint
$\operatorname{tr}(UV)=\operatorname{tr}(VU)$, also if $U$ and $V$ are not square.
+++ hint
For the third part: if a vector does not lie in a subspace, there is a linear function that is $0$ on the subspace and not $0$ at the vector.
+++
1. $\operatorname{tr}(ZYB)=\operatorname{tr}(BZY)$. So $\operatorname{tr}(ZAY)-\operatorname{tr}(ZYB)=\operatorname{tr}((ZA-BZ)Y)$.

2. The number does not change exactly if $\operatorname{tr}((ZA-BZ)Y)=0$ for all $Y$. If $ZA=BZ$, this is so. If some entry of $W=ZA-BZ$ is not $0$, choose $Y$ with a single entry $1$ at the place where it meets this entry. Then $\operatorname{tr}(WY)\ne0$.

3. Let $X$ not be of this form. The matrices $AY-YB$ form a subspace. So there is a linear function on the $m\times n$ matrices that vanishes on it and is not $0$ at $X$. Each linear function is $X\mapsto\operatorname{tr}(ZX)$ for some $Z$, since the entries of $Z$ are its values at the matrices with a single $1$. By the second part $ZA=BZ$, and $\operatorname{tr}(ZX)\ne0$.
:::

::live mod-glue/shear

:::pause
Let $A=B=\begin{pmatrix}0&1\\0&0\end{pmatrix}$. Which $Z$ satisfy $ZA=BZ$? Which corners $\begin{pmatrix}a&b\\c&d\end{pmatrix}$ can be cleared?
+++
The $Z$ that commute with this matrix are $p+qA$ with numbers $p,q$. The traces are $p\operatorname{tr}(X)+q\operatorname{tr}(AX)=p(a+d)+qc$. So exactly the corners with $c=0$ and $a+d=0$ can be cleared, and the classes form a space of dimension $2$.
:::

::drills test

## Count, and do not look

Now to the matrix with $200$ rows. There is some invertible $T$, not a shear, with $TM_XT^{-1}=M_0$. One is tempted to look into $T$ and to find a shear in it. Let $P$ and $Q$ be the two upper blocks of $T$. From $TM_X=M_0T$ one reads $PA=AP$ and $PX=AQ-QB$. If $P$ is invertible, then $Y=P^{-1}Q$ is what we look for. But $P$ need not be invertible. For example $T$ may exchange two equal blocks, and then $P=0$. So we need another way.

Here is a proof that finds nothing and yet shows everything. Say it first for finite abelian groups. Let $A$ be a subgroup of a finite abelian group $E$, let $C=E/A$, and suppose that $E$ is isomorphic to $A\oplus C$ *in some way or other*. We look for a section, a homomorphism $C\to E$ that lies over the identity of $C$.

:::pause
Count the homomorphisms from $C$ to $A$, to $E$ and to $C$. Those to $E$ go to those to $C$ by the projection. Which ones go to $0$? How many different ones arrive?
+++
Those that go to $0$ are the ones with values in $A$. So the number that arrives is $|\operatorname{Hom}(C,E)|:|\operatorname{Hom}(C,A)|$. As $E\cong A\oplus C$, a homomorphism to $E$ is a pair of one to $A$ and one to $C$. So $|\operatorname{Hom}(C,E)|=|\operatorname{Hom}(C,A)|\cdot|\operatorname{Hom}(C,C)|$. *So $|\operatorname{Hom}(C,C)|$ different ones arrive, and these are all.* In particular the identity arrives.
:::

We never said how $E$ is isomorphic to $A\oplus C$. Only the number was used.

:::recall guess
Yes, there must be a shear. For matrices one counts dimensions instead of elements. A linear map from the module of $B$ to the module of $M_X$ that respects the operators is a matrix, and these matrices form a space of finite dimension. The rest is the same. And a section gives a shear: it sends $v$ to $(Hv,v)$ with a matrix $H$, and that it respects the operators says $AH+X=HB$. So $Y=-H$ satisfies $AY-YB=X$.
:::

:::atom mod.glue.fits | If the two sides fit at all, a shear does it
Let $A$, $B$ and $X$ be matrices over a field, $A$ and $B$ square. If
$$\begin{pmatrix}A&X\\0&B\end{pmatrix}\quad\text{and}\quad\begin{pmatrix}A&0\\0&B\end{pmatrix}$$
are similar, then $X=AY-YB$ for some $Y$. In the same way: if $E$ is a finite abelian group with a subgroup $A$ such that $E\cong A\oplus E/A$, then the extension splits.
:::

For matrices this is *Roth's theorem*. [A similar count](/read/dev.lin.canonical.fields.a-real-one) shows that two real matrices that are similar over $\mathbb C$ are already similar over $\mathbb R$.

:::pause no
"If a module $E$ is isomorphic to $A\oplus E/A$, then the extension splits. We have just proved it." Is this right?
+++
No. We have counted, and for this the numbers must be finite. Let $C$ be the sum of infinitely many copies of $\mathbb Z/2$, and let $E=\mathbb Z\oplus C$. Take the even numbers $2\mathbb Z$ in the first place as $A$. Then $E/A\cong\mathbb Z/2\oplus C$. *There is always room for one more*, so this is isomorphic to $C$. And $A\cong\mathbb Z$. So $E\cong A\oplus E/A$. But the extension does not split. The elements over the class of $(1,0)$ are the $(n,0)$ with an odd $n$. The double of such an element is $(2n,0)\ne0$, though the double of the class is $0$.
:::

:::atom mod.exact.false-split | Too much to hope for
*"If $0\to A\to E\to C\to0$ is exact and $E\cong A\oplus C$, then the sequence splits."* This can fail for infinite sums of modules. For finitely generated modules over a commutative noetherian ring it is true, by a theorem of Miyata that we do not prove here.
:::

::drills count

## What it is good for

Two quantities change with time, and $y$ acts on $x$, but not the other way round:

$$x'=Ax+Xy,\qquad y'=By .$$

Here $x$ and $y$ are columns of functions. If one could clear the corner, the two parts could be solved separately.

:::pause
Let $AY-YB=-X$. Put $u=x-Yy$. What is $u'$?
+++
$u'=Ax+Xy-YBy=A(u+Yy)+Xy-YBy=Au+(AY-YB+X)y=Au$. *So $u$ goes its own way*, and $x=u+Yy$.
:::

If the corner cannot be cleared, then no change of variables by a constant matrix separates the system into one part with $A$ and one with $B$. This is the theorem above. The smallest example is $x'=ax+y$, $y'=ay$ with numbers. Here $AY-YB=aY-Ya=0$, and the corner is $1$. The solution with $y(0)=1$ and $x(0)=0$ is $x=t\,e^{at}$. The factor $t$ is new, and neither part has it alone. A swing that is pushed in its own rhythm behaves like this. *One calls it resonance: two parts with a common eigenvalue, and a corner that does not go away.*

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A block matrix with zeros below on the left is an extension of one operator by another. Shears change the corner by the matrices $AY-YB$.
- Every corner can be cleared exactly if $A$ and $B$ have no common eigenvalue in any larger field.
- To show that a corner cannot be cleared, find $Z$ with $ZA=BZ$ and $\operatorname{tr}(ZX)\ne0$.
- If the matrix is similar to the one with the empty corner in any way at all, then a shear does it. One need not find it in the given change of basis. One counts dimensions.
- The count needs that something is finite. For infinite sums the claim can fail.
:::

## Problems

::problem x.mod.glue.corner

:::write projection-corner proof | The corner of a projection
Let $A^2=A$ and $B^2=B$, and let $M=\begin{pmatrix}A&X\\0&B\end{pmatrix}$ satisfy $M^2=M$.

1. What does this say about $X$? Show that $AXB=0$.
2. Find a formula for $Y$ with $AY-YB=X$. So the corner can always be cleared.
3. Now let $M^2=1$, over a field in which $2\ne0$. Find $Y$ again.
4. Let $M^2=1$ over a field with two elements, with $A=B=(1)$. Can the corner always be cleared?
+++ hint
Multiply the equation for $X$ by $A$ from the left.
+++ hint
Try combinations of $AX$ and $XB$.
+++
1. The corner of $M^2$ is $AX+XB$. So $AX+XB=X$. Multiply by $A$ from the left: $AX+AXB=AX$. So $AXB=0$.

2. Let $Y=AX-XB$. Then $AY=AX-AXB=AX$ and $YB=AXB-XB=-XB$. So $AY-YB=AX+XB=X$.

3. Now $A^2=1$, $B^2=1$, and the corner of $M^2$ says $AX+XB=0$. Let $Y=\frac12AX$. Then $AY=\frac12X$ and $YB=\frac12AXB=-\frac12XB^2=-\frac12X$. So $AY-YB=X$. (Here $AX=-XB$ was used.)

4. No. $A=B=(1)$ and $X=(1)$ give $M^2=\begin{pmatrix}1&2\\0&1\end{pmatrix}=1$. But $AY-YB=0$ for all $Y$. One could not divide by $2$. In a mean over a finite group $G$ one takes the sum over all elements and divides by $|G|$. This is possible exactly if $|G|\ne0$ in the field. ([For the rotations of the circle](/read/dev.grp.averaging.mean.no-order-to-divide-by) there is no order to divide by, and one needs another idea.)
:::

:::write clear-all proof | The strongest test
Let $A$ be a square matrix over a field. Show that these say the same:

1. For every kept subspace $U$ there is a kept subspace $V$ such that each vector is in exactly one way the sum of one in $U$ and one in $V$.
2. In every basis in which $A$ has the form $\begin{pmatrix}A_1&X\\0&A_2\end{pmatrix}$ the corner can be cleared by a shear.

Then show that a matrix $A\ne0$ with $A^2=0$ does not have this property. Find $U$.
+++ hint
What is a shear, seen without a basis?
+++
If $U$ consists of $0$ only, the whole space is a $V$ as in (1). If $U$ is the whole space, take $V=0$. Now let $U$ be any other kept subspace, and choose a basis that begins with one of $U$. Then $A$ has the form in (2) with two blocks of at least one row, and each such form comes from a kept subspace. A shear replaces the last basis vectors $b_j$ by $b_j'=b_j+u_j$ with $u_j\in U$. The corner is empty afterwards exactly if the span $V$ of the $b_j'$ is kept. This $V$ is a complement of $U$. Conversely, let $V$ be a kept complement. Write each $b_j=u+v$ with $u\in U$ and $v\in V$, and replace $b_j$ by $v=b_j-u$. The vectors $v$ are independent modulo $U$, so they form a basis of $V$. This is a shear, and the corner is empty. So (1) and (2) say the same.

Let $A\ne0$ and $A^2=0$. Let $U$ be the kernel of $A$. It is kept, and it is not everything. Suppose that $V$ is a kept complement, and $v\ne0$ in $V$. Then $Av\in V$, and $A(Av)=0$ says $Av\in U$. So $Av=0$, and $v\in U$. This contradicts $v\ne0$. And $V\ne0$, since $U$ is not everything.
:::
