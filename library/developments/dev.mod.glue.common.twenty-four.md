---
id: dev.mod.glue.common.twenty-four
title: Why does the clock with $8$ hours lose as much under sixfold as the clock with $6$ hours under eightfold?
status: draft
commission: the reading "what-tor-ext-continue" of the inquiry "extensions-modules" in docs/proposals/levels/designs/extensions-modules.yaml
mathematics: dev.mod.glue.common.twenty-four/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Multiply by $6$ on the clock with $8$ hours. The hours $0,1,\ldots,7$ go to

$$0,\,6,\,4,\,2,\,0,\,6,\,4,\,2 .$$

The hour $4$ goes to $0$. It is lost. Now multiply by $8$ on the clock with $6$ hours. The hours $0,1,\ldots,5$ go to

$$0,\,2,\,4,\,0,\,2,\,4 .$$

Here the hour $3$ is lost. Each clock loses one hour, apart from $0$, which goes to $0$ anyway.

:::write guess line
Is this an accident? One can count, and both times two hours go to $0$. But is there a *way* from the lost hour $4$ of one clock to the lost hour $3$ of the other one? Guess. Perhaps you calculate $6\cdot4$ and $8\cdot3$.
:::

## The number behind both

$6\cdot4=24=8\cdot3$. That the hour $4$ is lost under $6$ on the clock with $8$ hours means that $6\cdot4$ is a multiple of $8$. So $24$ is a common multiple of $6$ and $8$. And if one divides it by $8$ in place of $6$, one finds the hour $3$, which the other clock loses.

:::pause
Let $m,n\ge1$. On the clock with $n$ hours multiply by $m$. Describe the lost hours by common multiples. Which common multiples belong to the same hour?
+++
$h$ is lost exactly if $n$ divides $mh$, that is, if $N=mh$ is a common multiple of $m$ and $n$. Each common multiple $N$ comes from the hour $h=\frac Nm$. The hours $h$ and $h+n$ are the same, and then $N$ changes by $mn$. So the lost hours are the *common multiples of $m$ and $n$, taken modulo $mn$*.
:::

In this description $m$ and $n$ play the same part. So for the clock with $m$ hours, multiplied by $n$, one gets the same list.

:::recall guess
The way from one clock to the other is: from $h$ to $N=mh$, and from $N$ to $\frac Nn$. It respects sums. For $6$ and $8$ the common multiples $N$ with $0\le N<48$ are $0$ and $24$. So $4$ goes to $24$ and then to $3$. [The number 24][^wound] is the only one with $0<N<48$ that stands at the top of both clocks.
:::

[^wound]: ![wound]
  The numbers from $0$ to $48$, wound round a clock with $6$ hours above and a clock with $8$ hours below. A line stands where the clock shows $0$.

::live mod-glue/wind

How many are there? Let $g$ be the greatest common divisor of $m$ and $n$. As $\frac mg$ and $\frac ng$ are coprime, $n$ divides $mh$ exactly if $\frac ng$ divides $h$. So the common multiples are the multiples of $l=\frac{mn}g$, the smallest positive one. From $0$ to $mn-1$ these are $0,l,2l,\ldots,(g-1)l$. *There are $g$ of them.* For $6$ and $8$ they are $0$ and $24$.

::drills lost

## What a tensor product loses

Behind this stands a question on modules. From here on $R$ is a commutative ring. Let $A$ be a submodule of $B$. If one [tensors with a module $M$](/read/dev.lin.tensors.rings.cube-and-tetrahedron), is $M\otimes A$ still inside $M\otimes B$? The map $M\otimes A\to M\otimes B$ need not be injective.

:::pause
Take $A=6\mathbb Z$ in $B=\mathbb Z$ and $M=\mathbb Z/8$. What are $M\otimes A$ and $M\otimes B$? What is the map between them?
+++
Both groups $A$ and $B$ have a basis with one element, so both tensor products are $\mathbb Z/8$. The generator $6$ of $A$ becomes $6\cdot1$. So the map is the multiplication by $6$ on $\mathbb Z/8$. It loses the hour $4$.
:::

The clock with $6$ hours is $B/A$. So we have *two* modules, $\mathbb Z/8$ and $\mathbb Z/6$, and one asks what the first one loses at the relations of the second one. The opening says that one may exchange the two. This is always so, if one describes the modules by generators and relations.

First take two ideals $I$ and $J$ of $R$. What does $R/J$ lose at the relations $I$ of $R/I$? [Tensoring $J\to R\to R/J\to0$ with $I$](/atom/mod.exact.tensor) gives an exact sequence. So $(R/J)\otimes I$ is $I$ modulo the image of $J\otimes I$, and this image is $IJ$. It goes to $(R/J)\otimes R=R/J$.

:::pause
Which elements of $I/IJ$ go to $0$ in $R/J$? What do you get for $I=6\mathbb Z$ and $J=8\mathbb Z$?
+++
The classes of the $r\in I$ that lie in $J$. So the loss is $(I\cap J)/IJ$. *Common elements modulo products.* For $6\mathbb Z$ and $8\mathbb Z$ it is $24\mathbb Z/48\mathbb Z$.
:::

In general write $M=P/K$ and $N=Q/L$, where $P$ and $Q$ have bases. So $K$ are the relations of $M$, and $L$ are those of $N$. Everything takes place [in the one module $P\otimes Q$][^square]. It contains $K\otimes Q$ and $P\otimes L$, since a tensor product with a module that has a basis is only a sum of copies, and there nothing is lost.

[^square]: ![square]
  Two submodules of $P\otimes Q$. Their common part contains all products of relations. What is left over is the module that we look for.

:::atom mod.glue.common | What is lost is what two sides have in common
Let $M=P/K$ and $N=Q/L$, where $P$ and $Q$ have bases. The kernel of $K\otimes N\to P\otimes N$ is isomorphic to
$$\begin{aligned}&\bigl((K\otimes Q)\cap(P\otimes L)\bigr)\\ &\quad\big/\{\text{image of }K\otimes L\} ,\end{aligned}$$
and so also to the kernel of $M\otimes L\to M\otimes Q$. This module is called $\operatorname{Tor}_1(M,N)$. In particular $\operatorname{Tor}_1(M,N)\cong\operatorname{Tor}_1(N,M)$.

For ideals $I$ and $J$ one gets $\operatorname{Tor}_1(R/I,R/J)\cong(I\cap J)/IJ$.
:::

The word comes from *torsion*, [an old name][^torsion] for the elements of an abelian group that some positive whole number kills.

[^torsion]: Torsion means twisting. The name comes from topology, where such elements occur for closed surfaces with a twist. An example is the Klein bottle. One gets it from a square by gluing its sides in pairs. Round the square one reads $a,b,a^{-1},b$. All four corners become one point, so $a$ and $b$ are closed ways. The first homology group consists of the sums $ma+nb$ with integers $m,n$, modulo the borders of the faces. There is only one face, and its border is $a+b-a+b=2b$. So the group is $\mathbb Z\oplus\mathbb Z/2$, and $b$ has the order $2$.

:::write tor-symmetric proof | Why both sides lose the same
Tensoring has one good property: [if $L\to Q\to N\to0$ is exact, then so is $K\otimes L\to K\otimes Q\to K\otimes N\to0$](/atom/mod.exact.tensor). So $K\otimes N$ is $K\otimes Q$ modulo the image of $K\otimes L$. Use this to prove the theorem.
+++ hint
Describe $P\otimes N$ in the same way. Then ask which elements of $K\otimes Q$ become $0$ there.
+++
In the same way $P\otimes N$ is $P\otimes Q$ modulo $P\otimes L$. An element of $K\otimes N$ is the class of some $x\in K\otimes Q\subseteq P\otimes Q$. It goes to $0$ in $P\otimes N$ exactly if $x\in P\otimes L$. So the kernel consists of the $x$ in both submodules, modulo the image of $K\otimes L$.

This description does not change if one exchanges $(P,K)$ and $(Q,L)$. And for the exchanged pairs it is the kernel of $L\otimes M\to Q\otimes M$.
:::

:::pause
Our definition uses a choice, the module $P$ with the relations $K$. Another choice of $P$ could give another $\operatorname{Tor}_1(M,N)$. Why does it not?
+++
It is also the kernel of $M\otimes L\to M\otimes Q$. *And there neither $P$ nor $K$ occurs.* In the same way it does not depend on $Q$ and $L$.
:::

:::pause no
"$\operatorname{Tor}_1(M,N)$ measures what $M$ and $N$ have in common. So it is large for $M=N$, and largest of all for large modules, such as $M=N=\mathbb Z$." Is this right?
+++
No. It measures what the *relations* have in common, beyond the products. $\mathbb Z$ has a basis with one element and no relations. So $K=0$ and $\operatorname{Tor}_1(\mathbb Z,N)=0$ for every $N$.
:::

::drills relations

## Two lines and one point

Let $R=k[x,y]$ be the ring of polynomials in two variables over a field $k$. To an ideal belongs the set of the points of $k^2$ at which all its polynomials are $0$. Take $I=(x)$ and $J=(y)$. Their sets are two lines, the axes. If $x$ and $y$ divide a polynomial, then $xy$ does. So $I\cap J=IJ$, and $\operatorname{Tor}_1(R/I,R/J)=0$.

:::pause
Now let both be the origin, $I=J=(x,y)$. What do you get?
+++
$I\cap J=I$, and $IJ=I^2$ consists of the polynomials without constant and linear terms. So $I/I^2$ has the basis $x,y$ over $k$, and the dimension is $2$.
:::

The two axes meet at one point, and this is what one expects of two lines. Two points in the plane should not meet at all. If they do, there is a surplus. *Here it is the two-dimensional space of the linear terms at the origin.* They are the two coordinates by which one could move one of the points away from the other. We only mention that this is the beginning of a theory of intersections.

## The sequence goes on to the left

If $A\to B\to C\to0$ is exact, then so is $M\otimes A\to M\otimes B\to M\otimes C\to0$. On the left something may be lost. [For the maps from a module](/read/dev.mod.glue.six.spiral-staircase) the sequence broke off on the right and could be continued. Here one can continue it to the left, if the map $A\to B$ is injective.

:::atom mod.glue.six-left | The sequence goes on to the left
Let $A$ be a submodule of $B$ and $C=B/A$, and let $M$ be a module over the same commutative ring. This sequence is exact:
$$\begin{aligned}\operatorname{Tor}_1(M,A)&\to\operatorname{Tor}_1(M,B)\\ &\to\operatorname{Tor}_1(M,C)\\ &\xrightarrow{\ \delta\ }M\otimes A\to M\otimes B\\ &\to M\otimes C\to0 .\end{aligned}$$
:::

So what $M\otimes A$ loses in $M\otimes B$ is $\operatorname{Tor}_1(M,C)$, up to what already comes from $\operatorname{Tor}_1(M,B)$. For $B=\mathbb Z$ and $A=6\mathbb Z$ this is the opening.

The proof is again a walk through [a diagram with two rows][^rows]. Let $M=P/K$, where $P$ has a basis. In the upper row stand $K\otimes A$, $K\otimes B$ and $K\otimes C$, and in the lower row $P\otimes A$, $P\otimes B$ and $P\otimes C$. The upper row is exact up to $K\otimes C\to0$. The lower one is exact with $0$ at both ends, because $P$ has a basis. The kernels of the vertical maps are the three modules $\operatorname{Tor}_1$. The lower modules modulo the images of the vertical maps are $M\otimes A$, $M\otimes B$ and $M\otimes C$. So [the snake lemma](/atom/mod.exact.snake) gives the whole sequence. It also says that for these $P$ and $K$ the map $\delta$ does not depend on which element over the given one one takes. Here is one place by hand.

[^rows]: ![rows]
  The way of $\delta$: begin at the upper right with an element that goes to $0$ below, take something over it, go down, and find it on the left.

:::write lost-from-tor proof | What is lost comes from Tor
Show that the sequence is exact at $M\otimes A$: an element of $M\otimes A$ goes to $0$ in $M\otimes B$ exactly if it is $\delta$ of something.
+++ hint
Write the element as the class of some $y\in P\otimes A$. What does it mean that it becomes $0$ in $M\otimes B$?
+++ hint
$P\otimes A\to P\otimes B$ is injective. $K\otimes A\to K\otimes B$ need not be.
+++
Let $y\in P\otimes A$, and let its class go to $0$ in $M\otimes B$. Then the image of $y$ in $P\otimes B$ comes from some $z\in K\otimes B$. Let $c$ be the image of $z$ in $K\otimes C$. In $P\otimes C$ it becomes the image of $y$, which is $0$, because $A$ goes to $0$ in $C$. So $c$ lies in the kernel of $K\otimes C\to P\otimes C$, which is $\operatorname{Tor}_1(M,C)$. And $\delta(c)$ is found like this: take $z$ over $c$, go down to $P\otimes B$, and find it in $P\otimes A$. This is $y$. So $\delta(c)$ is the class of $y$.

Conversely let $\delta(c)$ be the class of $y$, where $y$ and $z\in K\otimes B$ have the same image in $P\otimes B$. Then the class of $y$ in $M\otimes B$ is that of an element that comes from $K\otimes B$, and so it is $0$.
:::

A module $M$ is called *flat* if it never loses anything, so if $M\otimes A\to M\otimes B$ is injective for all $A\subseteq B$. By the sequence this is so exactly if $\operatorname{Tor}_1(M,C)=0$ for every $C$.

:::pause
Why "exactly"? Let $M$ be flat. Show that $\operatorname{Tor}_1(M,C)=0$. And what follows from the symmetry if not $M$ but the quotient $C=B/A$ is flat?
+++
Write $C=Q/L$, where $Q$ has a basis. $\operatorname{Tor}_1(M,C)$ is the kernel of $M\otimes L\to M\otimes Q$, and for flat $M$ this map is injective.

If $C$ is flat, then $\operatorname{Tor}_1(M,C)\cong\operatorname{Tor}_1(C,M)=0$ for *every* $M$. So $M\otimes A\to M\otimes B$ is injective for every $M$. *If the quotient is flat, nobody loses anything at this sequence.*
:::

::drills left

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- What the clock with $n$ hours loses under multiplication by $m$ are the common multiples of $m$ and $n$, modulo $mn$. So one may exchange $m$ and $n$.
- $\operatorname{Tor}_1(M,N)$ consists of what the relations of $M$ and the relations of $N$ have in common, modulo products of relations.
- It measures relations. If one of the two modules has a basis, it is $0$.
- It continues the sequence of the tensor products to the left. A module is flat exactly if its $\operatorname{Tor}_1$ with every module is $0$.
:::

## Problems

::problem x.mod.glue.overlap

:::write torsion proof | Why it is called torsion
Let $N$ be an abelian group.

1. Show that $\operatorname{Tor}_1(\mathbb Z/m,N)$ is isomorphic to the group of all $n\in N$ with $mn=0$, for $m\ge1$.
2. Show that $\mathbb Q$ is flat over $\mathbb Z$. You may use this: $\frac1d\otimes b=0$ in $\mathbb Q\otimes B$ for $d\ge1$ only if $kb=0$ for some $k\ge1$.
3. Show that $\operatorname{Tor}_1(\mathbb Q/\mathbb Z,N)$ is isomorphic to the group of all elements of finite order in $N$.
4. Prove what you have used in the second part.
+++ hint
In (2) bring an element of $\mathbb Q\otimes A$ to the form $\frac1d\otimes a$.
+++ hint
In (3) use the sequence for $\mathbb Z\subseteq\mathbb Q$, and the symmetry.
+++ hint
For (4) build a group of fractions $\frac bd$ with $b\in B$, and a bilinear map to it.
+++
1. $\mathbb Z/m$ has the relations $m\mathbb Z$. So $\operatorname{Tor}_1(\mathbb Z/m,N)$ is the kernel of $m\mathbb Z\otimes N\to\mathbb Z\otimes N$, and with the generator $m$ of $m\mathbb Z$ this is the map $n\mapsto mn$ on $N$.

2. Let $A\subseteq B$. An element of $\mathbb Q\otimes A$ is a finite sum of some $\frac{p_i}{q_i}\otimes a_i$. With a common denominator $d$ it is $\sum\frac{r_i}d\otimes a_i=\frac1d\otimes\sum r_ia_i=\frac1d\otimes a$. If it goes to $0$ in $\mathbb Q\otimes B$, then $ka=0$ for some $k\ge1$. So $\frac1d\otimes a=\frac k{kd}\otimes a=\frac1{kd}\otimes ka=0$ in $\mathbb Q\otimes A$.

3. The sequence for $M=N$, $A=\mathbb Z$ and $B=\mathbb Q$ begins with $\operatorname{Tor}_1(N,\mathbb Z)$, $\operatorname{Tor}_1(N,\mathbb Q)$ and $\operatorname{Tor}_1(N,\mathbb Q/\mathbb Z)$. The first two are $0$, since $\mathbb Z$ and $\mathbb Q$ are flat. So $\operatorname{Tor}_1(N,\mathbb Q/\mathbb Z)$ is the kernel of $N\otimes\mathbb Z\to N\otimes\mathbb Q$, that is, of $n\mapsto n\otimes1$. By the claim $n\otimes1=0$ only if $kn=0$ for some $k\ge1$. And if $kn=0$, then $n\otimes1=n\otimes\frac kk=kn\otimes\frac1k=0$. By the symmetry this is also $\operatorname{Tor}_1(\mathbb Q/\mathbb Z,N)$.

4. Consider pairs $(b,d)$ with $b\in B$ and $d\ge1$, and let $(b,d)$ and $(b',d')$ count as equal if $k(d'b-db')=0$ for some $k\ge1$. This is [the usual calculation with fractions](/read/dev.ring.points.fractions.in-a-denominator), now with numerators in $B$.

*What the rule says.* Call $D$ a common denominator if $D$ is a positive multiple of $d$ and of $d'$. The two pairs count as equal exactly if $\frac Ddb=\frac D{d'}b'$ for some common denominator $D$. For one may take $D=kdd'$, and conversely this equation gives $k(d'b-db')=0$ with $k=D$, after multiplying by $dd'$. If the equation holds for $D$, it holds for each positive multiple of $D$.

*It is an equivalence.* If $(b,d)$ and $(b',d')$ agree at $D$, and $(b',d')$ and $(b'',d'')$ at $D'$, then all three agree at $DD'$.

*One can add.* Let $\frac bd+\frac{b'}{d'}=\frac{d'b+db'}{dd'}$. At a common denominator $D$ of the sum one adds $\frac Ddb$ and $\frac D{d'}b'$. If one replaces the two pairs by equal ones, the numerators agree at a common multiple of all denominators that occur. So the sum is well defined, and the laws of a group follow from those in $B$.

The map $(\frac pd,b)\mapsto\frac{pb}d$ is well defined, for if $\frac pd=\frac{p'}{d'}$, then $d'pb=dp'b$. With a common denominator one sees that it is additive in each variable. So there is a homomorphism from $\mathbb Q\otimes B$ to this group that sends $\frac1d\otimes b$ to $\frac bd$. If $\frac1d\otimes b=0$, then $\frac bd=0=\frac01$. So $kb=0$ for some $k\ge1$.
:::

:::write greatest-divisor proof | The common divisor kills
Let $I$ and $J$ be ideals of a commutative ring $R$.

1. Show that $I+J$ kills $\operatorname{Tor}_1(R/I,R/J)$.
2. For $R=\mathbb Z$ conclude that the greatest common divisor of $m$ and $n$ kills every hour that the clock with $n$ hours loses under multiplication by $m$. Check it for $6$ and $8$.
3. Let $R=k[x,y]$, $I=(x)$ and $J=(x,y)$. Compute $\operatorname{Tor}_1(R/I,R/J)$. How many dimensions does it have over $k$? Compare with the two lines and with the point taken twice.
+++ hint
$I\cdot(I\cap J)$ lies in $IJ$. Why?
+++
1. Let $r\in I\cap J$. For $i\in I$ the product $ir$ lies in $IJ$, since $r\in J$. For $j\in J$ the product $jr$ lies in $IJ$, since $r\in I$. So each $i+j$ kills the class of $r$ in $(I\cap J)/IJ$.

2. $m\mathbb Z+n\mathbb Z=g\mathbb Z$, where $g$ is the greatest common divisor. So $g$ kills all classes. For $6$ and $8$ we have $g=2$, and on the clock with $8$ hours $2\cdot4=0$, on the clock with $6$ hours $2\cdot3=0$.

3. $I\cap J=(x)$, because $(x)\subseteq(x,y)$. And $IJ=(x^2,xy)$. In $(x)$ each element is $x\,f$, and it lies in $IJ$ exactly if $f\in(x,y)$, that is, if $f$ has no constant term. So the quotient is spanned by the class of $x$, and it has the dimension $1$. So this line and the origin on it have the surplus $1$, the two axes have $0$, and the origin taken twice has $2$.
:::
