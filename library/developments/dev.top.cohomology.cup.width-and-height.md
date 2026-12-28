---
id: dev.top.cohomology.cup.width-and-height
title: What can be multiplied?
status: draft
commission: the reading "what-can-multiplied" of the inquiry "cohomology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.cohomology.cup.width-and-height/checks/
mathematics: dev.top.cohomology.cup.width-and-height/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Here is a tyre, and there is a sphere to which somebody has attached [two rings at one point][^two]. Nobody would confuse them. But homology does. Both are in one piece. On the tyre there are two independent round trips, and in the other space too, one along each ring. The tyre is a closed surface, and so is the sphere. So all homology groups are the same, $\mathbb{Z}$, $\mathbb{Z}^2$ and $\mathbb{Z}$.

[^two]: ![two]
  Two spaces with the same homology.

One sees what is missing. On the tyre the two ways around have something to do with each other. They run crosswise, and together they span the whole surface. The two rings are not aware of the sphere to which they hang.

:::write guess line
How could one say this with numbers? Two round trips cannot be multiplied. What can?
:::

## A width and a height

Numbers can be multiplied, and on a round trip one can measure numbers. Let $f$ and $g$ be two [tables without disagreement][^tables]. We want a product that is again a measurement.

[^tables]: *Recall.* A table has a number for each road, with the opposite sign for the opposite direction. It does not disagree if $f[u, v] + f[v, w] = f[u, w]$ for each field. Such a table is a cocycle of degree one. If $f[v, w] = u(w) - u(v)$ for numbers $u$ at the towns, it comes from clocks. [What can one measure on a round trip?](/read/dev.top.cohomology.universal.a-day-ahead)

The first idea is to multiply the two numbers on each road.

:::pause
Go around a field with the corners $v_0, v_1, v_2$. Let $f$ be $a$ on the first road and $a'$ on the second, and let $g$ be $b$ and $b'$ there. Does the product on each road give a table without disagreement?
+++
No. On the third road $f$ is $a + a'$ and $g$ is $b + b'$, so their product is $(a + a')(b + b')$. The products on the first two roads add up to $a b + a' b'$. What is missing is
$$a b' + a' b.$$
[In the picture][^cross] the whole rectangle belongs to the third road, and the two small ones to the others.
:::

[^cross]: ![cross]
  The third road spans the large rectangle, the first two only the shaded ones.

The product on the roads fails. But what is missing is interesting. Go first $a$ to the right, and then $b'$ up. Then you have [spanned a rectangle][^span] with the area $a b'$. A width was measured on the first road, and a height on the second. An area belongs to a field and not to a road. So let us give up the wish to get a table on the roads, and define
$$(f \cup g)[v_0, v_1, v_2] = f[v_0, v_1] \cdot g[v_1, v_2].$$

[^span]: ![span]
  The width along the front road, the height along the back road.

For this the corners of each field must have an order. Let us agree on a direction for each road, so that the three roads of a field never run in a circle. The front road leaves the first corner, and the back road arrives at the last one.

Now to the tyre. There [the diary][^diary] gave us two tables. On the roads from $i$ to $i + 1$, $i + 2$, $i + 3$ the first one, $f$, has the values $1, 0, 1$ and the second one, $g$, the values $0, 1, 1$. They measure how far one has gone to the right and how far up. For the field $i$, $i + 1$, $i + 3$ the front road counts $1$ to the right and the back road $1$ up. For the field $i$, $i + 2$, $i + 3$ both numbers are $0$. So $f \cup g$ is $1$ on the first kind of fields and $0$ on the second.

[^diary]: ![kinds]
  Two fields make one small parallelogram. The one gets 1, the other 0.

Should they not get a half each? Each is half of a small parallelogram. But single values do not matter, just as single numbers on the roads did not matter before. One must add up over the whole surface. For this give all fields the same sense of going round. Then the fields of the second kind [have a minus sign][^sense], since $i \to i + 2 \to i + 3$ turns the other way. The sum is
$$7 \cdot 1 - 7 \cdot 0 = 7.$$
*Seven small parallelograms make up the tyre, and the product has counted them.*

[^sense]: With these signs the borders of all fourteen fields cancel. So this sum of fields is a cycle of dimension two. [Which round trips go around a hole?](/read/dev.top.simplicial.torus.seven-towns)

## What the clocks do to it

Two tables count as the same measurement if they differ by clocks. If the product shall be worth anything, it must respect this. Let $u$ be numbers at the towns, and change $f$ by their differences. Then the product changes by
$$\bigl(u(v_1) - u(v_0)\bigr) \, g[v_1, v_2].$$
This need not be zero. But look for a table on the roads that explains it. Take $k[v_0, v_1] = u(v_0) \, g[v_0, v_1]$, in the direction of each road. The sum of $k$ around the field is
$$\begin{aligned} & u(v_0)\, g[v_0, v_1] + u(v_1)\, g[v_1, v_2] \\ & \quad - u(v_0)\, g[v_0, v_2], \end{aligned}$$
and $g[v_0, v_2] - g[v_0, v_1] = g[v_1, v_2]$, since $g$ does not disagree. So the sum is exactly the change. *The product changes by a* $\delta k$, *and if one adds up a* $\delta k$ *over a closed surface, each road is counted twice, with opposite signs.* The total remains $7$.

If there are tetrahedra, one must also ask whether $f \cup g$ is a cocycle. Around the four fields of $[v_0, v_1, v_2, v_3]$ it gives, with $f_{01}$ for $f[v_0, v_1]$ and so on,
$$\begin{aligned} & f_{12}\, g_{23} - f_{02}\, g_{23} + f_{01}\, g_{13} - f_{01}\, g_{12} \\ & \quad = - f_{01}\, g_{23} + f_{01}\, g_{23} = 0. \end{aligned}$$
Behind both calculations is one rule, the rule for the derivative of a product, with a sign. It holds in all dimensions.

:::atom top.cohomology.cup | The product of two measurements
Let $K$ be a finite simplicial complex with directions of its edges that order the corners of each simplex. For cochains $f$ of degree $p$ and $g$ of degree $q$ let $f$ take the first $p + 1$ corners and $g$ the last $q + 1$:
$$\begin{aligned} & (f \cup g)[v_0, \dots, v_{p + q}] \\ & \quad = f[v_0, \dots, v_p] \; g[v_p, \dots, v_{p + q}]. \end{aligned}$$
Then $\delta(f \cup g) = \delta f \cup g + (-1)^p f \cup \delta g$. So this gives a product of classes
$$H^p(K) \times H^q(K) \to H^{p + q}(K).$$
It is associative.
:::

So two measurements on roads give a measurement on surfaces, and the clocks have no say in it.

::drills product

::live top-cohomology/own-product

## Which one comes first?

In the definition $f$ was measured on the front road and $g$ on the back road. That was arbitrary. On the tyre $g \cup f$ is $0$ on the first kind of fields and $1$ on the second, and with the signs the sum is $-7$. So does the area of a [parallelogram][^area] change its sign if one exchanges the sides. Is it always so?

[^area]: *Recall.* If the sides of a parallelogram are $(p, q)$ and $(r, s)$, its area with a sign is $p s - q r$, and it changes its sign if the sides are exchanged. In fact the product of $p f + q g$ and $r f + s g$ on the tyre has the total $7 (p s - q r)$.

Compare the two in one field, with the letters from above. They are $a b'$ and $b a'$. Their sum $a b' + a' b$ has already appeared. It was the gap between the products on the roads. So if $h$ is the product on the roads, $h[u, v] = f[u, v] \, g[u, v]$ in the direction of each road, then
$$f \cup g + g \cup f = - \delta h.$$
*What we threw away first is the reason why the order matters only for the sign.*

In every dimension there is such a rule, and the directions of the roads do not matter either.

:::atom top.cohomology.cup | Order and direction
The product of classes does not depend on the directions of the edges. For $x$ in $H^p(K)$ and $y$ in $H^q(K)$
$$y \cup x = (-1)^{p q} \, x \cup y.$$
If $\varphi : L \to K$ is a simplicial map, then $\varphi^*(x \cup y) = \varphi^* x \cup \varphi^* y$.
:::

*Why?* Two choices of directions give two ways to cut a simplex into a front part and a back part. Both only use the faces of this simplex, and there are no holes in it. We have seen that [two such rules agree on classes][^carriers].

[^carriers]: *Recall.* If two chain maps send each simplex into the same small piece without holes, one can build the difference between them step by step. [Does a finer net catch more holes?](/read/dev.top.cohomology.subdivision.finer-net)

## The sphere with two rings

Now the other space. Call it $W$. It consists of the surface of a tetrahedron and two triangles without their inside, and all three have one corner in common. Let $f$ be a table on $W$ without disagreement. On the sphere [it comes from clocks][^sphere]. Give these clocks to the towns of the sphere, and to all other towns the time of the common one. Subtract their differences from $f$. This changes nothing in the class, and now $f$ is zero on all roads of the sphere.

[^sphere]: On the surface of a tetrahedron each round trip is a combination of borders of fields.

But all fields lie on the sphere. So the product of two such tables is zero on every field. *The rings have a length, and the sphere has an area, but the area is not made of these lengths.*

:::atom top.cohomology.torus | The product sees the difference
Let $T$ be the tyre with seven towns. The groups $H_n(T; \mathbb{Z})$ and $H_n(W; \mathbb{Z})$ are isomorphic for all $n$. But in $H^1(T; \mathbb{Q})$ there are $x$ and $y$ with $x \cup y \ne 0$, and in $H^1(W; \mathbb{Q})$ all products $x \cup y$ are $0$. So no isomorphism of the cohomology of $T$ with that of $W$ preserves the product.
:::

This is why one bothers with cohomology, although over a field it is only the dual of homology. Its groups contain nothing new. But [there is a multiplication on them][^ring], and it comes from the space.

[^ring]: The sum of all $H^n(K; R)$ is a ring. Its unit is the function that is $1$ at each corner.

The product also restricts the maps between spaces. If a net on a sphere is mapped to the tyre, the two measurements $x$ and $y$ become measurements on the sphere. There they come from clocks, and so their product is zero in $H^2$. Hence no such map can wrap the sphere around the tyre. In the other direction it is possible.

::problem x.top.cohomology.sphere-torus

## The square

What is the product of a measurement with itself? The rule for the order says $f \cup f = - f \cup f$ on classes in degree one. So twice the square is zero. If one can divide by $2$, the square is zero.

With whole numbers one cannot divide by $2$, but the square is zero all the same. For a number $n$ let $t(n) = \frac{n (n - 1)}{2}$, a whole number again. Then $t(a + b) = t(a) + t(b) + a b$. So with $k[u, v] = t(f[u, v])$, in the direction of each road, we get
$$f \cup f = - \delta k.$$

:::pause
Does it follow that the square of a class of degree one is $0$ for numbers from every ring? Think of numbers modulo $2$.
+++
It does not follow. Modulo $2$ the equation $2 (f \cup f) = 0$ says nothing, and $\frac{n(n - 1)}{2}$ modulo $2$ is not determined by $n$ modulo $2$. For $n = 0$ it is $0$, for $n = 2$ it is $1$.

This is no counterexample yet, only the lack of a proof.
:::

:::atom top.cohomology.false-square | False: the square of a class of degree one is always zero
Take the projective plane with the six towns $0, 1, 2, 3, 4, c$, in this order, and numbers modulo $2$. Let $f$ be $1$ on the [five roads][^five] $01$, $13$, $34$, $4c$, $0c$, and $0$ on all others. Each field has none or two of them on its border, so $f$ does not disagree.

The front road and the back road are both among the five for exactly three fields, $\lbrace 0, 1, 3 \rbrace$, $\lbrace 1, 3, 4 \rbrace$ and $\lbrace 3, 4, c \rbrace$. So the total of $f \cup f$ is $3$, and modulo $2$ this is $1$. The total of any $\delta k$ is $0$, since each road lies on two fields.
:::

[^five]: ![five]
  The projective plane laid flat, with the five roads on which the table is 1. The three marked fields count.

One can see the reason in the plane of the painters. There two lines always meet, and a line also meets each line into which one moves it. On the tyre one can push a ring aside, and then the two do not meet at all. *The square of a table asks how often a line meets itself.* Why a product should count meetings is a question for itself.

::drills square

:::recall guess
Two measurements can be multiplied. The first one is taken along the front road of each field, the second one along the back road. On the tyre the width and the height give an area. In the sphere with two rings the lengths and the area do not know of each other.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The product of two tables on the roads is a table on the fields: the first number along the front road, the second along the back road.
- If one changes a table by clocks, the product changes by a coboundary. So classes can be multiplied.
- In degree one the order matters only for the sign. The difference is explained by the product on the roads.
- Two spaces can have the same homology groups and different products.
- The square of a class of degree one is zero if one can divide by $2$, and also for whole numbers. Modulo $2$ it need not be.
:::

:::write whole-proof proof | The clocks have no say
Let $f$ and $g$ be cocycles of degree one on a finite simplicial complex, with values in a commutative ring, and let $u$ be a function on the corners. Prove that $(f + \delta u) \cup g$ and $f \cup (g + \delta u)$ differ from $f \cup g$ by coboundaries.
+++ hint
Look for a cochain of degree one that is made of $u$ and $g$. There are only two places where $u$ can be evaluated.
+++
The product is linear in both places. So we must show that $\delta u \cup g$ and $f \cup \delta u$ are coboundaries. Let $v_0, v_1, v_2$ be the corners of a triangle in their order.

*The first one.* Let $k[v, w] = u(v)\, g[v, w]$ for each edge in its direction. Then
$$\begin{aligned} (\delta k)[v_0, v_1, v_2] &= u(v_1)\, g[v_1, v_2] \\ & \quad - u(v_0)\, g[v_0, v_2] \\ & \quad + u(v_0)\, g[v_0, v_1]. \end{aligned}$$
Since $\delta g = 0$, we have $g[v_0, v_2] - g[v_0, v_1] = g[v_1, v_2]$. So this is $(u(v_1) - u(v_0)) \, g[v_1, v_2] = (\delta u \cup g)[v_0, v_1, v_2]$.

*The second one.* Let $l[v, w] = f[v, w]\, u(w)$ for each edge in its direction. Then
$$\begin{aligned} (\delta l)[v_0, v_1, v_2] &= f[v_1, v_2]\, u(v_2) \\ & \quad - f[v_0, v_2]\, u(v_2) \\ & \quad + f[v_0, v_1]\, u(v_1). \end{aligned}$$
Since $\delta f = 0$, this is $- f[v_0, v_1] \, (u(v_2) - u(v_1)) = - (f \cup \delta u)[v_0, v_1, v_2]$. So $f \cup \delta u = \delta(- l)$.
:::

## Problems

:::write seven proof | Why seven?
Let $x$ and $y$ be the classes of the whole-number tables on the tyre with seven towns that have the values $1, 0$ and $0, 1$ on the round trips with the sums of steps $(2, -1)$ and $(1, 3)$.

1. Write the classes of $f$ and $g$ as combinations of $x$ and $y$.
2. Calculate $f \cup g$ from $x \cup y$, and find the total of $x \cup y$ over the tyre.
3. Which totals can the product of two classes in $H^1(T; \mathbb{Z})$ have?
+++ hint
The values of $f$ on the two trips are $2$ and $1$.
+++ hint
$x \cup x$ and $y \cup y$ have the total $0$.
+++
1. The values of $f$ on the two trips are the first numbers, $2$ and $1$. Those of $g$ are the second numbers, $-1$ and $3$. So $f = 2x + y$ and $g = -x + 3y$.
2. Squares have the total $0$, and $y \cup x = - x \cup y$. So $f \cup g = 6 \, x \cup y - y \cup x = 7 \, x \cup y$. The total of $f \cup g$ is $7$, so the total of $x \cup y$ is $1$.
3. All whole numbers. For $(p x + q y) \cup (r x + s y)$ the total is $p s - q r$, and $p = n$, $s = 1$, $q = r = 0$ gives $n$. So the seven came only from the choice of $f$ and $g$, which are not a basis of the whole-number classes.
:::

:::write determinant proof | How often a tyre covers a tyre
Let $\varphi : T \to T$ be a simplicial map of the tyre with seven towns to itself. On $H_1(T; \mathbb{Q})$, with some basis, it has a matrix with the determinant $d$. Let $[T]$ be the sum of the fourteen fields with the same sense of going round. Show that $\varphi_* [T] = d \, [T]$.
+++ hint
The only cycles of dimension two are the multiples of $[T]$. So $\varphi_*[T] = m [T]$ for some $m$. Measure both sides with a product.
+++
Each cycle of dimension two is a multiple of $[T]$, and there are no borders of dimension two. So $\varphi_*[T] = m \, [T]$.

Let $x, y$ be the basis of $H^1(T; \mathbb{Q})$ that is dual to the given basis of $H_1$. Then $\varphi^* x$ and $\varphi^* y$ are combinations $p x + q y$ and $r x + s y$, and the matrix of these coefficients is the matrix of $\varphi$ on $H_1$ or its transpose. So $p s - q r = d$. As squares are $0$ and $y \cup x = - x \cup y$,
$$\varphi^*(x \cup y) = \varphi^* x \cup \varphi^* y = d \; x \cup y.$$
Evaluate both sides on $[T]$. On the left we get $(x \cup y)(\varphi_*[T]) = m \, (x \cup y)[T]$, on the right $d \, (x \cup y)[T]$. The number $(x \cup y)[T]$ is not $0$, for otherwise all products of classes of degree one would have the total $0$, but $f \cup g$ has the total $7$. So $m = d$.
:::
