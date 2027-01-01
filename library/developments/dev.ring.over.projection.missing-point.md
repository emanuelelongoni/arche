---
id: dev.ring.over.projection.missing-point
title: When does a shadow cover the whole line?
status: draft
commission: the reading "what-integral-element" of the inquiry "integral" in docs/proposals/levels/designs/integral.yaml
mathematics: dev.ring.over.projection.missing-point/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take the curve $xy=1$ and move each of its points straight up or down until it meets the horizontal axis. [We call this its shadow][^hyper], as if light fell along these lines. The point $(x,\frac1x)$ has the shadow $x$. So the shadow covers the whole line, except for one point: over $x=0$ there is nothing.

[^hyper]: ![hyper]
  The rays of light fall parallel to the vertical axis. Every point of the line is a shadow, except $0$.

:::write guess line
Turn the lamp a little, so that the light falls at a slant. How many points of the line are no shadow now, if complex points count too? Guess.
:::

## Where does the point go?

Let us look at the place where the point is missing. For $x=\frac1{10}$ the point has the height $10$, for $x=\frac1{1000}$ the height $1000$. If $x$ goes to $0$ from the right, the point rises without end, and if $x$ goes to $0$ from the left, it falls without end. And over $x=0$ there is no point, for there the equation would say $0=1$.

Can one see this from the equation? Take the equation of any curve and sort it by the powers of $y$:
$$a_0(x)\,y^n+a_1(x)\,y^{n-1}+\dots+a_n(x)=0 .$$
For a fixed $x$ this is an equation for $y$ alone. For the hyperbola it is $x\cdot y-1=0$, and the first coefficient $a_0(x)=x$ becomes $0$ at the bad place.

:::pause
Take $xy^2-y+1=0$. How many complex points lie over $x=\frac29$, and how many over $x=0$? What happens to the others when $x$ goes to $0$?
+++
For $x=\frac29$ the equation $2y^2-9y+9=0$ has the two roots $3$ and $\frac32$. For $x=0$ only $-y+1=0$ is left, with the one root $1$.

Let $x\ne0$, and let $y_1,y_2$ be the two roots, the same one twice if it is a double root. Their product is $\frac1x$, and their sum is $\frac1x$ too. So $\frac1{y_1}+\frac1{y_2}=1$. The product becomes very large, so at least one root does. Then the other one is near $1$. The large one runs away.
:::

::live ring-over/runaway

The picture shows only real points. Together with the complex ones there are two points over each $x$ other than $0$ and $\frac14$. Over $x=\frac14$ the two have come together, for there the root $2$ counts twice. Over $x=0$ one of the two is lost. For the hyperbola the only point was lost. In both cases a root can run away because the first coefficient becomes $0$.

:::write bounded proof | A constant in front keeps the roots at home
Let $y^n+a_1(x)y^{n-1}+\dots+a_n(x)=0$ with polynomials $a_i$ and the coefficient $1$ in front. Let $x$ stay in a bounded part of the complex plane. Show that $y$ stays bounded too.
+++ hint
If $|y|>1$, divide by $y^{n-1}$.
+++
Let $|y|>1$. Dividing by $y^{n-1}$ one gets
$$y=-a_1(x)-\frac{a_2(x)}y-\dots-\frac{a_n(x)}{y^{n-1}} .$$
So $|y|\le|a_1(x)|+\dots+|a_n(x)|$. On a bounded set polynomials are bounded. And if $|y|\le1$, there is nothing to show.
:::

The converse holds as well.

:::atom ring.over.bounded | Monic means that no solution runs away
Let $f=a_0(x)y^n+\dots+a_n(x)$ be a complex polynomial with $n\ge1$ and $a_0\ne0$, and let no number $x$ be a zero of all $a_i$. The following say the same.

- $a_0$ is a constant.
- For some polynomial $g(x,y)$ the product $gf$ has the form $y^m+b_1(x)y^{m-1}+\dots+b_m(x)$.
- If $x$ stays bounded on the curve $f=0$, then $y$ stays bounded.
:::

The condition on the zeros excludes curves like $x\,(y-1)=0$, to which the whole line over $x=0$ belongs. The second line follows from the first one, if one divides by the constant $a_0$. And it implies the third one, as we have just seen.

:::pause
Why does the third line imply the first one? Think of the coefficients as sums of products of roots.
+++
For $a_0(x)\ne0$ the quotient $\frac{a_i(x)}{a_0(x)}$ is, up to its sign, [the sum of the products of $i$ roots](/read/dev.fld.equation.symmetric.whole-sums). If the roots stay bounded, so do these quotients. But if $a_0(x_0)=0$, then some $a_i(x_0)$ is not $0$, and near $x_0$ this quotient becomes as large as one likes. So $a_0$ has no zero at all. A complex polynomial without a zero is a constant.
:::

::drills runaway

## A word for it

An equation with the first coefficient $1$ is called *monic*. We have met such equations [with integers as coefficients](/read/dev.nt.whole.powers.which-numbers-are-whole). There a number was called whole if it satisfies such an equation. Here the coefficients are polynomials in $x$. The definition is the same for all rings.

:::atom ring.comm.integral | Integral elements
Let $A\subseteq B$ be commutative rings with the same $1$. For $b\in B$ the following say the same. In this case $b$ is called *integral* over $A$.

- $b^n+a_1b^{n-1}+\dots+a_n=0$ for some $n\ge1$ and $a_1,\dots,a_n\in A$.
- There are finitely many powers of $b$ such that every polynomial in $b$ with coefficients in $A$ is a combination of these powers, with coefficients in $A$.
- There is a ring $C$ with $b\in C$ and $A\subseteq C\subseteq B$, and there are finitely many elements $c_1,\dots,c_m$ of $C$, such that every element of $C$ is a combination of $c_1,\dots,c_m$ with coefficients in $A$.
:::

For example let $b^2=x$ with an $x\in A$. Then $1$ and $b$ are enough, for $b^3=xb$, $b^4=x^2$ and so on. In general the monic equation replaces $b^n$ by lower powers. That is why the first line implies the second one. The way back from the third line is [a small trick with a determinant](/atom/ring.comm.integral).

$B$ is called *integral over* $A$ if all its elements are. It is enough to know this for generators. If $b$ and $c$ satisfy monic equations of the degrees $n$ and $m$, then all polynomials in $b$ and $c$ are combinations of the $nm$ products $b^ic^j$ with $i<n$ and $j<m$. This also shows: if finitely many integral elements generate $B$ as a ring over $A$, then all of $B$ consists of the combinations of finitely many elements. And by the third line [sums and products of integral elements are integral](/read/dev.nt.whole.powers.which-numbers-are-whole).

For a curve let $K$ be a field, for example $\mathbb C$, and $A=K[x]$. Let $B$ be the ring of the polynomials in $x$ and $y$, where two of them count as equal if their difference is a multiple of $f$. We assume that $x$ alone satisfies no equation in $B$. Then $A\subseteq B$. For the hyperbola $B=K[x,\frac1x]$, and $\frac1x$ is not integral over $K[x]$: multiply a monic equation for $\frac1x$ by $x^n$ and put $x=0$. This gives $1=0$.

:::pause
In which cases is $y$ integral over $K[x]$?

- $y^2=x^3$
- $x^2y=1+y$
- $x^2+y^2=1$
- $x+xy=y^2+1$
+++
In all except the second one. Up to the sign these three are monic in $y$. The second equation is $(x^2-1)y=1$. If $y$ satisfied a monic equation of degree $n$, multiply it by $(x^2-1)^n$. Everywhere $(x^2-1)y$ can be replaced by $1$, and an equation between polynomials in $x$ is left. For $x=1$ it says $1=0$. Over $\mathbb C$ one also sees it: $y$ runs away near $x=1$ and $x=-1$.
:::

::drills integral

## Many coordinates

In this section let every polynomial over $K$ that is not constant have a root in $K$, as over $\mathbb C$. Then with one monic equation for $y$ it is clear that over every $x$ there is a point. But a point can have many coordinates. Say that $y$ and $z$ satisfy a monic equation each, and that there are other equations between them. For a given $x$ each coordinate has finitely many possible values. Is there always a choice that satisfies *all* equations?

:::pause
Try $y^2=x$, $z^2=x$ and $yz=1$. Over which $x$ is there a point?
+++
From $y^2z^2=x^2$ and $yz=1$ follows $x^2=1$. So there are points only over $x=1$ and $x=-1$, for example $y=z=1$ over $1$, and $y=i$, $z=-i$ over $-1$, where $i^2=-1$. (If $1+1=0$ in $K$, both are the same $x$.)
:::

Here $x$ is not free. An equation for $x$ alone follows from the others. This is the only thing that can go wrong.

:::atom ring.over.point-above | Every point has a point above it
Let $A\subseteq B$ be commutative rings with the same $1\ne0$, let $B$ consist of the combinations of $n$ elements with coefficients in $A$, and let $\mathfrak m$ be a maximal ideal of $A$. Then there is a maximal ideal $\mathfrak n$ of $B$ with $\mathfrak n\cap A=\mathfrak m$, and there are at most $n$ of them.
:::

What has this to do with our question? Let $A=K[x]$, and let $B$ be generated by $y$ and $z$ with their equations. The condition $A\subseteq B$ says that no equation for $x$ alone follows. And with monic equations for $y$ and $z$ there is a finite list. If $y^2$ and $z^2$ can be replaced, the products $1,y,z,yz$ are enough. The functions that are $0$ at a point [form a maximal ideal](/read/dev.ring.points.functions.a-space-from-its-ring). For the point $a$ of the line this is $\mathfrak m=(x-a)$. The theorem gives a maximal ideal $\mathfrak n$ above it, and [it belongs to a point][^point] if every polynomial over $K$ that is not constant has a root in $K$.

[^point]: Calculate in the field $B/\mathfrak n$. There $x=a$, so $y$ satisfies a monic equation with coefficients in $K$. Over $K$ it is a product of factors $y-r$, and in a field one factor is $0$. So $y$ is a number $r$ of $K$, and in the same way $z$ is a number $s$. All equations of $B$ hold for $(a,r,s)$, and $\mathfrak n$ consists of what is $0$ at this point. Over $\mathbb R$ this can fail. For $y^2=x$ and $a=-1$ there is a maximal ideal above, but no real point.

:::write above proof | A missing point would give 1 = 0
Let $B$ consist of the combinations $a_1b_1+a_2b_2$ with $a_i\in A$. Suppose that the ideal that $\mathfrak m$ generates in $B$ is all of $B$. Find a contradiction.
+++ hint
Then $b_1$ and $b_2$ are combinations of $b_1$ and $b_2$ with coefficients in $\mathfrak m$. Write this as a matrix equation.
+++
Every element of $B$ is a sum of products $mb$ with $m\in\mathfrak m$ and $b\in B$. Writing each $b$ as a combination of $b_1$ and $b_2$, one gets $b_i=m_{i1}b_1+m_{i2}b_2$ with $m_{ij}\in\mathfrak m$. This says
$$\begin{pmatrix}1-m_{11}&-m_{12}\\-m_{21}&1-m_{22}\end{pmatrix}\begin{pmatrix}b_1\\b_2\end{pmatrix}=0 .$$
Multiply from the left by the matrix with the rows $(1-m_{22},\,m_{12})$ and $(m_{21},\,1-m_{11})$. The product of the two matrices has the determinant $d$ on the diagonal and $0$ elsewhere. So $db_1=db_2=0$. So $dB=0$, and $d=d\cdot1=0$.

But multiplied out, $d=1-m$ with an $m\in\mathfrak m$. So $1=m\in\mathfrak m$, and this is wrong for a maximal ideal.
:::

With $n$ generators nothing changes except the size of the matrix. So the ideal that $\mathfrak m$ generates in $B$ is never all of $B$. Modulo this ideal $B$ has finite dimension over $A/\mathfrak m$. So among the proper ideals that contain it take one whose image there has the largest possible dimension. A larger ideal would have an image of larger dimension, so this one is a maximal ideal $\mathfrak n$ of $B$, and it contains $\mathfrak m$. Then $\mathfrak n\cap A$ contains $\mathfrak m$ and not $1$. As $\mathfrak m$ is maximal, $\mathfrak n\cap A=\mathfrak m$.

:::write count proof | Not more than n
Let $\mathfrak n_1,\dots,\mathfrak n_r$ be different maximal ideals of $B$ above $\mathfrak m$, and let $B$ consist of the combinations of $n$ elements. Show that $r\le n$.
+++ hint
The Chinese remainder theorem says that there is an element of $B$ with prescribed remainders modulo all $\mathfrak n_i$. Compare dimensions over the field $A/\mathfrak m$.
+++
By [the Chinese remainder theorem](/read/dev.ring.crt.family.many-ideals) the map from $B$ to the product of the fields $B/\mathfrak n_i$ is surjective. Each of these fields contains $A/\mathfrak m$, so the product has at least the dimension $r$ over $A/\mathfrak m$. But it is spanned by the images of the $n$ elements. So $r\le n$.
:::

There can be fewer than $n$, if roots come together. For $y^2=x$ there are two complex points over each $x\ne0$ and one over $0$.

::drills above

## Turn the lamp

Back to the hyperbola. Light that falls at a slant sends the point $(x,y)$ to $u=x-cy$ with a fixed $c\ne0$. Then $x=u+cy$, and the equation becomes
$$(u+cy)\,y-1=c\,y^2+uy-1=0 .$$
The first coefficient is the constant $c$. We may divide by it, and the equation is monic. So every $u$ is a shadow.

:::recall guess
After the smallest turn *no* point is missing any more. Over every complex $u$ there are one or two points of the hyperbola.
:::

::live ring-over/shadow

:::pause
The tool shows real points. For $c=-1$ some real $u$ have no real point above them. Which ones? Where are their points?
+++
$-y^2+uy-1=0$ has the discriminant $u^2-4$. For $|u|<2$ there is no real root. The two points are there, but their coordinates are not real.
:::

What have the bad directions in common? Take a curve $f=0$ of degree $n$ and insert $x=u+cy$. The power $y^n$ comes only from the terms of degree $n$. If $F$ is the sum of these terms, then the coefficient of $y^n$ is $F(c,1)$. So all is well if $F(c,1)\ne0$. We call $c$ *bad* if $F(c,1)=0$. Then a point *may* be missing, but it need not. *At most $n$ numbers $c$ are bad.* For the hyperbola $F=xy$, and only $c=0$ is bad. The horizontal direction $(1,0)$ is not of the form $(c,1)$. For it one takes the shadow on the vertical axis, $u=y$, and it is bad if $F(1,0)=0$. For the hyperbola it is, and again $0$ is missing. With this direction too [there are at most $n$ bad ones][^horizontal]. [For the hyperbola the two bad directions are the directions of the two axes, along which its arms go to infinity][^asymptotes].

[^horizontal]: $F(1,0)$ is the coefficient of $x^n$. If it is $0$, then $F(c,1)$ has at most the degree $n-1$ in $c$, so at most $n-1$ numbers $c$ are bad.

[^asymptotes]: ![asymptotes]
  The arms of the hyperbola go to infinity along the two axes. If the rays of light fall along one of them, take the shadow on the other one. The shadow of the far end of an arm comes nearer and nearer to one point, and this point is missing.

Turning the lamp is a method, not a trick for one curve. [It works in all dimensions](/read/dev.ring.zeros.turn.free-coordinates).

## Is it enough that no point is missing?

If $B$ is integral over $A$, [no maximal ideal of $A$ is missing][^all], even if $B$ needs infinitely many generators. Does the converse hold?

:::pause no
"If over every $x$ there is exactly one point, then $y$ is integral over $K[x]$." Is this right? You may take a curve and one more point.
+++
No. Take the hyperbola and [put the point $(0,0)$ in by hand][^patched]. The equations are $x(xy-1)=0$ and $y(xy-1)=0$. Over every $x$ lies exactly one point. [The same holds for all maximal ideals of $K[x]$][^residue]. But both equations hold for $y=\frac1x$. So a monic equation for $y$ over $K[x]$ would hold for $\frac1x$ too, and we know that there is none. So $y$ is not integral. Over $\mathbb C$ one sees the reason: near $x=0$ the points still run away.
:::

[^all]: Suppose that $\mathfrak m$ generates all of $B$. Then $1=m_1b_1+\dots+m_kb_k$ with $m_i\in\mathfrak m$. The finitely many $b_i$ are integral, so the ring that they generate over $A$ consists of the combinations of finitely many elements. In this ring $\mathfrak m$ generates $1$ too, and the determinant above excludes this. So $\mathfrak m$ generates a proper ideal of $B$. It lies in a maximal ideal $\mathfrak n$, and $\mathfrak n\cap A=\mathfrak m$ as before.

[^residue]: Let $\mathfrak m$ be a maximal ideal of $K[x]$ and $a$ the class of $x$ in the field $L=K[x]/\mathfrak m$. Let $b=0$ if $a=0$, and $b=\frac1a$ otherwise. Then $(a,b)$ satisfies both equations. Inserting it maps the ring of the two equations onto $L$, and what goes to $0$ is a maximal ideal above $\mathfrak m$. It is the only one. For modulo any maximal ideal above $\mathfrak m$ both equations hold, so there too the class of $y$ is $0$ if $a=0$, and $\frac1a$ otherwise.

[^patched]: ![patched]
  Over every $x$ lies exactly one point. Still the curve runs away on both sides of $0$.

For the hyperbola with this additional point one sees it: one has to know more than how many points lie above each point. One has to know that nothing runs away. For one complex equation as in the theorem on bounded solutions, *$y$ is integral exactly if nothing runs away*. Then there are also only finitely many points above each point.

There are two more places where integral elements appear by themselves. [Some fractions](/read/dev.ring.over.closed.slope-at-the-tip) are integral over the ring of a curve and do not belong to it. And if a finite group acts by linear transformations of the coordinates, [every polynomial is integral over the ones that do not change](/read/dev.ring.over.orbits.same-numbers).

::drills turn

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Over $\mathbb C$ a root runs to infinity where the first coefficient becomes $0$ and some other coefficient does not. If the first coefficient is $1$, nothing runs away.
- $b$ is integral over $A$ if it satisfies a monic equation with coefficients in $A$. For generators this is enough.
- Let $A\subseteq B$ be commutative rings with the same $1$. If $B$ is generated by $n$ elements as a module over $A$, then above every maximal ideal of $A$ there is at least one of $B$, and there are at most $n$.
- A curve of degree $n\ge1$ has at most $n$ bad directions of projection. Over $\mathbb C$ all others miss nothing.
- One point over every point is not enough for integral.
:::

## Problems

::problem x.ring.over.directions

:::write parabola proof | A parabola and a parallel light
Let $C$ be the curve $y=x^2$ over the complex numbers.

1. Which $c$ are bad for the projection $u=x-cy$? Is a point missing there? Does one run away?
2. Why is the projection to the axis $u=y$ good, and how many points lie above each point?
3. Is there a curve $f=0$ of degree $n\ge1$ for which no $c$ is bad?
+++ hint
For the third part ask which polynomials $F(X,1)$ have no root.
+++
1. $F=x^2$ or $-x^2$, so $F(c,1)=0$ only for $c=0$. This is the light in the direction of the axis of the parabola. The equation is $y-u^2=0$. It is monic in $y$, but its degree is $1$ and not $2$. No point is missing, and none runs away. For $c=0$ there is exactly one point over *every* $u$. For $c\ne0$ the equation $c^2y^2+(2cu-1)y+u^2=0$ has the discriminant $1-4cu$, so there are two different points over each $u$ except $u=\frac1{4c}$, where there is one. The light with $c=0$ shows that $F(c,1)\ne0$, which is sufficient for an integral $y$, is not necessary.

2. $x^2-u=0$ is monic in $x$. Above $u\ne0$ lie two points, above $0$ one.

3. Yes. $F(X,1)$ has no root over $\mathbb C$ exactly if it is a constant that is not $0$, so if $F=ay^n$. An example is $x=y^2$: from $u+cy=y^2$ one gets a monic equation for every $c$.
:::
