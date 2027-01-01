---
id: dev.lin.wedge.sums.two-ropes
title: When is a sum of planes again a plane?
status: draft
commission: the reading "when-sum-planes-plane" of the inquiry "grassmann" in docs/proposals/levels/designs/grassmann.yaml
mathematics: dev.lin.wedge.sums.two-ropes/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Two ropes pull at a boat, at different points and in different directions. Can one replace them by *one* rope that has the same effect? Here a rope is only a force that pulls along a line. This line may lie anywhere in space, and we do not ask whether one could tie a rope to the boat there.

In [the problems of an earlier page](/read/dev.lin.wedge.two.three-shadows) a force $F$ that pulls at the point $a$ became the product $(1,a)\wedge(0,F)$ in $\Lambda^2\mathbb R^4$. Its six coordinates give the force $F=(p_{01},p_{02},p_{03})$ and the moment $a\times F=(p_{23},-p_{13},p_{12})$. It remembers the line along which the force pulls, and nothing about where on this line the rope is tied.

In mechanics two systems of forces have *the same effect* on a rigid body exactly if their sums agree, both of the forces and of the moments about one fixed point. So several forces are a *sum* of products. And the question is: is this sum again a product, and is it the product of a force?

:::write guess line
Two forces in space pull along two lines that do not meet and are not parallel. Is there one force with the same effect? Always, sometimes, never? Guess.
:::

## In the plane

Begin with a plane, for example a table on which a body can slide. Then points are $(1,a_1,a_2)$, and everything happens in $\Lambda^2\mathbb R^3$. If the lines of the two forces have a common point $a$, move both forces to it. Then
$$\begin{aligned}(1,a)\wedge(0,F)&+(1,a)\wedge(0,G)\\ &=(1,a)\wedge(0,F+G) .\end{aligned}$$
This is one force, or no effect at all if $F+G=0$. If the lines are parallel and different, there is no such point, and one needs another idea.

:::pause
Let $\omega\in\Lambda^2K^3$ be any element that is not $0$. How large is the space of the $x\in K^3$ with $x\wedge\omega=0$? What would these $x$ be, if $\omega$ were a product?
+++
The map $x\mapsto x\wedge\omega$ goes to $\Lambda^3K^3$, and this space has the dimension $1$. So its kernel has at least the dimension $2$. If $\omega=v\wedge w$, the kernel is the plane of $v$ and $w$. We shall see in a moment that it is never larger.
:::

So a plane offers itself. Let $v,w$ be independent with $v\wedge\omega=w\wedge\omega=0$, and complete them to a basis by $u$. Write $\omega=a\,v\wedge w+b\,v\wedge u+c\,w\wedge u$. Then $0=w\wedge\omega=b\,w\wedge v\wedge u$, so $b=0$. In the same way $c=0$. So $\omega=a\,v\wedge w$ with $a\ne0$, and the kernel is exactly the plane of $v$ and $w$. The element $0$ is a product too, $0=0\wedge0$. *Every sum is a product.*

:::atom lin.wedge.last-but-one | One factor less than the dimension
Let $V$ have the dimension $n\ge2$. Then every element of $\Lambda^{n-1}V$ is a product of $n-1$ vectors.
:::

:::pause
Two forces of the same size pull along two parallel lines in opposite directions. Which product is their sum? Is it a force?
+++
$(1,a)\wedge(0,F)-(1,b)\wedge(0,F)=(0,a-b)\wedge(0,F)$. It is a product, but both factors have the first coordinate $0$. There is no point $(1,c)$ in its plane. So it is no force. It turns the body and does not push it, and one calls it a *couple*. One may think of it as a force on the line at infinity.
:::

How does one see in general whether a product $u\wedge v\ne0$ is a force or a couple? Let $u_0$ and $v_0$ be the first coordinates. If they are not both $0$, we may assume $u_0\ne0$, for otherwise we take $v\wedge(-u)$. Then
$$u\wedge v=\frac u{u_0}\wedge(u_0v-v_0u) .$$
The first factor is a point $(1,a)$, and the second one is $(0,F)$ with $F\ne0$. This is one force. If $u_0=v_0=0$, the product is
$$\begin{aligned}&(0,c)\wedge(0,G)\\ &\;=(1,c)\wedge(0,G)-(1,0)\wedge(0,G) ,\end{aligned}$$
a couple, and its total force is $0$. *So a product that is not $0$ is one force if the total force is not $0$, and a couple if it is $0$.*

So on a table every system of forces is one force or one couple, or it has no effect at all.

## In space

The boat needs four dimensions, and now $\Lambda^3K^4$ has the dimension $4$. The argument for the kernel says nothing any more.

:::pause
Is $e_1\wedge e_2+e_3\wedge e_4$ a product of two vectors? Suppose it were $v\wedge w$, and multiply by $v$.
+++
Then $v\wedge\omega=v\wedge v\wedge w=0$. With $v=\sum a_ie_i$ this says
$$\begin{aligned}&a_1\,e_1\wedge e_3\wedge e_4+a_2\,e_2\wedge e_3\wedge e_4\\ &+a_3\,e_3\wedge e_1\wedge e_2\\ &+a_4\,e_4\wedge e_1\wedge e_2=0 .\end{aligned}$$
These four products are independent. So $v=0$, and then $\omega=0$, which is false.
:::

How rare are the products? Over the field with two elements one can count. The space $\Lambda^2K^4$ has $2^6=64$ elements, so $63$ without $0$.

:::pause
How many planes, subspaces of dimension $2$, does $K^4$ have over the field with two elements? How many products belong to each plane?
+++
There are $15$ vectors that are not $0$, so $15\cdot14$ ordered pairs of independent ones. Each plane has three vectors that are not $0$, so $3\cdot2$ ordered bases. This gives $\frac{15\cdot14}6=35$ planes. The only determinant that is not $0$ is $1$, so all six bases have the same product.
:::

*Thirty-five of the $63$ elements are planes.* [The other $28$][^squares] are no products.

[^squares]: ![squares]
  The $64$ elements of $\Lambda^2K^4$ over the field with two elements. A row stands for $p_{12},p_{13},p_{14}$, a column for $p_{34},p_{24},p_{23}$. Full squares: planes. The empty square in the corner is $0$.

::live lin-wedge/thirty-five

::drills products

## One equation

How does one see whether six numbers belong to a plane? Put them into a table with $p_{ji}=-p_{ij}$ and zeros on the diagonal. If $\omega=v\wedge w$, then $p_{ij}=v_iw_j-v_jw_i$. So the row $i$ of the table is the vector $v_iw-w_iv$. *All rows lie in the plane.* So if there is a plane, any two independent rows must span it.

:::pause
Let $p_{12}\ne0$, and let $u_1=(0,p_{12},p_{13},p_{14})$ and $u_2=(-p_{12},0,p_{23},p_{24})$ be the first two rows. Calculate all six coordinates of $u_1\wedge u_2$. When is it a multiple of $\omega$?
+++
The coordinates at $12$, $13$, $14$, $23$, $24$ are $p_{12}$ times $p_{12},p_{13},p_{14},p_{23},p_{24}$. The one at $34$ is $p_{13}p_{24}-p_{14}p_{23}$, and it should be $p_{12}p_{34}$.
:::

Five coordinates fit by themselves. Only the last one can go wrong.

:::atom lin.wedge.plane-test | When is it a single product?
Let $\omega=\sum_{i<j}p_{ij}\,e_i\wedge e_j$ in $\Lambda^2K^n$. It is a product of two vectors exactly if
$$p_{ij}p_{kl}-p_{ik}p_{jl}+p_{il}p_{jk}=0$$
for all $i<j<k<l$. If $1+1\ne0$ in $K$, this says the same as $\omega\wedge\omega=0$.
:::

For $n=4$ there is only one equation,
$$p_{12}p_{34}-p_{13}p_{24}+p_{14}p_{23}=0 .$$
It is called the *Plücker relation*. For more dimensions one uses the two rows in the same way.

The product of two *elements* of $\Lambda^2$ is what one thinks: one [writes the factors one after the other](/atom/lin.wedge.algebra), and extends this linearly. One must only be careful with the order. To bring two vectors past two others takes four exchanges, so $\omega\wedge\eta=\eta\wedge\omega$, without a sign.

:::write square proof | The square
Calculate $\omega\wedge\omega$ for $n=4$. What does it say over the field with two elements?
+++
Two products $e_i\wedge e_j$ and $e_k\wedge e_l$ give something different from $0$ only if the four indices are different. So
$$\begin{aligned}\omega\wedge\omega=2\,(&p_{12}p_{34}-p_{13}p_{24}\\ &+p_{14}p_{23})\;e_1\wedge e_2\wedge e_3\wedge e_4 .\end{aligned}$$
The $2$ comes from the two orders. The minus sign comes from $e_1\wedge e_3\wedge e_2\wedge e_4$.

Over the field with two elements $2=0$. So $\omega\wedge\omega=0$ for *every* $\omega$, and this equation says nothing. The one without the $2$ still decides.
:::

Now back to the boat. With the coordinates $0,1,2,3$ let $F=(p_{01},p_{02},p_{03})$ be the sum of the forces and $M=(p_{23},-p_{13},p_{12})$ the sum of the moments.

:::pause
What does the equation say about $F$ and $M$? When can one force replace a system of forces?
+++
$p_{01}p_{23}-p_{02}p_{13}+p_{03}p_{12}=F\cdot M$. So the sum is a product exactly if $F$ is perpendicular to $M$. If besides $F\ne0$, it is one force, as we saw in the plane. If $F=0$ and $M\ne0$, it is a couple.
:::

::live lin-wedge/forces

For one force $M=a\times F$ is always perpendicular to $F$. For two forces we get something from both. Let $\alpha$ and $\beta$ be the two products. As $\alpha\wedge\alpha=\beta\wedge\beta=0$,
$$(\alpha+\beta)\wedge(\alpha+\beta)=2\,\alpha\wedge\beta .$$

:::recall guess
Never. $\alpha\wedge\beta$ is a product of four vectors, two from each plane. It is $0$ exactly if the two planes in $\mathbb R^4$ have a common vector that is not $0$. For the lines this means that they meet or are parallel or equal. *So two forces on skew lines can never be replaced by one.*
:::

::drills equation

## Lines as points

We have found a sentence on geometry on the way. Write a point $(x,y,z)$ as the vector $(1,x,y,z)$, or as any multiple of it other than $0$. So each point of space is a line through $0$ in $K^4$. The lines whose vectors begin with $0$ are left over. They are the *points at infinity*, one for each direction, [as for the plane](/read/dev.geo.infinity.height.two-rails). A line in space together with its point at infinity is then a plane in $K^4$.

- To each line in space belong six numbers, not all $0$, up to a common factor. They satisfy one equation of degree two.
- Conversely six numbers that satisfy it and are not all $0$ come from exactly one line, perhaps one that lies at infinity.
- Two lines with the products $\alpha$ and $\beta$ have a common point, perhaps at infinity, exactly if $\alpha\wedge\beta=0$. For a fixed $\alpha$ this is a *linear* equation for $\beta$.

So a line in space is a point in a space of five dimensions, on a surface of degree two with four dimensions. [One can calculate with lines as with points.](/read/dev.lin.wedge.four.edges-of-a-cube)

::drills lines

## How many forces are enough?

Many ropes pull at the boat. If one cannot do with one, how many does one need?

The two rows that we used for the test do more. In general let $p_{12}\ne0$, and look at
$$\omega'=\omega-\frac1{p_{12}}\,u_1\wedge u_2 .$$

:::write shortest proof | Take away one plane
Let $\omega\in\Lambda^2K^n$ with $p_{12}\ne0$. Show that $\omega'$ contains neither $e_1$ nor $e_2$. Conclude that $\omega$ is a sum of at most $\frac n2$ products.
+++ hint
Which coordinates of $u_1\wedge u_2$ do you know already?
+++
As above, the coordinate of $u_1\wedge u_2$ at $1j$ is $p_{12}p_{1j}$, and at $2j$ it is $p_{12}p_{2j}$. So in $\omega'$ all coordinates with an index $1$ or $2$ are $0$. This means that $\omega'\in\Lambda^2K^{n-2}$, for the space of $e_3,\dots,e_n$. If $\omega'\ne0$, renumber and go on. Each step uses up two dimensions.
:::

This is elimination, but for two rows and two columns at a time. The vectors that one gets are even independent: $u_1$ contains $e_2$ and not $e_1$, $u_2$ contains $e_1$ and not $e_2$, and all later ones contain neither.

:::atom lin.wedge.shortest | The shortest form
Let $V$ be a vector space of finite dimension and $\omega\in\Lambda^2V$. There are independent vectors with
$$\begin{aligned}\omega=v_1\wedge v_2&+v_3\wedge v_4\\ &+\dots+v_{2r-1}\wedge v_{2r} .\end{aligned}$$
The rows of the table of coordinates span the same subspace as $v_1,\dots,v_{2r}$. So $r$ depends only on $\omega$, and the table has the rank $2r$.
:::

No other sum is shorter, even if its vectors are dependent. For let $\omega$ be a sum of $s$ products $a\wedge b$. The row $i$ of the table is the sum of the vectors $a_ib-b_ia$. So all rows are combinations of the $2s$ factors, the rank $2r$ is at most $2s$, and $r\le s$.

:::pause
How many ropes are enough for the boat?
+++
In $\mathbb R^4$ one has $r\le2$. So any system of forces in space is a sum of at most two products. If both are forces, two ropes are enough. If one of them is a couple, write the system in another way:
$$\begin{aligned}&(1,a)\wedge(0,F)+(0,c)\wedge(0,G)\\ &\;=(1,a)\wedge(0,F-G)\\ &\quad\;+(1,a+c)\wedge(0,G) .\end{aligned}$$
Multiply out to check it. These are two forces, $F-G$ at the point $a$ and $G$ at the point $a+c$. A single couple is the case $F=0$. And both products cannot be couples, for then the total force would be $0$, and the sum would lie in $\Lambda^2$ of a space of dimension $3$, where everything is one product. *So two ropes are always enough.*
:::

::drills shortest

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $V$ has the dimension $n\ge2$, every element of $\Lambda^{n-1}V$ is a product. In $\Lambda^2K^4$ this is false: $e_1\wedge e_2+e_3\wedge e_4$ is none.
- One equation decides for four dimensions, $p_{12}p_{34}-p_{13}p_{24}+p_{14}p_{23}=0$. If it holds and $p_{ij}\ne0$, the rows $i$ and $j$ of the table span the plane.
- Every element of $\Lambda^2V$ is a sum of $r$ products of $2r$ independent vectors, where $2r$ is the rank of the table. No sum with fewer products is possible.
- Lines in space are the points of a surface of degree two. Two lines meet, perhaps at infinity, exactly if their product is $0$.
- A system of forces is one force exactly if the total force is not $0$ and is perpendicular to the total moment.
:::

## Problems

::problem x.lin.wedge.ten-ways

:::write axis proof | The axis of a system of forces
Let $\omega$ be a system of forces with the total force $F\ne0$ and the total moment $M$.

1. If all points are shifted by $c$, so that $a$ becomes $a-c$, the total moment becomes $M-c\times F$. Why?
2. Show that there is a $c$ for which the new moment is a multiple of $F$, and that these $c$ form a line.
3. Conclude that every system with $F\ne0$ has the same effect as one force on a line and a moment that is a multiple of $F$. *A corkscrew.* When is this moment $0$, so that one force is enough?
+++ hint
Split $M$ into a part along $F$ and a part $M'$ perpendicular to $F$. Try $c$ perpendicular to $F$. The formula $(F\times M')\times F=|F|^2M'$ holds for $M'$ perpendicular to $F$.
+++
1. $M$ is the sum of the $a_i\times F_i$, and $\sum(a_i-c)\times F_i=M-c\times F$.

2. The vector $c\times F$ is always perpendicular to $F$. So one can only change $M'$, and one needs $c\times F=M'$. The formula gives one solution, $c=\frac{F\times M'}{|F|^2}$. Two solutions differ by a $d$ with $d\times F=0$, that is, by a multiple of $F$. So they form a line in the direction of $F$.

3. Measured from a point $c$ of this line, the system has the force $F$ and a moment $sF$. So it has the same effect as the force $F$ at $c$ together with the moment $sF$. For $s\ne0$ this moment is a couple in a plane perpendicular to $F$. It is $0$ exactly if $s=0$. As $M\cdot F=s|F|^2$, this is the condition $F\cdot M=0$ from above.
:::
