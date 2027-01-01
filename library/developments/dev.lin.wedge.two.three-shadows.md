---
id: dev.lin.wedge.two.three-shadows
title: What does a product of two vectors remember?
status: draft
commission: the reading "what-product-vectors-remember" of the inquiry "grassmann" in docs/proposals/levels/designs/grassmann.yaml
mathematics: dev.lin.wedge.two.three-shadows/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Hold a flat sheet of paper in a room. Light falls on it straight from above, and it has a shadow on the floor. Then light comes straight from the front, and there is a shadow on the back wall. Then it comes straight from the side. [The three shadows][^room] have the areas $2$, $3$ and $6$.

[^room]: ![room]
  A sheet in a corner of a room. Its shadows are $p_{12}=2$ on the floor, $p_{13}=3$ on the left wall and $p_{23}=6$ on the right wall.

:::write guess line
How large is the sheet? Nobody has told you its shape. And how many shadows would one need in a space with four directions? Guess.
:::

The shape does not matter. If one square centimetre of the sheet has a shadow of half a square centimetre, then so has every other square centimetre of the sheet, for the shadow comes from the plane of the sheet by one linear map, if one takes a point of the sheet and its shadow as the two origins. In each of the two planes choose axes of length $1$ that are perpendicular to each other. In these coordinates the map is a matrix with two rows and two columns, and it multiplies the areas of all parallelograms by the absolute value of its determinant, and so those of all triangles. A figure with straight edges is made of triangles. For a sheet with curved edges we suppose that such figures inside it and around it can be chosen with areas that differ as little as one likes. Then the areas of their shadows differ by the same factor times this, and the shadow of the sheet lies between them. So let us take the simplest shape, a parallelogram with the sides $v$ and $w$.

## The numbers of a parallelogram

Let $v=(v_1,v_2,v_3)$ and $w=(w_1,w_2,w_3)$. For the shadow on the floor one forgets the third coordinate. What is left is a parallelogram in the plane, and [its area with a sign](/read/dev.lin.det.sign.two-squares) is $v_1w_2-v_2w_1$. In the same way with the two walls. So the shadows are the numbers
$$p_{ij}=v_iw_j-v_jw_i$$
for $i<j$, up to their signs.

:::pause
Take $v=(1,2,0)$ and $w=(0,2,3)$. Calculate $p_{12}$, $p_{13}$ and $p_{23}$. Then calculate the area of the parallelogram itself, from $|v|$, $|w|$ and the angle between them.
+++
$p_{12}=2$, $p_{13}=3$ and $p_{23}=6$. These are our shadows.

The area is $|v|\,|w|\sin\alpha$, and $|v||w|\cos\alpha=v\cdot w$. So its square is $|v|^2|w|^2-(v\cdot w)^2=5\cdot13-4^2=49$. The area is $7$. And $2^2+3^2+6^2=49$.
:::

So for this parallelogram, [as for every one in space](/read/dev.lin.det.clever.seventy-seven-years), the squares of the shadows add up to the square of the area, as in the theorem of Pythagoras for lengths. Is it so in every dimension? One has to compare
$$\begin{aligned}&|v|^2|w|^2-(v\cdot w)^2\\&\text{with}\quad\sum_{i<j}(v_iw_j-v_jw_i)^2 .\end{aligned}$$

:::write pythagoras proof | Pythagoras for areas
Let $v,w\in\mathbb R^n$. Show that the two sides are equal. Is there a way without multiplying everything out?
+++ hint
Write $v$ and $w$ as the two rows of a matrix $A$. What are the entries of $AA^{\mathsf T}$?
+++
The entries of $AA^{\mathsf T}$ are $v\cdot v$, $v\cdot w$ and $w\cdot w$. So its determinant is the left side. By [the formula of Cauchy and Binet](/read/dev.lin.det.clever.seventy-seven-years) it is the sum of $(\det A_S)^2$ over all choices $S$ of two columns $i<j$, and $\det A_S=v_iw_j-v_jw_i$.

One can also multiply out. On the right $v_i^2w_j^2$ occurs once for each $i\ne j$, and $-2v_iw_iv_jw_j$ once for each $i<j$. This is what remains on the left, because the terms $v_i^2w_i^2$ cancel.
:::

:::recall guess
The sheet has the area $\sqrt{4+9+36}=7$. In four dimensions there are six pairs of directions, so there are *six* shadows, and their squares add up to the square of the area as well. One needs all six, if the same shadows are to be enough for every sheet: the shadows of the rectangle with the sides $e_i$ and $te_j$, $t>0$, are $0$ on the five planes other than that of $i$ and $j$, whatever its area $t$ is.
:::

::live lin-wedge/shadows

The equation
$$\begin{aligned}&|v|^2|w|^2-(v\cdot w)^2\\&=\sum_{i<j}(v_iw_j-v_jw_i)^2\end{aligned}$$
has a second meaning. A sum of squares is not negative. So $(v\cdot w)^2$ is never larger than $|v|^2|w|^2$. This is the inequality of Cauchy and Schwarz. Here we see what is missing for equality: *the square of an area.*

::drills shadows

## Multiply vectors

The numbers $p_{ij}$ belong together. Let us make one object out of them. We want a product $v\wedge w$ of two vectors that satisfies two rules:

- It is linear in $v$ and linear in $w$.
- $v\wedge v=0$ for every $v$.

From these rules alone it follows that $w\wedge v=-v\wedge w$, [as for areas](/read/dev.lin.det.sign.two-squares). And one can calculate, although nobody has said what a product *is*:

$$\begin{aligned}(e_1+2e_2)&\wedge(2e_2+3e_3)\\ &=2\,e_1\wedge e_2+3\,e_1\wedge e_3\\ &\quad+6\,e_2\wedge e_3 .\end{aligned}$$

The term $e_2\wedge e_2$ is $0$. The three shadows appear by themselves as the coefficients.

:::aloud
$v\wedge w$ | v wedge w
:::

Now we say what a product is. Take a space with one basis vector for each pair $i<j$, and *call* this basis vector $e_i\wedge e_j$. Define
$$v\wedge w=\sum_{i<j}(v_iw_j-v_jw_i)\;e_i\wedge e_j .$$
The two rules hold, because they hold for determinants with two rows.

This looks as if the product depended on the basis. It does not.

:::write universal proof | Every other product comes from this one
Let $V$ have the basis $e_1,\dots,e_n$, and let $f\colon V\times V\to X$ be any map to a vector space that is linear in each argument, with $f(v,v)=0$ for all $v$. Show that there is exactly one linear map $\bar f$ with $f(v,w)=\bar f(v\wedge w)$ for all $v,w$.
+++ hint
What must $\bar f(e_i\wedge e_j)$ be?
+++
It must be $f(e_i,e_j)$, and a linear map is determined by its values on a basis. So there is at most one. Define it in this way. Multiplying out, and using $f(e_i,e_i)=0$ and $f(e_j,e_i)=-f(e_i,e_j)$, one gets
$$\begin{aligned}f(v,w)&=\sum_{i,j}v_iw_j\,f(e_i,e_j)\\ &=\sum_{i<j}(v_iw_j-v_jw_i)\,f(e_i,e_j) .\end{aligned}$$
This is $\bar f(v\wedge w)$.
:::

If somebody else starts with another basis and gets a space with a product, then each of the two products comes from the other one by a linear map. The two maps undo each other. [This is how one also knows the tensor product](/read/dev.lin.tensors.universal.place-for-pairs) without looking at how it was made.

With three or more vectors everything is the same. One asks that the product be linear in each factor and $0$ if two factors are equal, and one takes determinants with $k$ rows in place of those with two.

:::atom lin.exterior.power | The space of products
Let $V$ be a vector space of dimension $n$ and let $k\ge0$. There are a space $\Lambda^kV$ and a product $v_1\wedge\dots\wedge v_k\in\Lambda^kV$ of $k$ vectors that is linear in each factor and $0$ if two factors are equal, such that each map with these two properties comes from this one by exactly one linear map.

If $e_1,\dots,e_n$ is a basis of $V$, then the products $e_{s_1}\wedge\dots\wedge e_{s_k}$ with $s_1<\dots<s_k$ form a basis of $\Lambda^kV$. So $\dim\Lambda^kV=\binom nk$.
:::

For $k\ge1$ every element of $\Lambda^kV$ is a *sum* of products. Whether such a sum is again one product is [a question of its own](/read/dev.lin.wedge.sums.two-ropes). For $k=0$ the space is $K$ itself, with the empty product $1$.

The coordinates of $v_1\wedge\dots\wedge v_k$ are the determinants that one gets if one writes the vectors as rows and chooses $k$ columns. This space is called the *$k$-th exterior power* of $V$.

::drills multiply

## What is forgotten

A product of numbers forgets its factors: from $12$ one cannot find out whether it was $3\cdot4$ or $2\cdot6$. What does $v\wedge w$ forget?

:::pause
Let $v$ and $w$ be independent. Find several other pairs of vectors with the product $v\wedge w$.
+++
$v\wedge(w+cv)=v\wedge w+c\,v\wedge v=v\wedge w$ for each number $c$. This is a *slide*. Also $(cv)\wedge(\tfrac1cw)=v\wedge w$ for $c\ne0$, and $w\wedge(-v)=v\wedge w$. And one can do such things one after the other.
:::

::live lin-wedge/slides

All these pairs lie in the plane of $v$ and $w$. Can one find this plane if only the product is known?

:::pause
Let $v$ and $w$ be independent, and let $x$ be any vector. When is $x\wedge v\wedge w=0$?
+++
If $x=av+bw$, the product is $0$, because in each term a vector occurs twice. If $x$ does not lie in the plane, then $x,v,w$ are independent and can be extended to a basis. Then $x\wedge v\wedge w$ is an element of a basis of $\Lambda^3V$, so it is not $0$.
:::

Does this use only $v\wedge w$, or $v$ and $w$ themselves? For a fixed $x$ the map $(v,w)\mapsto x\wedge v\wedge w$ is linear in each argument and $0$ for $v=w$. So it comes from a linear map on $\Lambda^2V$, and we may write $x\wedge\omega$ for each $\omega\in\Lambda^2V$.

So the plane consists of the vectors $x$ whose product with $v\wedge w$ is $0$. *The product remembers the plane.* The same argument works for $k$ independent vectors $v_1,\dots,v_k$: their product remembers the subspace that they span.

And conversely the subspace determines the product up to a factor. Extend $v_1,\dots,v_k$ to a basis. If the vectors $w_1,\dots,w_k$ are combinations of $v_1,\dots,v_k$ and $C$ is the matrix of their coefficients, then the rows of their coordinates have zeros behind the first $k$ places. So only the first $k$ columns give a determinant that need not be $0$, and
$$w_1\wedge\dots\wedge w_k=\det C\cdot v_1\wedge\dots\wedge v_k .$$
If $w_1,\dots,w_k$ is another basis of the same subspace, then $\det C\ne0$.

:::atom lin.exterior.decomposable | What a product of vectors remembers
Let $v_1,\dots,v_k$ and $w_1,\dots,w_k$ be vectors in a space of finite dimension.

- $v_1\wedge\dots\wedge v_k\ne0$ exactly if $v_1,\dots,v_k$ are independent.
- If both products are not $0$, then one of them is a multiple of the other exactly if the two lists span the same subspace.
:::

What else does it remember, if the plane is known? For two vectors $w_1=av+bw$ and $w_2=cv+dw$ the formula says
$$w_1\wedge w_2=(ad-bc)\,v\wedge w .$$
So inside the plane only the determinant of the change counts. For real vectors its absolute value says by which factor the area is multiplied. If it is positive, the sense of turning stays, and if it is negative, it is reversed. If it is $0$, the new vectors span no plane, and the area is $0$.

:::atom lin.wedge.same-product | When two lists have the same product
Let $v_1,\dots,v_k$ be independent, and let $w_1,\dots,w_k$ be any vectors. The following say the same.

- $w_1\wedge\dots\wedge w_k=v_1\wedge\dots\wedge v_k$.
- The $w_j$ are combinations of the $v_i$, and the determinant of the coefficients is $1$.
- One gets from the first list to the second one by finitely many slides. A slide adds a multiple of one vector of the list to another one.
:::

:::pause
Why do slides suffice? And how do slides lead from $v,w$ to $w,-v$?
+++
If the lists have at most one vector, a matrix with the determinant $1$ changes nothing, and no slide is needed. From two rows on, [every matrix with the determinant $1$ is a product of shears](/read/dev.grp.linear.slides.turned-square). A shear is a matrix that adds a multiple of one row to another one. For the coefficients this is a slide of the vectors.

$(v,w)\to(v+w,w)\to(v+w,-v)\to(w,-v)$.
:::

So a product of two real vectors that is not $0$ knows a plane, an area in it, and a sense of turning in it. It does not know a shape. *This is why nobody had to tell us the shape of the sheet.*

::drills remember

## An arrow for a plane

In three dimensions a product of two vectors has three coordinates, and a vector has three coordinates too. So people wrote the numbers into a vector.

:::atom lin.wedge.eg-cross | The cross product
For $v,w\in\mathbb R^3$ let
$$v\times w=(p_{23},\,-p_{13},\,p_{12}) .$$
Then $u\cdot(v\times w)$ is the determinant with the rows $u,v,w$. So $v\times w$ is perpendicular to $v$ and $w$, and its length is the area of the parallelogram.
:::

For our pair $(1,2,0)$ and $(0,2,3)$ it is $(6,-3,2)$. This is practical, and it is dangerous, for one forgets that a plane was meant.

:::pause no
"If a linear map $A$ carries $v$ and $w$ to $Av$ and $Aw$, it carries $v\times w$ to a multiple of $Av\times Aw$." Is this right? Try $v=(1,0,0)$, $w=(0,1,1)$, and let $A$ double the third coordinate.
+++
No. $v\times w=(0,-1,1)$, and $A$ sends it to $(0,-1,2)$. But $Av\times Aw=(1,0,0)\times(0,1,2)=(0,-2,1)$. [The arrow does not go with its plane][^arrow].
:::

[^arrow]: ![arrow]
  Seen from the side, along $v$. The plane is a line in this picture. If the height is doubled, the plane becomes steeper, and so does the old arrow. But the new arrow would have to become flatter.

The plane goes along with an invertible $A$: $v\wedge w$ becomes $Av\wedge Aw$. The arrow stands perpendicular to the plane, and $A$ need not respect angles.

If $A$ is a rotation, the arrow does go along. For every $u$ the number $Au\cdot(Av\times Aw)$ is the determinant with the rows $Au,Av,Aw$, and this is $\det A$ times $u\cdot(v\times w)$. For a rotation $\det A=1$, and $u\cdot(v\times w)=Au\cdot A(v\times w)$. So $Av\times Aw$ and $A(v\times w)$ have the same inner product with every vector $Au$, and these are all vectors. So they are equal. To keep all angles is not enough: $v\mapsto-v$ and $v\mapsto2v$ do so, and do not take the arrow along in this way.

Among the invertible $A$ only the rotations do. For suppose that $Av\times Aw=A(v\times w)$ for all $v,w$. Then $Au\cdot A(v\times w)=\det A\;u\cdot(v\times w)$. The products $e_2\times e_3$, $e_3\times e_1$ and $e_1\times e_2$ are $e_1$, $e_2$ and $e_3$. Both sides are linear in $v\times w$, so any vector may stand in its place. This says $A^{\mathsf T}A=(\det A)\,1$. Take determinants: $(\det A)^2=(\det A)^3$. So $\det A=1$ and $A^{\mathsf T}A=1$.

:::pause
For which dimensions $n\ge1$ does $v\wedge w$ have as many coordinates as a vector?
+++
$\binom n2=\frac{n(n-1)}2=n$ holds only for $n=3$. In the plane one number is enough, and in four dimensions one needs six.
:::

In four dimensions the vectors that are perpendicular to a plane form a plane again. No arrow is distinguished. *The product $v\wedge w$ exists in every dimension. That the space $\Lambda^2V$ of all sums of such products has the same dimension as $V$, so that an arrow can carry everything that $v\wedge w$ knows, is an accident of dimension three.*

::drills arrow

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $v\wedge w$ is linear in each factor, and $v\wedge v=0$. Every product with these two rules comes from it by exactly one linear map. Its coordinates are the determinants with two rows. For vectors in $\mathbb R^n$ with the usual lengths and angles they are the areas of the shadows on the coordinate planes, with a sign.
- The squares of the shadows add up to the square of the area. This holds in every dimension.
- The product is $0$ exactly if the vectors are dependent. Otherwise, for real vectors, it knows their plane, the area and the sense of turning, and nothing more.
- Two pairs of independent vectors have the same product exactly if slides lead from one to the other.
- Only in three dimensions, among all $n\ge1$, are there as many coordinates $p_{ij}$ as coordinates of a vector. There one can write the product as a vector, and this vector goes along with rotations, but not with every linear map.
:::

## Problems

::problem x.lin.wedge.faces

:::write force proof | A force remembers its line
A force $F\in\mathbb R^3$, $F\ne0$, pulls at the point $a\in\mathbb R^3$. Write the point as $(1,a)\in\mathbb R^4$ and the force as $(0,F)\in\mathbb R^4$, and take the product $(1,a)\wedge(0,F)$ in $\Lambda^2\mathbb R^4$.

1. Which six numbers are its coordinates?
2. The same force pulls at another point $b$. When is the product the same?
3. Which plane in $\mathbb R^4$ belongs to the product, and what does it have to do with the line through $a$ in the direction of $F$?
+++ hint
For the second part subtract the two products.
+++
1. Number the coordinates $0,1,2,3$. Then $p_{0i}=F_i$ and $p_{ij}=a_iF_j-a_jF_i$. The first three are the force, and the others give $a\times F=(p_{23},-p_{13},p_{12})$. In mechanics this is called the moment of the force.

2. The difference is $(0,b-a)\wedge(0,F)$. It is $0$ exactly if $b-a$ is a multiple of $F$. *So a force may be moved along its line, and nowhere else.*

3. The plane consists of all $(s,\,sa+tF)$. Its vectors with the first coordinate $1$ are the $(1,a+tF)$, and these are the points of the line.
:::
