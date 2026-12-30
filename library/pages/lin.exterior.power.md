---
id: lin.exterior.power
status: draft
reading:
  - id: dev.lin.wedge.two.three-shadows
    says: How one comes to products of two vectors from the area of a parallelogram, and what such a product forgets.
  - id: dev.lin.wedge.maps.nine-minors
    says: What a linear map does to products, and why this contains the rule for determinants of products.
  - id: dev.lin.wedge.sums.two-ropes
    says: Which sums of products are products again.
  - id: dev.lin.wedge.four.edges-of-a-cube
    says: How one counts lines with products of two vectors.
says: |-
  Let $V$ be a vector space of dimension $n$ over a field $K$, and let $k\ge0$. The *exterior power* $\Lambda^kV$ is a vector space whose elements are sums of products $v_1\wedge\cdots\wedge v_k$. The product is linear in each factor, and it is $0$ as soon as two factors are equal. Nothing else is demanded: each other map $f$ with these two properties comes from it. This means that there is exactly one linear map $\bar f$ on $\Lambda^kV$ with
  $$f(v_1,\ldots,v_k)=\bar f(v_1\wedge\cdots\wedge v_k).$$
  If $e_1,\ldots,e_n$ is a basis of $V$, the products $e_{s_1}\wedge\cdots\wedge e_{s_k}$ with $s_1<\cdots<s_k$ form a basis of $\Lambda^kV$. So its dimension is $\binom nk$.
needs: 'A *vector space* with a basis, and what a linear map is. A map of several vectors is *linear in each argument* if it is linear in one of them whenever the others are held fixed. It is *alternating* if it is also $0$ as soon as two of the vectors are equal. [The determinant](/atom/lin.exterior.determinant) is one, as a function of its columns.'
techniques:
  - name: Give a formula, and check two rules
    says: 'To define a linear map on $\Lambda^kV$, write down what it does to $v_1\wedge\cdots\wedge v_k$. Then check that the formula is linear in each $v_i$, and that it gives $0$ if two of them are equal. One need not ask whether another way to write the same element gives another value.'
  - name: Choose the basis for the question
    says: 'Take a basis that contains the vectors one speaks about, or a basis of the subspace in question. Then the statement can be read from the coordinates.'
  - name: Take one vector out
    says: 'Split $V$ into a line and a hyperplane. Each $\omega\in\Lambda^kV$ is $e\wedge\alpha+\beta$, where $\alpha$ and $\beta$ do not contain $e$.'
neighbours:
  weaker:
    items:
      - atom: lin.exterior.determinant
        name: The determinant
        says: 'For $k=n$ the dimension is $1$. The product of the columns of $A$ is $\det A\cdot e_1\wedge\cdots\wedge e_n$.'
      - atom: lin.wedge.eg-cross
        name: The cross product
        says: 'For $n=3$ and $k=2$ the dimension is $3$ again. With an inner product and an orientation one can write a product as an arrow.'
  elsewhere:
    items:
      - atom: geo.varieties.grassmannian
        name: All subspaces of dimension $k$ as points
        how: the products up to a factor
        says: 'A subspace is a point of the projective space of $\Lambda^kV$. The points that come from subspaces are given by equations of degree two.'
  confused:
    items:
      - atom: lin.wedge.false-sum
        name: The set of all products
        says: 'It is in general not closed under addition. $\Lambda^kV$ consists of the *sums* of products.'
      - atom: lin.exterior.false-skew-symmetric
        name: Maps that change the sign when two arguments are exchanged
        says: 'Alternating maps do that. Over a field with $1+1=0$ there are more maps of this kind, and those need not come from $\Lambda^kV$.'
  next:
    items:
      - atom: lin.exterior.decomposable
        name: What a product remembers
        says: The subspace that its factors span, and one number more.
      - atom: lin.wedge.maps
        name: Linear maps act on products
        says: 'The entries of the matrix are the minors with $k$ rows.'
      - atom: lin.wedge.shortest
        name: The shortest sum
        says: How many products one needs for an element of $\Lambda^2V$.
---

## Cut a plane

Take a plane in space that is not horizontal. It meets the floor in a line. One wants to know the direction of this line. The plane is given by two vectors $v$ and $w$ in it, and $f(x)$ is the height of $x$.

One can solve an equation for this. Or one can guess: $f(v)w-f(w)v$ has the height $f(v)f(w)-f(w)f(v)=0$, and it lies in the plane.

:::pause
Why does the vector $f(v)w-f(w)v$ not depend on the choice of $v$ and $w$, except for a factor? Try to say it without calculating. Then find a reason that works for *sums* of planes too.
+++
Without calculating: the line in question is one line, so the vector is determined up to a factor. But this says nothing about sums.

The formula is linear in $v$ and in $w$, and for $v=w$ it is $0$. So it comes from exactly one linear map on the products:
$$\begin{aligned}\iota_f\colon\Lambda^2V&\to V,\\v\wedge w&\mapsto f(v)w-f(w)v .\end{aligned}$$
If $(v',w')$ has the same product as $(v,w)$, it has the same image. If the product is $c$ times as large, so is the image. And a sum of products goes to the sum of the images.
:::

[The map $\iota_f$ cuts a plane][^cut] with the floor $f=0$. The nice thing is what we did *not* have to do. We did not show that two ways to write the same element lead to the same value. The definition of $\Lambda^2V$ says this once for all such formulas.

[^cut]: ![cut]
  The plane of $v$ and $w$ meets the floor in the line of $f(v)w-f(w)v$. Here $w$ is twice as high as $v$, so the arrow is a multiple of $w-2v$.

## The move it allows

For products of $k$ vectors one leaves out one factor after the other, with changing signs:
$$\begin{aligned}&\iota_f(v_1\wedge\cdots\wedge v_k)\\&=\sum_{i=1}^k(-1)^{i+1}f(v_i)\;v_1\wedge\cdots\widehat{v_i}\cdots\wedge v_k .\end{aligned}$$
The hat means that this factor is missing.

:::pause
Check the two rules for this formula. What becomes of the sum if $v_1=v_2$?
+++
Each term is linear in each $v_j$: in one term $v_j$ stands in $f(v_j)$, and in the others it is a factor of the product. Let $v_1=v_2$. Then all terms with $i\ge3$ contain two equal factors, so they are $0$. The first two are $f(v_1)\,v_2\wedge v_3\wedge\cdots$ and $-f(v_2)\,v_1\wedge v_3\wedge\cdots$. They cancel.

If two other factors $v_i=v_j$ with $i<j$ are equal, again only two terms are left. To carry $v_i$ to the place of $v_j$ one passes the $j-i-1$ factors between them. The signs in front differ by $(-1)^{j-i}$, so together there is one minus sign, and the two terms cancel.
:::

Without the theorem one would have to say what $\iota_f$ does to the basis, and then show that the formula holds for all vectors, and that another basis gives the same map. With it there is only one thing to check, and it speaks of vectors, not of coordinates.

::drills define

## Count alternating functions

Turn the statement around. An alternating function of $k$ vectors with values in $K$ is the same as a linear function on $\Lambda^kV$. So these functions form a space of dimension $\binom nk$. One may choose the values at the lists $e_{s_1},\ldots,e_{s_k}$ with $s_1<\cdots<s_k$ freely, and then all other values are fixed.

:::pause no
"For $k>n$ there is no alternating function of $k$ vectors except $0$, since there are too many conditions. For $k=n$ there is a function for each basis, so there are very many." Is this right?
+++
No, only the first half. For $k>n$ we have $\binom nk=0$, and the reason is that each list of $k$ vectors is dependent. For $k=n$ the dimension is $\binom nn=1$. Each basis gives a function with the value $1$ at this basis. But all these functions are multiples of one another. This is why there is only [one determinant](/read/dev.lin.det.unique.twenty-seven-terms), up to a factor.
:::

If one counts in a space that is split into two parts, one gets a formula for binomial coefficients. Let $V=U\oplus W$ with dimensions $a$ and $b$, and take a basis of $U$ and one of $W$. Each basis product of $k$ vectors has some number $i$ of factors from $U$ and $k-i$ from $W$. So
$$\binom{a+b}k=\sum_{i}\binom ai\binom b{k-i} .$$
The products with a fixed $i$ span a subspace that depends only on $U$ and $W$, not on the bases. For $a=1$ and $b=3$ and $k=2$ we have $6=3+3$. In the reading on [two ropes](/read/dev.lin.wedge.sums.two-ropes) these are the three numbers of the force and the three of the moment.

::drills count

## What if there is no basis?

The question makes sense for modules over any commutative ring $R$ too. Take all formal sums of lists of $k$ elements, and put equal to $0$ whatever the two rules demand. So $\Lambda^kM$ exists for each module $M$, and it has the same property. For a module with a basis the second half of the theorem holds as before. Otherwise something strange can happen.

Let $R=K[x,y]$, and let $I$ consist of the polynomials without a constant term. It is a part of $R$. In $\Lambda^2R$ everything is $0$, for $g\wedge h=gh\,(1\wedge1)=0$. Is $x\wedge y=0$ in $\Lambda^2I$ too?

:::write ideal proof | A product that is zero only in the larger module
1. For $g\in I$ let $g_x$ and $g_y$ be the coefficients of $x$ and of $y$ in $g$. Let $R$ act on $K$ by $r\cdot c=r(0,0)\,c$. Show that $\varphi(g,h)=g_xh_y-g_yh_x$ is linear in each argument, for polynomials as scalars, and alternating.
2. Conclude that $x\wedge y\ne0$ in $\Lambda^2I$.
3. Show that $x\cdot(x\wedge y)=0$ and $y\cdot(x\wedge y)=0$ in $\Lambda^2I$.
+++ hint
In 1 look at the coefficient of $x$ in $rg$. The constant term of $g$ is $0$.
+++ hint
In 3 the element $xy$ of $I$ is $x$ times $y$, and also $y$ times $x$.
+++
1. The coefficient of $x$ in $rg$ is $r(0,0)\,g_x+r_x\,g(0,0)=r(0,0)\,g_x$, because $g$ has no constant term. The same holds for $y$. So $\varphi(rg,h)=r(0,0)\,\varphi(g,h)=r\cdot\varphi(g,h)$, and in the same way for $h$. Sums are clear. And $\varphi(g,g)=g_xg_y-g_yg_x=0$.

2. $\varphi$ comes from a linear map $\bar\varphi\colon\Lambda^2I\to K$, and $\bar\varphi(x\wedge y)=1\cdot1-0=1$. So $x\wedge y\ne0$.

3. $x\cdot(x\wedge y)=x\wedge(xy)=x\wedge(y\cdot x)=y\cdot(x\wedge x)=0$. In the same way $y\cdot(x\wedge y)=(yx)\wedge y=(x\cdot y)\wedge y=x\cdot(y\wedge y)=0$.
:::

So $x$ and $y$ are dependent in $R$, since $y\cdot x-x\cdot y=0$. This is a relation in $I$ as well. But one cannot divide by its coefficients, and so the product need not vanish. *For vector spaces a product is $0$ exactly if its factors are dependent. For modules only one half of this is left:* if one factor is a combination of the others, the product is $0$.

It also shows that an injective linear map, here $I\to R$, can lose its injectivity on products. For vector spaces this does not happen, because a basis of the subspace can be continued.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.lin.wedge.ten-ways

:::write kernel proof | What the floor contains
Let $f\colon V\to K$ be linear and not $0$, and let $U$ be the subspace $f=0$. Let $\iota_f\colon\Lambda^kV\to\Lambda^{k-1}V$ be the map from above, for $k\ge1$, with $\iota_f(v)=f(v)$ for $k=1$.

1. Choose $e$ with $f(e)=1$. Show that each $\omega\in\Lambda^kV$ is $e\wedge\alpha+\beta$ with $\alpha\in\Lambda^{k-1}U$ and $\beta\in\Lambda^kU$, and that $\iota_f(\omega)=\alpha$.
2. Conclude: $\iota_f(\omega)=0$ exactly if $\omega\in\Lambda^kU$, and the image of $\iota_f$ is $\Lambda^{k-1}U$.
3. Which formula for binomial coefficients does this give?
+++ hint
$U$ has a basis $u_2,\ldots,u_n$. Then $e,u_2,\ldots,u_n$ is a basis of $V$. We regard $\Lambda^kU$ as the part of $\Lambda^kV$ that is spanned by the products of the $u_i$.
+++
1. $V=Ke\oplus U$, since $v-f(v)e\in U$. A basis product of $\Lambda^kV$ contains $e$, as the first factor, or it does not. Collecting the terms gives $\omega=e\wedge\alpha+\beta$. The map $\iota_f$ sends each product of vectors in $U$ to $0$, because $f$ is $0$ at every factor. In $\iota_f(e\wedge u_{s_2}\wedge\cdots\wedge u_{s_k})$ only the first term is not $0$, and it is $f(e)\,u_{s_2}\wedge\cdots\wedge u_{s_k}$. So $\iota_f(\omega)=\alpha$.

2. If $\iota_f(\omega)=0$, then $\alpha=0$, and $\omega=\beta\in\Lambda^kU$. The other direction was shown in 1. The image consists of elements $\alpha\in\Lambda^{k-1}U$, and each one occurs, as the image of $e\wedge\alpha$.

3. The dimension of $\Lambda^kV$ is that of the kernel plus that of the image: $\binom nk=\binom{n-1}k+\binom{n-1}{k-1}$. This is the rule of Pascal's triangle. *It is the count of products that lie in the floor, and of those that stick out of it.*
:::

:::write line-in-plane proof | How two planes meet
Let $V$ have dimension $3$, and let $\omega=v\wedge w$ belong to a plane $P$. Let $Q$ be another plane, given by $f=0$.

1. Show that $\iota_f(\omega)$ spans the line $P\cap Q$.
2. Find the line in which the plane of $(1,2,0)$ and $(0,1,1)$ meets the plane $x+y+z=0$.
3. For which $f$ is $\iota_f(\omega)=0$?
+++ hint
In 1 one has to show that $\iota_f(\omega)$ is not $0$.
+++
1. $\iota_f(\omega)=f(v)w-f(w)v$ lies in $P$, and $f$ is $0$ at it. So it lies in $P\cap Q$. Since $P\ne Q$ and both have dimension $2$, the plane $P$ is not contained in $Q$. So $f(v)$ and $f(w)$ are not both $0$. As $v,w$ are independent, the vector is not $0$. The intersection $P\cap Q$ has dimension $1$, so it is spanned by this vector.

2. $f(v)=3$ and $f(w)=2$. The vector is $3\,(0,1,1)-2\,(1,2,0)=(-2,-1,3)$. The sum of its coordinates is $0$, as it must be.

3. Exactly if $f(v)=f(w)=0$, so if $f$ is $0$ on $P$. These are $f=0$ and the multiples of one equation of $P$.
:::
