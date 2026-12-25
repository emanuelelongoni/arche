---
id: grp.linear.rank-nullity
status: draft
reading: dev.lin.dimension.equal.two-for-one
says: |-
  Let $T : V \to Y$ be a linear map between vector spaces over the same field, and let $V$ have finite dimension. Then the image of $T$ has finite dimension, and
  $$\dim V = \dim \ker T + \dim \operatorname{im} T .$$
  Nothing is asked of $Y$. The dimension of the image is called the *rank* of $T$. The rank of a matrix $A$ is the rank of $v \mapsto Av$.
needs: 'What a *linear map* and a *basis* are, and that the *dimension* is the number of vectors in a basis. The *kernel* $\ker T$ is the set of the vectors that $T$ sends to $0$, the *image* $\operatorname{im} T$ the set
  of all values $T(v)$. Every independent family can be completed to a basis, and in a space of finite dimension it has at most as many members as a basis. Every finite family that spans a space contains a basis of it. One of the three proofs also uses matrices and row operations.'
techniques:
  - name: Begin with a basis of the subspace that matters
    says: 'Here it is the kernel. Whatever is said about it is then said about the first vectors of the basis, and one only has to look at the others.'
  - name: Count the kernel to find the image
    says: 'Let $V$ and $Y$ have finite dimension. To show that every equation $T(v) = y$ can be solved, show that $T$ loses little. No solution has to be found.'
  - name: Invent a linear map
    says: 'To compare the dimensions of two or three spaces, look for a linear map that has them as its kernel, its image and its source.'
neighbours:
  same:
    items:
      - atom: lin.dimension.quotient
        name: $\dim V/W = \dim V - \dim W$ for a subspace $W$ of $V$, if $V$ has finite dimension
        says: 'It is the theorem for the map $V \to V/W$. Back again: $V/\ker T$ is a copy of the image. So whoever uses it to prove the theorem has to ask how it was proved itself.'
  stronger:
    items:
      - atom: grp.linear.range-basis-from-kernel
        name: The two bases themselves
        says: 'Complete a basis of the kernel to one of $V$. The images of the added vectors are a basis of the image. This holds in any dimension, and gives vectors and not only their number.'
  weaker:
    items:
      - atom: lin.dimension.injective-iff-surjective
        name: Injective means surjective, if $\dim V = \dim Y$ is finite
        says: 'One of the two numbers is $0$ exactly when the other is full.'
      - atom: lin.dimension.grassmann
        name: '$\dim(U + W) + \dim(U \cap W) = \dim U + \dim W$'
        says: 'This is the theorem for the map $(u, w) \mapsto u + w$ from the pairs to $V$, where $U$ and $W$ have finite dimension. Its kernel consists of the pairs $(u, -u)$ with $u \in U \cap W$.'
  elsewhere:
    items:
      - atom: lin.systems.count
        name: $q^n = q^{n - r} \cdot q^r$
        how: carried over by counting vectors, over a field with $q$ elements
        says: 'Each value of $T$ is taken equally often, namely by as many vectors as the kernel has. So the sizes multiply, and the exponents add.'
      - atom: grp.cosets.lagrange
        name: $|G| = |\ker f| \cdot |\operatorname{im} f|$ for a homomorphism $f$ from a finite group
        how: only alike in general; the same when the group is a space over a finite field and $f$ is linear
        says: 'Lagrange’s theorem for the kernel, because the image has as many elements as the kernel has cosets. The kernel need not have a partner in $G$: the map $x \mapsto 2x$ of $\mathbb{Z}/4$ shows it.'
  confused:
    items:
      - name: '$V = \ker T \oplus \operatorname{im} T$ for a map from $V$ to itself'
        says: 'False in general, although the dimensions fit. For $T(x, y) = (y, 0)$ the kernel and the image are the same line.'
      - name: The dimension of the target
        says: 'It does not occur. If $Y$ has finite dimension, $\dim Y - \dim \operatorname{im} T$ counts what is *not reached*. To find it one must also know $\dim Y$.'
  next:
    items:
      - atom: lin.factor.normal-form
        name: Only the rank remains
        says: 'If $V$ and $Y$ have finite dimension, one can choose a basis of each so that $T$ sends the first $r$ basis vectors of $V$ to the first $r$ of $Y$, and the others to $0$.'
      - atom: lin.systems.pivots-count-rank
        name: Systems of linear equations
        says: 'With $n$ unknowns, a system that has a solution and whose matrix has the rank $r$ leaves $n - r$ numbers free. For its solutions are one of them plus all solutions with the right sides $0$.'
---

## What it does

:::note
![kernellines]
*What arrives, and what is lost.* Each slanting line goes to one point. Along the line one moves without being noticed. The line $C$ meets each of these lines once.
:::

A photograph is flat. Space has three dimensions, and the picture has two. The third is not hidden somewhere. It is the direction in which one looks: points that lie behind each other become one point. If the rays are parallel, and a point is taken as zero in space and its image as zero in the picture, this is a linear map. What it loses and what arrives add up to $3$.

It is like this for every linear map from a space of finite dimension. Each dimension either arrives or is lost.

| The map | $\dim V$ | It loses | What arrives |
| --- | --- | --- | --- |
| parallel rays, from space to a picture | $3$ | the direction of the rays, $1$ | the plane of the picture, $2$ |
| $p \mapsto p'$ on the real polynomials of degree at most $n$ | $n + 1$ | the constants, $1$ | the polynomials of degree below $n$, and $0$: $n$ |
| $p \mapsto (p(1), \dots, p(m))$ on the same space, $m \le n$ | $n + 1$ | the multiples of $(x - 1) \cdots (x - m)$: $n + 1 - m$ | all lists of $m$ values |
| the sum of the entries on the diagonal, for $n$ by $n$ matrices, $n \ge 1$ | $n^2$ | the matrices with the sum $0$: $n^2 - 1$ | the scalars, $1$ |
| one equation $a_1 x_1 + \dots + a_n x_n = 0$ with some $a_i \ne 0$; the map is its left side | $n$ | its solutions, $n - 1$ | the scalars, $1$ |

One mostly knows two of the three numbers and wants the third. Often the kernel is easy, and the image is what one would like to know. In the third row it is clear what is lost. So one knows, without a formula, that the values at $m$ different places can be chosen as one likes.

::drills use

## Three proofs

### Begin with the kernel

Take a basis $k_1, \dots, k_s$ of the kernel. It is finite, because $V$ has finite dimension. Complete it with vectors $a_1, \dots, a_m$ to a basis of $V$. So $\dim V = s + m$. The images $T(a_1), \dots, T(a_m)$ are a basis of the image.

*They span it.* Apply $T$ to $\sum r_i k_i + \sum c_j a_j$. The first part becomes $0$, and $\sum c_j T(a_j)$ is left.

*They are independent.* If $\sum c_j T(a_j) = 0$, then $\sum c_j a_j$ lies in the kernel. So it is also a combination of the $k_i$. But the $k_i$ and $a_j$ together are independent, so all $c_j$ are $0$.

### Begin with the image

The image is spanned by finitely many vectors, the images of a basis of $V$. So it has a finite basis $y_1, \dots, y_m$. For each $y_j$ choose a vector $a_j$ in $V$ with $T(a_j) = y_j$. Take also a finite basis $k_1, \dots, k_s$ of the kernel. Together these are a basis of $V$.

*They span it.* Let $v \in V$, and $T(v) = \sum c_j y_j$. Then $v - \sum c_j a_j$ is sent to $0$, so it is a combination of the $k_i$.

*They are independent.* If $\sum r_i k_i + \sum c_j a_j = 0$, apply $T$: $\sum c_j y_j = 0$, so all $c_j$ are $0$. Then all $r_i$ are $0$ too.

### Look at the columns

:::note
*An example.* In
$$\begin{pmatrix} 1 & 2 & 0 & 3 \\ 0 & 0 & 1 & 4 \end{pmatrix}$$
the first and the third column have a leading $1$. The unknowns $x_2$ and $x_4$ are free. $2 + 2 = 4$.
:::

The image is spanned by finitely many vectors, so we may put it in the place of $Y$. Now write $T$ as a matrix $A$ with $n = \dim V$ columns, and [bring it](/atom/ring.sets.elimination) to [reduced form](/atom/lin.pivot.reduced) by row operations. They do not change the solutions of $Av = 0$. In the reduced form some columns have a leading $1$, say $r$ of them. The other $n - r$ unknowns [can be chosen freely](/atom/lin.systems.read-off), and then the $r$ unknowns at the leading ones are determined. Set one free unknown to $1$ and the other free ones to $0$. The $n - r$ solutions found in this way are a basis of all solutions. So the solutions have the dimension $n - r$.

Now look at the $r$ columns *of $A$* at the places of the leading ones. They are a basis of the image. For a solution of $Av = 0$ is the same as a relation between the columns, so the columns of $A$ satisfy the same relations as those of the reduced form. There the $r$ columns with a leading $1$ are different unit vectors, and every other column is a combination of them. So $n = (n - r) + r$. Each column is counted once, either here or there.

|  | Begin with the kernel | Begin with the image | Look at the columns |
| --- | --- | --- | --- |
| What one chooses | a completion of the basis | an $a_j$ for each $y_j$ | bases of $V$ and of the image; then nothing more |
| What one must know | every independent family can be completed | the image and the kernel have finite bases | row operations |
| When $V$ has infinite dimension | the images of the added vectors are still a basis of the image | the family is still a basis of $V$, from any bases of the image and of the kernel | there is no finite matrix |
| What it is good for | finding a basis of the image | finding a basis of $V$ | calculating |

::drills proofs

## How the three are related

:::write guess-shared line
The first two proofs produce vectors $a_1, a_2, \dots$ outside the kernel. In the third, take the basis vectors of $V$ that belong to the columns with a leading $1$. What do these vectors have in common in the three proofs? Guess in one line.
:::

In each proof there are vectors that do not go to $0$, and whose images are a basis of the image. In the first they come from completing a basis. In the second one goes back from the image. In the third they are the vectors $e_j$ of the chosen basis of $V$ that belong to the columns with a leading $1$. Let $C$ be their span. It is always the same kind of subspace: a *partner* of the kernel. We say that $C$ is a partner of a subspace $N$ if every vector of $V$ is $n + c$ with $n \in N$ and $c \in C$ in exactly one way. Then one writes $V = N \oplus C$.

:::claim partner | What the three proofs find
Let $T : V \to Y$ be linear, and let $C$ be a subspace of $V$, in any dimension. Then $C$ is a partner of $\ker T$ if and only if $T$ carries $C$ to $\operatorname{im} T$ one to one and onto.
+++
Let $C$ be a partner. If $T(c) = T(c')$ for $c, c' \in C$, then $c = 0 + c$ and $c = (c - c') + c'$ are two ways to write $c$ as a sum of a vector of the kernel and one of $C$. So $c = c'$. And each value is $T(n + c) = T(c)$ with $c \in C$.

Conversely let $T$ carry $C$ to the image one to one and onto. For $v \in V$ there is exactly one $c \in C$ with $T(c) = T(v)$. So there is exactly one $c \in C$ for which $v - c$ lies in the kernel. This says that $C$ is a partner.
:::

::proofs partner

So the three proofs are three ways to find a partner of the kernel. The theorem then follows from two things: the dimensions of partners add up to that of $V$, and $T$ makes a copy of $C$.

Is there a best partner? In the drawing $C$ may be any line through $0$ that is not one of the slanting ones. Nothing singles one out. Only when the kernel is $\lbrace 0 \rbrace$ or all of $V$ is there just one partner. Whoever does not want to choose can [make the kernel zero](/read/dev.lin.spaces.quotient.make-it-zero): the space $V/\ker T$, in which vectors that $T$ does not tell apart are counted as one, is a copy of the image, and of every partner.

:::pause
Over the field with two elements, let $T(x, y, z) = x + y + z$. How many partners has the kernel?
+++
The kernel has dimension $2$ and so $4$ elements. A partner has dimension $1$, that is, it consists of $0$ and one other vector $c$, and $T(c)$ must be $1$. Four vectors are sent to $1$. So there are four partners.
:::

::drills partners

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write difference proof | Every polynomial is a difference
Let $q$ be a polynomial with rational coefficients. Show that there is a polynomial $p$ with $p(x + 1) - p(x) = q(x)$, without calculating one. How many are there?
+++ hint
Let $q$ have degree at most $n$, and look at the map $p \mapsto p(x + 1) - p(x)$ on the polynomials of degree at most $n + 1$. Where do its values lie?
+++ hint
Which polynomials satisfy $p(x + 1) = p(x)$? How often do they take the value $p(0)$?
+++
Let $P_n$ be the space of the polynomials of degree at most $n$, with $0$ among them. It has the dimension $n + 1$. For $p \in P_{n+1}$ the highest terms of $p(x + 1)$ and $p(x)$ cancel, so $D(p) = p(x + 1) - p(x)$ lies in $P_n$. The map $D : P_{n+1} \to P_n$ is linear.

What does it lose? If $p(x + 1) = p(x)$, then $p(0) = p(1) = p(2) = \dots$, so $p - p(0)$ has infinitely many roots and is $0$. So the kernel consists of the constants, and has dimension $1$. By the theorem the image has the dimension $(n + 2) - 1 = n + 1$, and this is the dimension of $P_n$. So every $q \in P_n$ is a value.

Two solutions differ by a polynomial with $p(x + 1) = p(x)$, a constant. Conversely, if $p$ is a solution, so is $p + c$ for every rational $c$. So there are infinitely many.
:::

:::write two-steps proof | Two maps, one after the other
Let $T : U \to V$ and $S : V \to W$ be linear, and let $U$ and $V$ have finite dimension. Show that $\dim \ker (S \circ T) \le \dim \ker T + \dim \ker S$. When are the two sides equal?
+++ hint
Which vectors of $V$ does $T$ reach from $\ker(S \circ T)$?
+++ hint
Use the theorem for $T$ on the smaller space $\ker(S \circ T)$.
+++
Let $N = \ker(S \circ T)$. For $u \in N$ we have $S(T(u)) = 0$, so $T$ carries $N$ into $\ker S$. More exactly, $T(N) = \ker S \cap \operatorname{im} T$, since a vector $T(u)$ that lies in $\ker S$ comes from $u \in N$. The kernel of $T$ lies in $N$. So the theorem for the map $T : N \to V$ says

$$\dim N = \dim \ker T + \dim(\ker S \cap \operatorname{im} T) ,$$

and the last number is at most $\dim \ker S$. The two sides are equal exactly when $\ker S \cap \operatorname{im} T$ has the dimension of $\ker S$, that is, when $T$ reaches every vector that $S$ loses.
:::

::problem x.lin.rank.idempotent
