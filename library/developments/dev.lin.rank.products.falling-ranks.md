---
id: dev.lin.rank.products.falling-ranks
title: How does rank behave under sums and products?
status: draft
commission: the reading "how-rank-behave-under-sums" of the inquiry "rank" in docs/proposals/levels (issue 1297)
checks: dev.lin.rank.products.falling-ranks/checks/
mathematics: dev.lin.rank.products.falling-ranks/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Of a square matrix $A$ you are told only two numbers: $A$ has rank $3$, and $A^2$ has rank $2$. You do not know how large $A$ is, or over which field.

:::write guess line
Can $A^3$ be the zero matrix? Guess yes or no, and say why in one line.
:::

## What a map kills in a subspace

Think of $A$ as a map, $v \mapsto Av$. The image of $A$ has dimension $3$. The image of $A^2$ is what $A$ makes of this image, and it has dimension $2$. So on the way one dimension was lost.

What does a map lose on a subspace $U$? We say that $A$ *kills* the vectors that it sends to $0$. Use [the count of kernel and image](/read/dev.lin.dimension.equal.two-for-one) for the map $u \mapsto Au$ on $U$. Its kernel consists of the vectors of $U$ that $A$ sends to $0$. So

$$\dim U - \dim A(U) = \dim (U \cap \ker A) .$$

Now comes the whole idea of this page: *in a subspace $U'$ of $U$ a map cannot kill more than in $U$ itself*. For $U' \subseteq U$ gives $U' \cap \ker A \subseteq U \cap \ker A$.

:::pause
Answer the question of the opening.
+++
Let $U = \operatorname{im} A$ and $U' = \operatorname{im} A^2$. Then $U' \subseteq U$. On the way from $U$ to $A(U) = U'$ one dimension is lost. So on the way from $U'$ to $A(U') = \operatorname{im} A^3$ at most one is lost. So the rank of $A^3$ is at least $2 - 1 = 1$, and $A^3 \ne 0$.
:::

Now take three matrices $A$, $B$ and $C$ that can be multiplied in this order. The image of $BC$ lies in the image of $B$. Then $A$ is applied to both, and we compare what is lost.

:::atom lin.rank.frobenius | Frobenius's inequality for the rank of a product
Let $A$, $B$ and $C$ be matrices over a field for which the product $ABC$ is defined. Then

$$\begin{aligned} &\operatorname{rank}(AB) + \operatorname{rank}(BC) \\ &\quad \le \operatorname{rank}(B) + \operatorname{rank}(ABC) . \end{aligned}$$
:::

One need not learn this by heart. Write it with differences, and it says what we have just seen:

$$\begin{aligned} &\operatorname{rank}(BC) - \operatorname{rank}(ABC) \\ &\quad \le \operatorname{rank}(B) - \operatorname{rank}(AB) . \end{aligned}$$

On the left stands how many dimensions $A$ kills in $\operatorname{im}(BC)$, and on the right how many it kills in $\operatorname{im} B$.

## The ranks of the powers

Let $A$ be a square matrix, and $A^0 = I$ the identity matrix. Take $A^k$ for $B$ and $A$ for $C$. Then the inequality compares the step from $A^{k+1}$ to $A^{k+2}$ with the step before it. So in the list of the ranks of $I, A, A^2, A^3, \dots$ [the drops never grow][^drops].

[^drops]: ![drops]
  The images of $I$, $A$, $A^2$ and $A^3$ for a matrix with five rows and columns, when the ranks are $5, 3, 2, 1$ and then $0$. The height is the rank. Upper part: what $A$ kills in each of them. Lower part: what is left, the height of the next bar. In the last bar nothing is left, so all of it is upper part. The upper part never grows.

:::pause
A matrix has $5$ rows and $5$ columns. Can the ranks of $I, A, A^2, A^3, A^4$ be $5, 3, 2, 0, 0$? Can they be $5, 3, 1, 0, 0$? What follows if two neighbours in the list are equal?
+++
The first list has the drops $2, 1, 2, 0$. A drop of $2$ after a drop of $1$ is impossible.

The second has the drops $2, 2, 1, 0$, and it is possible. Let $e_1, \dots, e_5$ be the standard basis, and let $A$ send $e_1 \mapsto e_2 \mapsto e_3 \mapsto 0$ and $e_4 \mapsto e_5 \mapsto 0$. Then the images are spanned by $e_2, e_3, e_5$, then by $e_3$, and then there is nothing left.

If two neighbours are equal, the drop is $0$, and all later drops are $0$ too. So the list stays constant from there on.
:::

::drills powers

::live lin-rank/own-ranks

## Two factors

What can one say about the rank of $AB$, if one knows only the ranks of $A$ and $B$?

From above it is easy. The image of $AB$ lies in the image of $A$. And it is what $A$ makes of the image of $B$, and a linear map does not raise a dimension. From below we ask how much $A$ can kill in the image of $B$. It can kill at most its whole kernel.

:::atom lin.rank.product | Bounds for the rank of a product
Let $A$ be an $m$ by $n$ matrix and $B$ an $n$ by $p$ matrix over a field. Then

(a) $\operatorname{rank}(AB) \le \min(\operatorname{rank} A, \operatorname{rank} B)$,

(b) $\operatorname{rank} A + \operatorname{rank} B - n \le \operatorname{rank}(AB)$.
:::

Part (b) is called *Sylvester's inequality*. The number $n$ is the dimension of the space in the middle, where the image of $B$ and the kernel of $A$ meet. If the two ranks are given and this space is large, then the kernel of $A$ is large too, and it can contain much of the image of $B$, or even all of it. This is why $n$ stands in the lower bound.

:::pause
Derive (b) from what we know about the kernel of $A$. When does equality hold?
+++
$A$ kills $\operatorname{im} B \cap \ker A$ in the image of $B$. So $\operatorname{rank} B - \operatorname{rank}(AB) = \dim(\operatorname{im} B \cap \ker A) \le \dim \ker A = n - \operatorname{rank} A$. This is (b). Equality holds exactly if $\ker A \subseteq \operatorname{im} B$.
:::

What if one exchanges the factors?

:::atom lin.rank.false-ab-ba | Do AB and BA have the same rank?
If $A$ and $B$ are square matrices of the same size over a field, then $\operatorname{rank}(AB) = \operatorname{rank}(BA)$.
:::

:::pause
This is false. Look for an example with two rows and two columns in which one product is $0$ and the other is not. What must the image of one factor do?
+++
Take $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. Then $AB = B \ne 0$ and $BA = 0$.

The images of $A$ and $B$ are the same line, spanned by $e_1$. But $B$ kills this line, and $A$ keeps it. For the product to be $0$, the image of the factor that acts first must lie in the kernel of the other.
:::

::drills products

## A sum

:::atom lin.rank.sum | The rank of a sum
Let $A$ and $B$ be $m$ by $n$ matrices over a field. Then

$$\begin{aligned} |\operatorname{rank} A - \operatorname{rank} B| &\le \operatorname{rank}(A + B) \\ &\le \operatorname{rank} A + \operatorname{rank} B . \end{aligned}$$

So changing a matrix by a matrix of rank $1$ changes its rank by at most $1$.
:::

The upper bound: every vector $(A + B)v = Av + Bv$ lies in $\operatorname{im} A + \operatorname{im} B$, and [the dimension of a sum of subspaces](/read/dev.lin.dimension.meeting.forced-to-share) is at most the sum of the dimensions.

:::pause
Get the lower bound from the upper one, without a new argument about images.
+++
Write $A = (A + B) + (-B)$. The matrices $B$ and $-B$ have the same rank. So $\operatorname{rank} A \le \operatorname{rank}(A + B) + \operatorname{rank} B$, that is, $\operatorname{rank} A - \operatorname{rank} B \le \operatorname{rank}(A + B)$. Exchange $A$ and $B$ for the other sign.
:::

You know this pattern from the absolute value: $\big||x| - |y|\big| \le |x + y| \le |x| + |y|$. Indeed one can take $\operatorname{rank}(A - B)$ as the *distance* of two matrices. It is $0$ only if they are equal, it is the same in both directions, and [a detour is never shorter][^elsewhere]. A matrix of rank $r$ is [a sum of $r$ products of a column and a row](/read/dev.lin.rank.rows.thousand-rows). So in this distance two matrices are close if they differ by a few such products, even if every single number is different.

[^elsewhere]: It is also unchanged if one adds the same matrix to both. But for real matrices with at least one row and one column it does not come from a length in the usual sense. Take a matrix $A \ne 0$. Then $2A$ should be twice as far from $0$ as $A$, and it has the same rank. [Which distances come from lengths?](/read/dev.ana.near.unit-ball.no-dents)

::drills sums

A mistake in one place of a large table can do only a little harm to its rank.

:::write whole-proof proof | What is killed
Let $A$, $B$ and $C$ be matrices over a field for which $ABC$ is defined.

(a) Prove Frobenius's inequality without looking back:

$$\begin{aligned} &\operatorname{rank}(AB) + \operatorname{rank}(BC) \\ &\quad \le \operatorname{rank}(B) + \operatorname{rank}(ABC) . \end{aligned}$$

(b) Take a special $B$ and get Sylvester's inequality from it.
+++ hint
What does $A$ kill in the image of $B$, and what in the image of $BC$?
+++
(a) For a subspace $U$ of the space on which $A$ acts, the map $u \mapsto Au$ on $U$ has the kernel $U \cap \ker A$ and the image $A(U)$. So $\dim U - \dim A(U) = \dim(U \cap \ker A)$.

Let $U = \operatorname{im} B$ and $U' = \operatorname{im}(BC)$. Then $A(U) = \operatorname{im}(AB)$ and $A(U') = \operatorname{im}(ABC)$. Since $BCv = B(Cv)$, we have $U' \subseteq U$, so $U' \cap \ker A \subseteq U \cap \ker A$. Compare the dimensions: $\operatorname{rank}(BC) - \operatorname{rank}(ABC) \le \operatorname{rank} B - \operatorname{rank}(AB)$. This is the claim.

(b) Let $A$ be an $m$ by $n$ matrix and $C$ an $n$ by $p$ matrix, and take the identity matrix with $n$ rows for $B$. Then the inequality says $\operatorname{rank} A + \operatorname{rank} C \le n + \operatorname{rank}(AC)$.
:::

:::recall guess
This was your guess about the cube:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a subspace $U$ a map loses $\dim(U \cap \ker A)$ dimensions. On a subspace that lies inside $U$ it cannot lose more.
- In the list of the ranks of $I, A, A^2, \dots$ the drops never grow.
- A product has at most the rank of each factor. It has at least the sum of the ranks minus the dimension of the space in the middle.
- The rank of a sum is at most the sum of the ranks, and one changed entry changes the rank by at most $1$.
- $AB$ and $BA$ can have different ranks.
:::

## Problems

:::write clubs proof | Clubs in a town
A town has $n$ inhabitants. They like to found clubs, and the mayor makes a rule: *every club has an odd number of members, and any two different clubs have an even number of common members.*

(a) Show that there are at most $n$ clubs. Can there be $n$?

(b) The mayor makes a small mistake in writing and puts "even" in the place of "odd". So now every club has an even number of members, and any two different clubs have an even number of common members. Two clubs with the same members count as one, and a club without members is allowed. Let $n$ be even. Show that there can be $2^{n/2}$ clubs.

(c) Show that under the second rule there are never more than $2^{n/2}$ clubs, for even and for odd $n$.
+++ hint
Make a table over the field with two elements: a row for each club, a column for each inhabitant, with $1$ for a member and $0$ otherwise. What is the product of the table $M$ with its transpose $M^{\mathsf T}$?
+++ hint
For (c): what does Sylvester's inequality say about $M M^{\mathsf T} = 0$? And how many different rows can a matrix of rank $r$ have over the field with two elements?
+++
(a) Let there be $m$ clubs, and let $M$ be the $m$ by $n$ table. The entry of $M M^{\mathsf T}$ for the clubs $i$ and $j$ counts their common members, and only even or odd matters. For $i = j$ it is the number of members, so it is $1$. For $i \ne j$ it is $0$. So $M M^{\mathsf T}$ is the identity matrix with $m$ rows, of rank $m$. The rank of a product is at most the rank of a factor, so $m \le \operatorname{rank} M \le n$.

There can be $n$ clubs: let each inhabitant be a club alone.

(b) Let the inhabitants be $n/2$ couples, and let couples join or stay away only together. Then every club is a union of couples, and so is the common part of two clubs. So all these numbers are even. For each couple one can decide, so there are $2^{n/2}$ clubs.

(c) Now $M M^{\mathsf T} = 0$. [Rows and columns have the same rank](/read/dev.lin.rank.rows.thousand-rows), so $M^{\mathsf T}$ has the rank $r$ of $M$. Sylvester's inequality says $r + r - n \le 0$, so $r \le n/2$. The rows of $M$ lie in a space of dimension $r$ over the field with two elements, and this has $2^r$ elements. Different clubs have different rows. So there are at most $2^{n/2}$ clubs.

One word in the rule was changed. In a town with $20$ inhabitants there were at most $20$ clubs, and now there can be $1024$.
:::

:::write projection proof | A matrix equal to its square
Let $A$ be an $n$ by $n$ matrix over a field, and $I$ the identity matrix of the same size. Show that $A^2 = A$ if and only if

$$\operatorname{rank} A + \operatorname{rank}(I - A) = n .$$

So two numbers decide whether a matrix satisfies an equation.
+++ hint
The sum of the two matrices is $I$. And what is $A(I - A)$?
+++ hint
For the other direction: what does the equation say about the intersection of the two images?
+++
Since $A + (I - A) = I$, the sum of the ranks is always at least $n$.

Let $A^2 = A$. Then $A(I - A) = A - A^2 = 0$. Sylvester's inequality gives $\operatorname{rank} A + \operatorname{rank}(I - A) - n \le 0$. So the sum is $n$.

Conversely let the sum of the ranks be $n$. Every vector is $v = Av + (I - A)v$, so $\operatorname{im} A + \operatorname{im}(I - A)$ is the whole space, of dimension $n$. The dimensions of the two images add up to $n$, so the images meet only in $0$. Now $A(I - A)v = Av - A^2v = (I - A)Av$. The first form shows that this vector lies in $\operatorname{im} A$, and the last that it lies in $\operatorname{im}(I - A)$. So it is $0$ for every $v$, and $A = A^2$.

Such a matrix is called a *projection*. Every vector is the sum of $Av$ in the image and $(I - A)v$ in the kernel. The matrix keeps the first part and kills the second.
:::
