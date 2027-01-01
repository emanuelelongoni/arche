---
id: dev.lin.skew.even.stakes
title: Why do alternating forms come in pairs?
status: draft
commission: the reading "why-there-only-even-dimensions" of the inquiry "symplectic" in docs/proposals/levels/designs/symplectic.yaml
mathematics: dev.lin.skew.even.stakes/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Rock beats scissors, scissors beat paper, paper beats rock. The loser pays the winner a stake. Usually the three stakes are equal. Then one can choose in each round anew, each move with the probability $\frac13$, and not show the choice before the opponent has chosen too. Against this every reply has the expected gain $0$.

Now let the stakes be different. Rock against scissors is worth $5$, scissors against paper $2$, and paper against rock $3$.

:::write guess line
Is there still a mixture of the three moves, that is, a probability for each, against which every reply gains $0$ on average? How would you mix? Guess before you calculate.
:::

::live lin-skew/stakes

:::pause
Write the gains into a table $A$ with the order rock, scissors, paper. The entry $a_{ij}$ is what the move $i$ gains against the move $j$. Find a mixture $x$ with $Ax=0$. Then replace the stakes by letters.
+++
$$A=\begin{pmatrix}0&5&-3\\-5&0&2\\3&-2&0\end{pmatrix} .$$
The equations are $5x_2=3x_3$, $5x_1=2x_3$ and $3x_1=2x_2$. A solution is $(2,3,5)$. So play rock with the probability $\frac2{10}$, scissors with $\frac3{10}$ and paper with $\frac5{10}$.

With the stakes $r$ for rock against scissors, $s$ for scissors against paper and $p$ for paper against rock, all positive, the first two equations give $x_2=\frac pr\,x_3$ and $x_1=\frac sr\,x_3$. So the solutions are the multiples of $(s,p,r)$, and the probabilities are $\frac1{s+p+r}(s,p,r)$. *Each move has the weight of the stake that is played for without it.*
:::

Compare this with your guess.

:::recall guess
There is exactly one such mixture if the stakes are positive. One might want to give the largest weight to the move that can win the largest stake. But the weight of a move is the stake in which it does *not* take part.
:::

So three equations with three unknowns have a solution that is not $0$, for *all* positive stakes. This means that the determinant of the table is always $0$. Why?

## Turn the table over

The table has a special form. What one gains the other loses. So $a_{ji}=-a_{ij}$, and on the diagonal there are zeros. Such a matrix is called *alternating*.

:::pause
Turn an alternating matrix over at its diagonal. What happens to the determinant, seen in two ways?
+++
The determinant of $A^{\mathsf T}$ is that of $A$. But $A^{\mathsf T}=-A$, and here all $n$ rows change their sign. So $\det A=(-1)^n\det A$. For odd $n$ this says $\det A=-\det A$, so $2\det A=0$.
:::

Over the real numbers this is the end of the proof. Over the field with two elements $2=0$, and the equation says nothing. But the claim is true there as well.

:::write pairs-of-terms proof | Without dividing
Take $n=3$. Which terms of the determinant can be different from $0$, although the diagonal is $0$? Why do they cancel? Then take any odd $n$. The terms that contain an entry of the diagonal are $0$. Each other term belongs to a permutation $\sigma$ without a fixed point. Which permutation has the opposite term?
+++ hint
The term of $\sigma$ is $\operatorname{sgn}(\sigma)\prod_j a_{\sigma(j)j}$. For example $a_{12}a_{23}a_{31}$ belongs to $1\to3\to2\to1$, whose sign is $+$.
+++
For $n=3$ only two terms contain no entry of the diagonal, $a_{12}a_{23}a_{31}$ and $a_{13}a_{21}a_{32}$. Both have the sign $+$. The second one is $(-a_{31})(-a_{12})(-a_{23})$, the opposite of the first.

In general take the inverse permutation $\sigma^{-1}$, that is, run through all cycles backwards. It has the same sign as $\sigma$, and each of the $n$ factors changes its sign. As $n$ is odd, the two terms cancel. The two permutations are different: if $\sigma=\sigma^{-1}$, then $\sigma$ would consist of pairs and fixed points, and for odd $n$ there is a fixed point, whose factor $a_{ii}$ is $0$.
:::

:::atom lin.exterior.odd-alternating | Alternating matrices of odd size
Let $A$ be a matrix with an odd number of rows over a commutative ring, with $a_{ji}=-a_{ij}$ and $a_{ii}=0$ for all $i,j$. Then $\det A=0$.
:::

The second proof says more. For even $n$ the terms of $\sigma$ and $\sigma^{-1}$ are *equal*. [What they add up to](/read/dev.lin.skew.square.six-numbers) is the question of the next page.

:::pause yes
Is there a table for four moves for which no mixture gives $0$ against every reply?
+++
Yes. Let each move beat all moves with a larger number, with the stake $1$. Then
$$A=\begin{pmatrix}0&1&1&1\\-1&0&1&1\\-1&-1&0&1\\-1&-1&-1&0\end{pmatrix}$$
has the determinant $1$: the first row gives $1-1+1$. So $Ax=0$ only for $x=0$, and no mixture gives $0$ against every reply. It cannot give every reply the same other gain $c$ either: from $Ax=c\,(1,1,1,1)^{\mathsf T}$ and $x_1+\dots+x_4=1$ one gets $c=x^{\mathsf T}Ax$, and this is $0$, because the terms $a_{ij}x_ix_j$ and $a_{ji}x_jx_i$ cancel. Here the first move never loses. A mixture that uses a later move with a positive probability loses on average against the first move. So only the first move gives the largest gain that is certain on average against every reply.
:::

::drills tables

## Nobody sees themselves

Let us look for the reason behind the odd and the even. An alternating matrix belongs to a form $b(v,w)=v^{\mathsf T}Aw$ on $V=K^n$, [as every matrix does](/atom/lin.nearest.gram). For this form
$$b(v,v)=0\quad\text{for every }v ,$$
because the terms $a_{ij}v_iv_j$ and $a_{ji}v_jv_i$ cancel, and $a_{ii}=0$. A form with this property is called *alternating* too.

We say that $v$ *sees* $w$ if $b(v,w)\ne0$. If $b(v,w)=0$, we call them *perpendicular*, as for an inner product. So here *no vector sees itself.* From $b(v+w,v+w)=0$ one gets $b(w,v)=-b(v,w)$.

For symmetric forms one [splits off one vector at a time](/read/dev.lin.forms.diagonal.table-of-squares), if $2\ne0$ in the field. As long as the form is not $0$, there is a $v$ with $b(v,v)\ne0$, and then the vectors perpendicular to $v$ are a complement of its line.

:::pause
What goes wrong here, if $b$ is not $0$? What is the smallest dimension, other than $0$, of a part $U$ on which $b$ is nondegenerate, that is, in which only the vector $0$ is perpendicular to all of $U$?
+++
There is no $v$ with $b(v,v)\ne0$. On each line $b$ is $0$, and a vector lies in its own perpendicular space, so this is no complement.

If $b$ is not $0$, there are $e$ and $f$ with $b(e,f)\ne0$, and we can scale $f$ such that $b(e,f)=1$. These two belong together. In their plane $b(xe+yf,f)=x$ and $b(xe+yf,e)=-y$, so only $0$ is perpendicular to the whole plane. The smallest dimension is two. Perhaps one can split off this plane.
:::

:::write split proof | Split off a pair
Let $b(e,f)=1$ and let $v\in V$ be any vector. Find numbers $x$ and $y$ such that $v-xe-yf$ is perpendicular to both $e$ and $f$. Conclude that $V$ is the direct sum of the plane of $e$ and $f$ and the space $V'$ of all vectors perpendicular to both.
+++
$b(v-xe-yf,\,f)=b(v,f)-x$, and $b(v-xe-yf,\,e)=b(v,e)+y$. So $x=b(v,f)$ and $y=-b(v,e)$, and there is no other choice. So each $v$ is in exactly one way the sum of a vector in the plane and one in $V'$.
:::

Now go on with $V'$. It has two dimensions less. In the end either nothing is left, or a space on which $b$ is $0$.

:::atom lin.skew.rank | Pairs, and a part that nobody sees
Let $b$ be an alternating form on a vector space $V$ of finite dimension over a field. Then $V$ has a basis
$$e_1,f_1,\dots,e_r,f_r,\,g_1,\dots,g_s$$
with $b(e_i,f_i)=1$ and $b(f_i,e_i)=-1$, and $b=0$ for all other pairs of basis vectors. The numbers $r$ and $s$ depend only on $b$.

So every alternating matrix has an even rank.
:::

Why do $r$ and $s$ depend only on $b$? The vectors that are perpendicular to everything are exactly the combinations of the $g_j$. So $s$ is the dimension of this space, and $2r$ is the rest.

[Everybody has at most one partner][^pairs]. The $g_j$ are perpendicular to everything. If there are none, $b$ is called *nondegenerate*, or *symplectic*. Then the dimension is even. [This is the case that one needs most often](/atom/lin.forms.alternating). *For an odd number of moves $Ax=0$ always has a solution $x\ne0$, because at least one vector remains without a partner.* But there need not be a mixture among the solutions. Let the first of three moves beat both others, with positive stakes. If no entry of $x$ is negative, the first row of $Ax=0$ gives $x_2=x_3=0$, and then the second one gives $x_1=0$.

Compare this with symmetric forms over a field in which $2\ne0$. They have a basis in which the matrix is diagonal, and then one still has to ask which numbers on the diagonal can be changed into which others. The answer [depends on the field](/read/dev.lin.forms.finite.circle-on-a-clock). Here nothing remains to be asked. On a space of dimension $n$ over any field there is, up to a change of the basis, exactly one alternating form for each even rank from $0$ to $n$, and none for an odd rank.

[^pairs]: ![pairs]
  An alternating form with $r=3$ and $s=2$. A line stands for the value $b(e_i,f_i)=1$, read from left to right, and for $b(f_i,e_i)=-1$ in the other direction. All other values between basis vectors are $0$.

::drills split

## Do it with a graph

Over the field with two elements an alternating matrix is something that one can draw. Take $n$ points, and join $i$ and $j$ if $a_{ij}=1$. The sign plays no role, since $-1=1$. A graph here has finitely many points, two different points are joined by one line or by none, no point is joined to itself, and the lines have no direction. So the graphs with $n$ numbered points are exactly the alternating matrices with $n$ rows, and every graph has an even rank.

To split off a pair means: choose a line $ef$ and remove $e$ and $f$. The other points have to be made perpendicular to $e$ and $f$. As we saw, $x$ becomes $x-b(x,f)\,e+b(x,e)\,f$. So for two other points $x,y$ the new value is
$$\begin{aligned}b(x,y)&+b(x,e)\,b(y,f)\\ &+b(x,f)\,b(y,e) .\end{aligned}$$
So the connection between $x$ and $y$ is switched in some cases.

:::pause
In which cases? Divide the other points by what they are joined to: only to $e$, only to $f$, to both, to none.
+++
It is switched if the two summands are different. This is so exactly if $x$ and $y$ belong to two *different* ones among the first three kinds. Within one kind nothing happens, and with the points that are joined to none nothing happens.
:::

::live lin-skew/graph

::drills graphs

## Who sees nobody

In a space with a nondegenerate alternating form some subspaces are blind: $b(u,u')=0$ for all $u,u'\in U$. Every line is blind. The span of $e_1,\dots,e_r$ is blind too, and it has half the dimension.

:::pause
Can a blind subspace be larger than half? Use the space $U^\perp$ of the vectors perpendicular to $U$. It has the dimension $\dim V-\dim U$: for a basis $u_1,\dots,u_k$ of $U$ it is given by the $k$ linear equations $b(u_i,x)=0$, and they are independent because $b$ is nondegenerate.
+++
Blind means $U\subseteq U^\perp$. So $\dim U\le\dim V-\dim U$, and $\dim U$ is at most half of $\dim V$.
:::

:::atom lin.skew.half | Half of the dimension is the limit
Let $b$ be a nondegenerate alternating form on a space of dimension $2n$. A subspace on which $b$ is $0$ has at most the dimension $n$, and it lies in one of dimension $n$ on which $b$ is $0$.
:::

:::write enlarge proof | Always up to the middle
Prove the second part. Where do you use that $b$ is alternating? Why would it not be enough that $b$ is symmetric?
+++
Let $U$ be blind with $\dim U<n$. Then $\dim U^\perp>n>\dim U$, so there is an $x\in U^\perp$ outside of $U$. It is perpendicular to $U$, and $b(x,x)=0$ because $b$ is alternating. So $b$ is $0$ on $U+Kx$ too. Go on until the dimension is $n$. For a symmetric form $b(x,x)$ need not be $0$. For the usual inner product on $\mathbb R^{2n}$ only $0$ is blind.
:::

If you know a little about groups: this occurs there too. Let $E$ be a finite group whose centre $Z$ has a prime number $p$ of elements, and let $E/Z$ be commutative. Then [each commutator lies in $Z$](/read/dev.mod.glue.among-groups.commutative-sum), and $xyx^{-1}y^{-1}$ depends only on the classes of $x$ and $y$. The $p$-th power of each $x$ lies in $Z$, because its commutator with $y$ is the $p$-th power of that of $x$ and $y$. So $E/Z$ is a vector space over the field with $p$ elements.

Choose a generator $z$ of $Z$, and write the commutator of $x$ and $y$ as $z^{b(x,y)}$, with $b(x,y)$ in this field. As commutators commute with everything, that of $xx'$ and $y$ is the product of that of $x$ and $y$ and that of $x'$ and $y$, and the same holds on the other side. So $b$ is bilinear on $E/Z$. It is alternating, because $x$ commutes with itself. And who sees nobody commutes with everything, so it lies in $Z$. This means that $b$ is nondegenerate. So *the number of elements of $E/Z$ is a square*. For the eight symmetries of a square it is $4$.

::drills blind

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In an alternating form no vector sees itself. So it is $0$ on each line. But as long as it is not $0$, one can split off a plane with two partners. What is left at the end sees nobody.
- So the rank is even, and on a space of a given dimension there is, up to a change of the basis, exactly one alternating form for each possible even rank.
- An alternating matrix of odd size has the determinant $0$. The transpose shows this if one may divide by $2$, and the inverse permutations show it always.
- A subspace on which a nondegenerate alternating form is $0$ has at most half the dimension, and it can be enlarged to exactly half.
:::

## Problems

::problem x.lin.skew.even-neighbours

:::write twice proof | Every eigenvalue comes at least twice
Let $S$ and $T$ be alternating matrices with $n$ rows over a field, and let $S$ be invertible. Put $C=S^{-1}T$.

1. Why is $n$ even?
2. Show that for every number $\lambda$ the matrix $T-\lambda S$ is alternating, and that it has the same kernel as $C-\lambda$.
3. Conclude that no eigenvalue of $C$ has only one line of eigenvectors.
+++ hint
Which ranks can $T-\lambda S$ have?
+++
1. $S$ has the rank $n$, and the rank of an alternating matrix is even.

2. Sums and multiples of alternating matrices are alternating. And $T-\lambda S=S\,(C-\lambda)$. As $S$ is invertible, both have the same kernel.

3. The rank of $T-\lambda S$ is even and $n$ is even. So the kernel has an even dimension. If $\lambda$ is an eigenvalue, this dimension is not $0$, so it is at least $2$.
:::
