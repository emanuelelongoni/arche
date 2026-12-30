---
id: comb.matchings.pfaffian
status: draft
reading:
  - id: dev.lin.skew.square.six-numbers
    says: How one finds the Pfaffian as the volume of the highest power of a form, and a proof of the theorem from this.
  - id: dev.lin.skew.even.stakes
    says: Why alternating forms come in pairs, and why nothing is left to count for odd size.
  - id: dev.lin.det.permanent.all-signs-plus
    says: The same question for the determinant and the permanent. When can one count with signs?
says: |-
  A square matrix $A=(a_{ij})$ over a commutative ring is *alternating* if $a_{ji}=-a_{ij}$ and $a_{ii}=0$. Let it have $2n$ rows. Split the numbers $1,\ldots,2n$ into $n$ pairs, and multiply the $n$ entries $a_{ij}$ with $i<j$ that belong to the pairs. Draw the numbers in a row, and for each pair an arc above it. The sign is $+$ if the number of crossings of the arcs is even, and $-$ if it is odd. The sum over all ways to form pairs is the *Pfaffian* $\operatorname{Pf}A$. Then
  $$(\operatorname{Pf}A)^2=\det A .$$
  For $2n=4$ the Pfaffian is $a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}$.
needs: '[The determinant](/atom/lin.exterior.determinant). A *commutative ring* is a set in which one can add, subtract and multiply by the usual rules, with $ab=ba$. A way to split points into pairs along the lines of a graph is called a *perfect matching*.'
techniques:
  - name: Split off a pair
    says: 'If $a_{12}$ can be inverted, change the basis so that all others are perpendicular to the first two. This leaves a table with two rows less, as in the elimination for determinants.'
  - name: Compare for one matrix
    says: 'Both sides change in a known way if one passes from $A$ to $B^{\mathsf T}AB$. So one may bring $A$ into its simplest form first.'
  - name: Repair the signs
    says: 'To count matchings, put $1$ or $-1$ into the table, so that every term becomes $+1$. If this works, a determinant counts.'
neighbours:
  weaker:
    items:
      - atom: lin.exterior.determinant
        name: The determinant
        says: 'Every determinant is a Pfaffian, up to a sign: of a table that is $0$ in two of its four blocks.'
  stronger:
    items:
      - atom: comb.matchings.tutte-matrix
        name: Tutte's matrix
        says: 'With variables as entries the rank tells how many points a matching can cover at most.'
  elsewhere:
    items:
      - atom: lin.skew.volume
        name: The highest power of a form
        how: divided by $n!$
        says: 'For $\omega=\sum_{i<j}a_{ij}\,e_i\wedge e_j$ the $n$-th power is $n!\operatorname{Pf}A$ times the product of all $e_i$.'
  confused:
    items:
      - name: The square root of a number
        says: 'Over the real numbers one would take the positive root. The Pfaffian can be negative, and it changes its sign if two indices are exchanged.'
      - name: The same sum with all signs $+$
        says: 'It counts the matchings of every graph. But no change of the basis helps to calculate it.'
  next:
    items:
      - atom: lin.skew.odd-kernel
        name: Odd size
        says: 'There the determinant is $0$. The Pfaffians of the smaller tables, with alternating signs, solve $Ax=0$.'
      - atom: geo.mechanics.symplectic-determinant
        name: Matrices that keep the form
        says: They have the determinant $1$, and the Pfaffian is the shortest reason.
---

## Which root?

A number that is a square has two roots, $r$ and $-r$. If $\det A$ is a square, which of the two is the Pfaffian? For a single real matrix nobody can say. Both are right.

It is different if the entries are letters. Then $\det A$ is the square of a polynomial, and there are again two choices, $\operatorname{Pf}$ and $-\operatorname{Pf}$. But one can choose *once for all matrices*, so that the root is a polynomial in the entries. The definition takes the one in which the pairs $12,34,56,\ldots$ get the sign $+$.

:::pause
What happens to the Pfaffian if one exchanges the numbers of two points? What does this say about a form on a space without a chosen basis?
+++
It changes its sign. For $1$ and $2$ this is easy to see: the pairing $12\,|\,34\,|\cdots$ keeps its other factors, and $a_{12}$ becomes $a_{21}=-a_{12}$. In general $\operatorname{Pf}(B^{\mathsf T}AB)=\det B\cdot\operatorname{Pf}A$, and an exchange has the determinant $-1$.

So a form alone has no Pfaffian. One has to say in addition which product of basis vectors counts as the volume $1$. The determinant of the table depends on the basis too, but less: it does not notice an exchange.
:::

## The move it allows

The sum has $1\cdot3\cdot5\cdots(2n-1)$ terms. For $20$ points these are more than $650$ million. Nobody adds them. One splits off a pair.

:::write eliminate proof | One pair less
Let $a_{12}$ have an inverse.

1. Find for each $i\ge3$ numbers $\alpha,\beta$ such that $e_i'=e_i+\alpha e_1+\beta e_2$ satisfies $b(e_1,e_i')=b(e_2,e_i')=0$. Here $b(e_i,e_j)=a_{ij}$.
2. Show that $\operatorname{Pf}A=a_{12}\operatorname{Pf}A'$, where $A'$ has the rows and columns $3,\ldots,2n$ and the entries
$$a_{ij}'=a_{ij}+\frac{a_{1j}a_{2i}-a_{1i}a_{2j}}{a_{12}} .$$
3. Test this for four rows.
+++ hint
$b(e_1,e_i')=a_{1i}+\beta a_{12}$, and $b(e_2,e_i')=a_{2i}-\alpha a_{12}$.
+++ hint
In 2 use that $e_i'$ is perpendicular to $e_1$ and $e_2$, so $b(e_i',e_j')=b(e_i',e_j)$. The change of the basis has the determinant $1$.
+++
1. $\beta=-\frac{a_{1i}}{a_{12}}$ and $\alpha=\frac{a_{2i}}{a_{12}}$.

2. Pass to the basis $e_1,e_2,e_3',\ldots,e_{2n}'$. The matrix $B$ of the change is triangular with $1$ on the diagonal. So $\det B=1$, and the Pfaffian stays the same. In the new table $1$ is connected only with $2$. So only pairings with the pair $12$ count, and its arc crosses no other one. The new entries are
$$b(e_i',e_j')=b(e_i',e_j)=a_{ij}+\alpha a_{1j}+\beta a_{2j},$$
and this is the formula.

3. $a_{12}a_{34}'=a_{12}a_{34}+a_{14}a_{23}-a_{13}a_{24}$. This is the Pfaffian.
:::

If $a_{12}=0$, one exchanges points first, and the sign changes. If a whole row is $0$, the Pfaffian is $0$. So over a field one needs about as many steps as for a determinant.

:::pause
Let all entries above the diagonal be $1$, with $2n$ rows. What is the Pfaffian? What does this say about crossings?
+++
$a_{ij}'=1+\frac{1-1}1=1$. So the smaller table looks the same, and in the end $\operatorname{Pf}A=1$.

Each pairing contributes its sign. So *among all ways to split $2n$ points into pairs, those with an even number of crossings are exactly one more than those with an odd number.* For $2n=4$ they are $2$ and $1$, for $2n=6$ they are $8$ and $7$.
:::

::live lin-skew/arcs

::drills eliminate

## Every determinant is one

Let $M$ be any matrix with $n$ rows and $n$ columns. Put it into the upper right corner of a larger table:
$$A=\begin{pmatrix}0&M\\-M^{\mathsf T}&0\end{pmatrix} .$$
The points $1,\ldots,n$ are connected only with $n+1,\ldots,2n$. So a pairing that counts is a permutation $\sigma$, with $i$ joined to $n+\sigma(i)$. For $\sigma=1$ any two arcs cross.

:::pause
What is $\operatorname{Pf}A$ for this table? Say it first for $M=1$, and then in general.
+++
For $M=1$ there is one pairing, and it has $\frac{n(n-1)}2$ crossings. So the Pfaffian is $s=(-1)^{n(n-1)/2}$.

In general it is $s\cdot\det M$. For $i<j$ the arcs of $i$ and $j$ cross exactly if $\sigma(i)<\sigma(j)$. So the crossings are all $\frac{n(n-1)}2$ pairs $i<j$ except those that $\sigma$ turns over. The sign is $s$ times the sign of $\sigma$.
:::

So the determinant is the special case in which the points are split into two sides, and each point looks for a partner on the other side. The Pfaffian does not need the two sides. In this sense the Pfaffian is the more general one, and not a trick for a special kind of determinants.

## Count with it

A table with $1$ for each line of a graph gives the number of perfect matchings only if no signs disturb. Can one repair the signs?

Take [a ladder][^ladder] with $n$ rungs. [We counted its matchings with a determinant before](/read/dev.lin.det.permanent.all-signs-plus), after painting the points black and white. Here no colours are needed. Its perfect matchings are the ways to cover a strip of $2$ by $n$ squares with dominoes. Call the upper points $1,3,5,\ldots$ and the lower ones $2,4,6,\ldots$, from left to right. A domino on a rung joins $2k-1$ and $2k$. Dominoes that lie flat join $2k-1$ with $2k+1$, or $2k$ with $2k+2$.

[^ladder]: ![ladder]
  The ladder with three rungs has three perfect matchings.

:::write ladder proof | A determinant that counts dominoes
1. Show that flat dominoes always lie in pairs, one exactly above the other.
2. Show that the sign of a matching is $(-1)^m$, where $m$ is the number of these pairs.
3. Give the entries $1$ and $-1$ so that $\operatorname{Pf}A$ is the number of matchings.
4. Let $F_n$ be this number. Show that $F_n=F_{n-1}+F_{n-2}$ for $n\ge3$, and find $F_6$ and the determinant of the table for $n=6$.
+++ hint
In 1 start at the left end.
+++ hint
In 2 draw the arcs. Which of them cross?
+++
1. Look at the first rung. Either there is a domino on it, or both of its points are joined to the right. Then two flat dominoes lie one above the other. Take away the rung or the two rungs, and go on with the rest.

2. By 1 the points are covered in blocks of neighbouring numbers: $\{2k-1,2k\}$ with one arc, or $\{2k-1,2k,2k+1,2k+2\}$ with the arcs from $2k-1$ to $2k+1$ and from $2k$ to $2k+2$. Arcs of different blocks do not cross. The two arcs of a block of the second kind cross once.

3. Put $1$ for the rungs and for the flat lines above, and $-1$ for the flat lines below, for $i<j$. A matching with $m$ pairs of flat dominoes then has the product $(-1)^m$ and the sign $(-1)^m$. So each matching contributes $1$.

4. If a domino stands on the first rung, there are $F_{n-1}$ ways for the rest. Otherwise there are $F_{n-2}$. With $F_1=1$ and $F_2=2$ we get $3$, $5$, $8$, $13$. So $F_6=13$, and the determinant is $169$.
:::

For which graphs does this work? Kasteleyn proved in the 1960s that one can choose the signs for every graph that can be drawn in the plane without crossings. We only say this here and do not prove it. It does not work for all graphs.

:::pause
Three houses are joined to three wells, each to each. Why can no signs make all six matchings count $+1$?
+++
By the section before, the Pfaffian is $\pm\det M$ with a matrix $M$ of nine signs. All six terms of $\det M$ would have to be equal, all $1$ or all $-1$. Multiply the three terms of the even permutations: each of the nine entries occurs once, so the product is $P$, the product of all nine. Multiply the three terms of the odd ones: again each entry occurs once, but there are three minus signs, so it is $-P$. If all terms were equal, the two products would be equal. This is a contradiction.
:::

::drills signs

## Why must the diagonal be zero?

Where one can divide by $2$, the rule $a_{ii}=-a_{ii}$ already says $a_{ii}=0$. But if $1+1=0$, it says nothing. Let $A=\begin{pmatrix}1&1\\1&1\end{pmatrix}$ over the field with two elements. Then $a_{ji}=-a_{ij}$ holds everywhere. The Pfaffian would be $a_{12}=1$, but $\det A=0$. So the condition on the diagonal cannot be left out.

And one does not lose a theorem in such rings. For letters with whole coefficients $(\operatorname{Pf}A)^2=\det A$ is an identity between polynomials. One may put in elements of any commutative ring.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.lin.skew.tournament

:::write leave-row proof | Develop along the first row
Let $A$ have $2n\ge2$ rows. Let $A_{1j}$ be the table without the rows and columns $1$ and $j$.

1. Show that $\operatorname{Pf}A=\sum_{j=2}^{2n}(-1)^j\,a_{1j}\operatorname{Pf}A_{1j}$.
2. Let $a_{ij}=x_i+x_j$ for $i<j$, with $2n=4$. Calculate the Pfaffian with 1. Is it divisible by $x_1+x_2$?
+++ hint
How many arcs cross the arc from $1$ to $j$, modulo $2$?
+++
1. Sort the pairings by the partner $j$ of $1$. Between $1$ and $j$ there are $j-2$ points. An arc that crosses the arc $1j$ has exactly one end among them, and an arc that does not cross it has none or two. So the number of crossings with $1j$ is even or odd like $j-2$, so like $j$. The other crossings are those of the pairing that is left. This gives the sign $(-1)^j$.

2. $\operatorname{Pf}A=(x_1+x_2)(x_3+x_4)-(x_1+x_3)(x_2+x_4)+(x_1+x_4)(x_2+x_3)$. Multiply out:
$$\begin{aligned}&x_1x_3+x_1x_4+x_2x_3+x_2x_4\\&-x_1x_2-x_1x_4-x_2x_3-x_3x_4\\&+x_1x_2+x_1x_3+x_2x_4+x_3x_4 .\end{aligned}$$
What is left is $2x_1x_3+2x_2x_4$. It is not divisible by $x_1+x_2$ with real coefficients: put $x_2=-x_1$, and $2x_1(x_3-x_4)$ is left, which is not $0$.
:::
