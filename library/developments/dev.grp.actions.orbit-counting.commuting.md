---
id: dev.grp.actions.orbit-counting.commuting
title: How likely is it that two elements commute?
status: draft
commission: commuting in docs/proposals/levels/designs/orbit-counting.yaml
purpose: >-
  For a reader who knows conjugacy classes and centralisers: why the chance that two elements of a finite group commute
  is the number of classes divided by the order, why it is never strictly between five eighths and one, and why only
  finitely many finite groups have a given number of classes.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.actions.orbit-counting, capability: apply}
  - {atom: grp.cosets.class-size-is-index, capability: apply}
  - {atom: grp.cosets.central-quotient-not-prime, capability: state}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
mathematics: dev.grp.actions.orbit-counting.commuting/mathematics.yaml
---

Choose two symmetries of a square at random, each of the eight with the same chance, and the second without regard to the first. How likely is it that they commute?

One can see it in [a table][^grid] with a mark for each pair that commutes. There are $64$ pairs, and $40$ of them have a mark. So the chance is $\frac{40}{64} = \frac58$.

[^grid]: ![grid]
  The pairs of symmetries of a square. The rows and columns are in the order $e, r^2, r, r^3, s, r^2s, rs, r^3s$, where $r$ is a quarter turn and $s$ is a reflection. A filled square means that the two commute.

If a finite group is abelian, the chance is $1$. Can one come nearer to $1$ than with the square, without reaching it? Can the chance be $90$ percent?

:::write guess short | A guess
What do you expect: do the possible chances come as near to $1$ as one likes, or is there a gap? Give a reason, even if it is only a feeling.
:::

## Counting the pairs

Let $G$ be a finite group. In the row of $x$ the marks stand at the elements that commute with $x$. They form the centraliser $C_G(x)$. So the number of commuting pairs is the sum of the orders of all centralisers.

:::pause
How do the elements of one conjugacy class contribute to this sum? Let the class of $x$ have $m$ elements.
+++
The size of the class is the index of the centraliser. So $|C_G(x)| = |G|/m$. The other elements of the class have classes of the same size, for it is the same class. So each of the $m$ elements contributes $|G|/m$, and together they contribute $|G|$.
:::

So each class contributes the same number, whether it is large or small.

:::atom grp.actions.commuting-pairs | Classes count the pairs
Let $G$ be a finite group with $k$ conjugacy classes. Then there are $k|G|$ pairs $(x, y)$ of elements of $G$ with $xy = yx$. So two elements that are chosen at random, independently and each with the same chance, commute with probability

$$\frac{k}{|G|} .$$
:::

:::atom grp.actions.commuting-pairs.proof-orbit-counting-for-conjugation | The average, seen again
Let $G$ act on itself by conjugation. The orbits are the $k$ classes. An element $x$ fixes $y$ if $xyx^{-1} = y$, that is, if $x$ and $y$ commute. So the number of commuting pairs is the sum over all $x$ of the number of points that $x$ fixes. The number of orbits is the average number of fixed points. So this sum is $k|G|$.
:::

::proofs two-proofs

The symmetries of the square have five classes: $\lbrace e \rbrace$, the half turn, the two quarter turns, the two reflections in the diagonals, and the other two reflections. And $\frac{5 \cdot 8}{64} = \frac58$.

::drills count-the-pairs

:::atom grp.cosets.eg-commuting-fractions | Three small groups

| group | order | elements that commute with all | classes | chance |
|---|---|---|---|---|
| $S_3$ | $6$ | $1$ | $3$ | $\frac12$ |
| $D_4$, the symmetries of a square | $8$ | $2$ | $5$ | $\frac58$ |
| $Q_8$, the quaternion group | $8$ | $2$ | $5$ | $\frac58$ |

The group $Q_8$ has the elements $\pm 1, \pm i, \pm j, \pm k$ with $i^2 = j^2 = k^2 = ijk = -1$. Its classes are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$ and $\lbrace \pm k \rbrace$.
:::

## A gap below one

Suppose that the finite group $G$ is not abelian. How large can the chance be?

The rows of the table of commuting pairs are of two kinds. If $x$ commutes with everything, its row is full. These $x$ form the *centre* $Z(G)$. For every other $x$ the centraliser is a subgroup different from $G$.

:::pause
How many marks can there be in the row of an element that is not in the centre?
+++
The order of the centraliser divides $|G|$ and is smaller than $|G|$. So it is at most $\frac{|G|}{2}$. At least half of the row is empty.
:::

And how large can the centre be? If the quotient $G/Z(G)$ is cyclic, $G$ is abelian: every element is then $g^ic$ with one fixed $g$ and some $c$ in the centre, and two such elements commute, since powers of $g$ commute with each other and $c$ with everything. A group with one, two or three elements is cyclic. So if $G$ is not abelian, the index of the centre is at least $4$. So at most a quarter of the rows are full.

:::atom grp.cosets.commuting-probability | At most five eighths
Let $G$ be a finite group that is not abelian. Two elements chosen at random, independently and each with the same chance, commute with probability at most $\frac58$. The value $\frac58$ is reached exactly when the centre has index $4$.
:::

:::atom grp.cosets.commuting-probability.proof-bound-centralisers-and-centre | Full rows and half rows
Let $n = |G|$, and let $z$ be the number of elements in the centre. The $z$ rows of central elements have $n$ marks each. The other $n - z$ rows have at most $\frac n2$ marks each. So the number of marks is at most

$$zn + (n - z)\frac n2 = \frac{n(n + z)}{2} .$$

As $z \le \frac n4$, this is at most $\frac n2 \cdot \frac{5n}{4} = \frac58 n^2$.

*When is it reached?* If the number of marks is $\frac58 n^2$, then $z = \frac n4$. Conversely, let $z = \frac n4$, and let $x$ be outside the centre. Its centraliser contains the centre and also $x$. So it is larger than the centre and smaller than $G$. Its index divides $4$ and is neither $4$ nor $1$. So it is $2$, and each of these rows has exactly $\frac n2$ marks. So both estimates are equalities.
:::

The proof can be read from [a square][^bound]: at most a quarter of the rows are full, and the others are at most half full. That makes at most $\frac14 + \frac34 \cdot \frac12 = \frac58$.

[^bound]: ![bound]
  The largest part of the table that can have marks if the group is not abelian. The picture shows only how many marks there can be. In a real table the half rows are filled in different places.

So a finite group that is not abelian cannot be nearly abelian in this sense. Between $\frac58$ and $1$ [there is nothing][^elsewhere].

[^elsewhere]: If the centre has index $4$, the four classes modulo the centre form a group in which every square is the identity. Name them by the four pairs of bits, each by another pair, and the centre by $(0, 0)$. Two elements in the classes $(x_1, x_2)$ and $(y_1, y_2)$ commute exactly if $x_1y_2 - x_2y_1$ is even, that is, if one class is the centre or both are the same. This is [a perpendicularity in which every vector is perpendicular to itself](/read/dev.lin.nearest.form.perpendicular-to-itself).

:::recall guess
Did you expect a gap? There are two reasons for it. By Lagrange's theorem a centraliser that is not the whole group has at most half of the elements. And $G/Z(G)$ is not cyclic, so the centre has at most a quarter.
:::

:::pause
Is there a group with a thousand times as many elements as the group of the square and with the same chance $\frac58$?
+++
Yes. Take the pairs $(g, a)$ with a symmetry $g$ of the square and an element $a$ of an abelian group with $1000$ elements, and multiply them entry by entry. Two pairs commute exactly when their first entries commute. So the chance is the same.
:::

::drills the-gap

## Few classes

If one knows that a finite group has only a few classes, what can one say about the group? The size of the group is not given. But it is hidden in the classes.

Let $x_1, \ldots, x_k$ be representatives of the classes, with $x_1 = e$, and let $c_i$ be the number of elements that commute with $x_i$. The class of $x_i$ has $\frac{|G|}{c_i}$ elements, and the sum of all these numbers is $|G|$. Divide by $|G|$:

$$1 = \frac{1}{c_1} + \frac{1}{c_2} + \cdots + \frac{1}{c_k} .$$

So the number $1$ is a sum of $k$ fractions with numerator $1$. And the first of the denominators is $c_1 = |G|$, for everything commutes with $e$. It is the largest one, since no $c_i$ is greater than $|G|$.

:::pause
Find all ways to write $1$ as a sum $\frac1a + \frac1b + \frac1c$ with positive integers $a \le b \le c$.
+++
The first fraction is the largest, so it is at least $\frac13$. And it is less than $1$. So $a$ is $2$ or $3$. If $a = 3$, all three are $\frac13$. If $a = 2$, the other two have the sum $\frac12$, so $\frac1b$ is at least $\frac14$ and less than $\frac12$. So $b$ is $3$ or $4$. This gives

$$\frac12 + \frac13 + \frac16, \qquad \frac12 + \frac14 + \frac14, \qquad \frac13 + \frac13 + \frac13 .$$
:::

:::note
![search]
The search as a tree. At each step the largest of the remaining fractions is chosen, and there are only a few choices.
:::

The largest denominator is the order. So a finite group with three classes has $6$, $4$ or $3$ elements. The first sum belongs to [the group $S_3$][^fractions]. The second one belongs to no group. Its denominators $4$, $4$, $2$ would mean that two elements commute with everything. Then the centre has index $2$, which cannot happen, as we have seen. The third belongs to the cyclic group with three elements.

[^fractions]: ![fractions]
  The six elements of $S_3$ in their three classes: $e$, the two three-cycles, and the three transpositions. They are $\frac16$, $\frac13$ and $\frac12$ of the group, and these add up to $1$.

:::atom grp.actions.few-classes | One, two or three classes
Let $G$ be a finite group.

1. $G$ has exactly one class if and only if $G = \lbrace e \rbrace$.
2. $G$ has exactly two classes if and only if $|G| = 2$.
3. $G$ has exactly three classes if and only if it is cyclic of order $3$ or isomorphic to $S_3$.
4. If $|G| \ge 3$, then $G$ has at least three classes.
:::

For one class the equation is $1 = \frac{1}{c_1}$, so $|G| = 1$. For two classes the equation is $1 = \frac1a + \frac1b$, and only $\frac12 + \frac12$ is possible, so $|G| = 2$. And a group with two elements is abelian and has two classes. A group with three elements is cyclic, and as it is abelian, it has three classes. Now let $G$ have three classes and six elements. As we saw, the classes have $1$, $2$ and $3$ elements. Let $G$ act by conjugation on the class with three. The centraliser of each $x$ in it has $6/3 = 2$ elements, so it is $\lbrace e, x \rbrace$. Only $e$ lies in all three centralisers. So different elements of $G$ permute the three points differently, and as there are six permutations, $G$ is isomorphic to $S_3$. And $S_3$ has three classes. The last statement follows from the first two.

The same argument works for every number of classes. For three fractions we found a bound for the first denominator, then one for the second. We can always go on like this.

:::atom grp.actions.unit-fraction-equation-finite | Finitely many ways
Let $q$ be a positive rational number and $k \ge 1$. The equation

$$q = \frac{1}{m_1} + \cdots + \frac{1}{m_k}$$

has only finitely many solutions in positive integers.
:::

For $k = 1$ there is at most one solution. In general, the largest of the $k$ fractions is at least $\frac qk$. So its denominator is at most $\frac kq$, and there are only finitely many choices for it and for its place in the sum. Take this fraction away. If what is left is not positive, there is no solution with this choice. Otherwise it is an equation of the same kind with $k - 1$ fractions and another $q$. So one can argue by induction, and for this it is good that we have allowed every $q$ and not only $1$.

::drills unit-fractions

:::atom grp.actions.finitely-many-groups-with-k-classes | Finitely many groups
For each $k \ge 1$ there are, up to isomorphism, only finitely many finite groups with exactly $k$ conjugacy classes.
:::

:::atom grp.actions.finitely-many-groups-with-k-classes.proof-bounded-denominators | The order is a denominator
The numbers $c_1, \ldots, c_k$ solve the equation with $q = 1$. There are finitely many solutions, so there is a largest number $M_k$ that occurs in any of them. As $|G| = c_1$, we have $|G| \le M_k$. And for each order there are only finitely many groups up to isomorphism, since there are only finitely many ways to fill a multiplication table.
:::

How good is the bound? One can find all solutions for small $k$ in the same way as for $k = 3$, by hand or with a computer.

:::atom grp.actions.eg-unit-fraction-solutions | The largest denominators

| $k$ | solutions with $m_1 \le \cdots \le m_k$ | largest denominator $M_k$ |
|---|---|---|
| $1$ | $1$ | $1$ |
| $2$ | $1$ | $2$ |
| $3$ | $3$ | $6$ |
| $4$ | $14$ | $42$ |
| $5$ | $147$ | $1806$ |
:::

For $k = 3$ the bound is reached, by $S_3$. For $k = 4$ it is far away. The largest finite group with four classes [is known to be](/atom/x.grp.actions.classes-and-subgroups.16) $A_4$, the group of the even permutations of four points, with only twelve elements. The equation knows only the sizes. The group has to do more than to satisfy the equation.

:::pause
We have always said "finite". Where did we use it in this last part?
+++
We divided by $|G|$. For infinite groups the equation has no meaning. We used it again when we said that there are only finitely many ways to fill a multiplication table. And without the word "finite" the number of classes gives no bound for the order: [there are infinite groups](/atom/x.grp.trees.two-classes) in which all elements except $e$ are conjugate, so that there are only two classes.
:::

::drills read-the-equation

::live grp-actions/ones

## What to take with you

- To count pairs, sort them by the first member. Then ask which first members contribute equally.
- The number of conjugacy classes, divided by the order, tells how near a finite group is to being abelian.
- Subgroups cannot be almost everything: a proper subgroup of a finite group has at most half of the elements. This is why the chance has a gap below $1$.
- If $1$ is a sum of a given number of fractions with numerator $1$, begin with the largest one. It cannot be small.

:::write whole-proof proof | Five eighths, with nothing in front of you
Let $G$ be a finite group that is not abelian. Prove that at most $\frac58$ of all pairs $(x, y)$ of elements of $G$ satisfy $xy = yx$. You may use that $G/Z(G)$ is not cyclic, where $Z(G)$ is the centre.
+++ hint
How many $y$ commute with $x$, if $x$ lies in the centre, and if it does not? How large can the centre be?
+++
Let $n = |G|$ and $z = |Z(G)|$. If $x$ is in the centre, all $n$ elements $y$ commute with it. If not, those that commute with $x$ form a subgroup different from $G$, and by Lagrange's theorem it has at most $\frac n2$ elements. So there are at most
$$zn + (n - z)\frac n2 = \frac n2 (n + z)$$
pairs that commute.

The group $G/Z(G)$ is not cyclic. Groups with $1$, $2$ or $3$ elements are cyclic, so $\frac nz \ge 4$ and $z \le \frac n4$. So the number of pairs is at most $\frac n2 \cdot \frac{5n}{4} = \frac58 n^2$.
:::

## Problems

Here $\mathrm{cl}_G(x)$ is the conjugacy class of $x$ in $G$, $k(G)$ is the number of classes of $G$, and $C_G(x)$ is the centraliser of $x$. The *class equation* of a finite group writes its order as the sum of the sizes of its classes. In the third problem, groups are counted up to isomorphism.

::problem x.grp.actions.classes-and-subgroups.12

::problem x.grp.actions.classes-and-subgroups.18

::problem x.grp.actions.classes-and-subgroups.09

::problem x.grp.actions.classes-and-subgroups.19
