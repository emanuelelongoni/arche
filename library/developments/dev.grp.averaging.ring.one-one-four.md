---
id: dev.grp.averaging.ring.one-one-four
title: What does a group become if one may also add?
status: draft
commission: the reading "what-group-algebra" of the inquiry "complete-reducibility" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.averaging.ring.one-one-four/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.grp.averaging.split.centre-of-six, dev.grp.averaging.commute.two-numbers, dev.grp.actions.class-equation.conjugating-itself, dev.ring.splitting.idempotent.one-element]
---

Take the six permutations of three things. Now allow sums, such as $2g - 3h$, with complex numbers in front. Two such sums are multiplied by multiplying out, and $gh$ is the product in the group. This gives a ring. It has the dimension six, and it is not easy to calculate in: $gh$ and $hg$ may be different, and a product may be zero without a reason that one can see.

There are other rings of dimension six. Take a number, another number, and a matrix with two rows and two columns. Add and multiply each of the three by itself. The dimension is $1 + 1 + 4 = 6$.

*Is it an accident that both have the dimension six?*

::live grp-averaging/own-sum

:::write guess line | Write your guess
Six coefficients on the left, six numbers on the right. Can one find the coefficients again from the numbers? And if the sums for a group with eight elements are such a product of rings of matrices, too, which sizes could the matrices have?
:::

## Two elements

Begin with the smallest group that has more than one element. Its elements are $1$ and $t$, and $t^2 = 1$. The sums are $a + bt$.

:::pause
Calculate $\frac{1 + t}2 \cdot \frac{1 + t}2$, $\frac{1 - t}2 \cdot \frac{1 - t}2$ and $\frac{1 + t}2 \cdot \frac{1 - t}2$. What does this say about the ring?
+++
The first two are equal to their squares, and the third product is zero. Their sum is $1$. So these are [two idempotents that cut the ring in two](/read/dev.ring.splitting.idempotent.one-element). With $e = \frac{1 + t}2$ and $f = \frac{1 - t}2$ one has
$$a + bt = (a + b)\,e + (a - b)\,f .$$
So one may calculate with the pairs $(a + b, \, a - b)$, each entry by itself. The ring is $\mathbb C \times \mathbb C$.
:::

The two numbers $a + b$ and $a - b$ are what $a + bt$ does on two spaces of dimension one: $t$ is $1$ on the first one and $-1$ on the second. And one had to divide by $2$, the order of the group. Modulo $2$ there are only the four sums $0, 1, t, 1 + t$, and their squares are $0, 1, 1, 0$. So only $0$ and $1$ are idempotent, and nothing can be cut.

## What a sum does

From now on let $G$ be a finite group, and let all its representations be complex and of finite dimension. (Only the last problem has an infinite group.) The sums $\sum_g a_g\,g$ with complex $a_g$ form the *group algebra* $\mathbb C[G]$. If $G$ acts on a space $V$ by $\rho$, then a sum acts, too, by the matrix $\sum_g a_g\,\rho(g)$. And a product of sums acts by the product of the matrices.

The permutations of three things have three irreducible representations that we know. We call them their *pieces*. On the first one every $g$ is $1$. On the second one $g$ is its sign, $1$ or $-1$. The third one is the plane of [the lists with the sum zero](/read/dev.grp.averaging.commute.two-numbers). So each sum gives two numbers and a matrix with four entries:

$$\sum_g a_g\,g \ \longmapsto \ \Big(\sum_g a_g, \ \ \sum_g \operatorname{sgn}(g)\,a_g, \ \ \sum_g a_g\,\rho(g)\Big) .$$

Six numbers go in, and six come out. *But does anything get lost?*

:::pause
Let a sum $x$ in $\mathbb C[G]$ act as zero on every piece that the finite group $G$ can have. Show that $x = 0$. On which space would you let it act?
+++
On the group algebra itself, by multiplication from the left. This space is a sum of pieces, for we may divide by $|G|$. So $x$ acts as zero on it. But $x$ times $1$ is $x$. So $x = 0$.
:::

So all pieces together see every sum. The group algebra, on which the group acts by multiplication from the left, is the test from which nothing can hide. It remains to count.

## How often does each piece occur?

The group algebra, with $G$ acting from the left, is the *regular representation*, and it is a sum of pieces. Which pieces occur, and how often? Let $V$ be any piece of $G$, that is, any irreducible complex representation of finite dimension. Two pieces are of the same *kind* if they are isomorphic. We need [Schur's lemma](/atom/grp.extensions.schur-lemma): a linear map between two pieces that commutes with the group is zero if they are of different kinds, and between pieces of the same kind all such maps are the multiples of one isomorphism. Now find the dimension of the space of all linear maps $T : \mathbb C[G] \to V$ that commute with the group, in two ways.

:::pause
*First way.* $T$ is known if one knows where one single element goes. Which one? And what may its image be?
+++
The element $1$. For then $T(g) = \rho(g)\,T(1)$ for all $g$. And $T(1)$ may be any vector $v$ of $V$: the map $\sum a_g\,g \mapsto \sum a_g\,\rho(g)v$ commutes with the group. So these maps form a space of the dimension $\dim V$.
:::

:::pause
*Second way.* Write $\mathbb C[G]$ as a sum of pieces. What may $T$ do on each of them, by Schur's lemma?
+++
On a piece of another kind than $V$ it is zero. On a piece of the kind $V$ it is a number times a fixed isomorphism. So there is one free number for each piece of the kind $V$.
:::

The two results are equal:

*A piece of the dimension $d$ occurs exactly $d$ times in the group algebra.*

So every kind of piece occurs, and there are finitely many kinds. Let $d_1, \dots, d_r$ be their dimensions. The $i$-th kind fills [$d_i$ blocks of the length $d_i$][^blocks]. Together

$$|G| = d_1^2 + \dots + d_r^2 .$$

[^blocks]: ![blocks]
  The six permutations of three things act on their own algebra. In a good basis each of them is a matrix with the blocks $1$, $1$, $2$, $2$. The two large blocks are equal.

Now the riddle is solved. Choose *one* piece $V_i$ of each kind. In suitable bases pieces of the same kind have the same matrices, so the others would tell nothing new. The chosen pieces together give a map from $\mathbb C[G]$ to a product of $r$ rings of matrices. It loses nothing, and both sides have the dimension $d_1^2 + \dots + d_r^2$. So it is one-to-one and onto.

:::atom grp.chars.group-algebra | A group with sums is a product of matrix rings
Let $G$ be a finite group, and let $d_1, \dots, d_r$ be the dimensions of its irreducible complex representations, one from each kind. Then
$$\mathbb C[G] \cong M_{d_1}(\mathbb C) \times \dots \times M_{d_r}(\mathbb C) .$$
So $|G| = d_1^2 + \dots + d_r^2$. The number $r$ of the kinds is the number of conjugacy classes of $G$.
:::

This is *Wedderburn's theorem* for the group algebra. There is [another proof](/atom/grp.chars.group-algebra.proof), and it is worth knowing. A map from the group to itself that commutes with all multiplications from the left is a multiplication from the right. The same holds with sums. So the ring can be found again from the maps that commute with it, and these are known from Schur's lemma.

::drills blocks

## As many kinds as classes

Where do the conjugacy classes come from? Compare what commutes with everything, on both sides.

:::pause
Which matrices in $M_d(\mathbb C)$ commute with all others? And when does a sum $\sum_g a_g\,g$ commute with all elements $h$ of the group?
+++
Only the numbers times the identity do. For let $E_{ij}$ be the matrix with a single $1$ in the row $i$ and the column $j$. A matrix that commutes with all $E_{ii}$ is diagonal. If it also commutes with $E_{ij}$, its diagonal entries at $i$ and at $j$ are equal. So in the product of $r$ rings of matrices, what commutes with everything has the dimension $r$.

$h\left(\sum a_g\,g\right)h^{-1} = \sum a_g\,hgh^{-1}$. This is the same sum exactly if $g$ and $hgh^{-1}$ always have the same coefficient. So the coefficients are constant on each class, and there is one free number for each class.
:::

So $r$ is the number of classes. The permutations of three things have three classes: the identity, the three exchanges and the two turns. *So we have not forgotten a piece.*

This makes a hard count easy. Take three different cards that lie in order, and let two of them change places, again and again, each time any two. How many sequences of $k$ exchanges bring them back into this order? Let $x$ be the sum of the three exchanges. The answer is the coefficient of $1$ in $x^k$.

:::pause
The sum $x$ commutes with everything, so it is a number on each piece: $3$, $-3$ and $0$ on the pieces of the dimensions $1$, $1$ and $2$. (On the plane each exchange has the trace $1 - 1 = 0$, so the number there is $0$.) Multiplication by $\sum_g a_g\,g$ on the whole algebra has the trace $6a_1$. Why? Now compute the trace of $x^k$ in a second way.
+++
Multiplication by $g \ne 1$ moves every element of the group, so its trace is $0$, and for $g = 1$ it is $6$.

The algebra contains each piece as often as its dimension. So the trace of $x^k$ is $1 \cdot 3^k + 1 \cdot (-3)^k + 4 \cdot 0^k$. For $k \ge 1$ there are $\frac{3^k + (-3)^k}6$ sequences: none for odd $k$, $3$ for $k = 2$ and $27$ for $k = 4$. *Orders of cards are no numbers, and still powers of numbers count them.*
:::

With the sum of the squares and the number of classes one can often find all dimensions without knowing a single piece. The dimension one occurs at least once, since every group has the piece on which each $g$ is $1$.

:::pause
A group with eight elements that is not abelian has five classes. Why? Which dimensions do its pieces have?
+++
*Five classes.* As $8$ is a power of a prime, [the centre has more than one element](/read/dev.grp.actions.class-equation.conjugating-itself). Let $g$ be not in the centre. The elements that commute with $g$ form a subgroup. It contains the centre and $g$, and it is not the whole group. So the orders of the centre and of this subgroup can only be $2$ and $4$. So two elements have a class of their own, and the other six lie in classes with $\frac84 = 2$ elements. Together there are $2 + 3 = 5$ classes.

*The dimensions.* Five squares have the sum $8$. A square is at most $4$, for $9$ is too large. With $k$ times $4$ and $5 - k$ times $1$ one gets $4k + 5 - k = 8$, so $k = 1$. The dimensions are $1, 1, 1, 1, 2$.
:::

[The turns of a regular tetrahedron](/atom/grp.zoo.a4-tetrahedron) are twelve, in four classes with $1$, $3$, $4$ and $4$ elements. So [$12 = 1 + 1 + 1 + 9$][^squares]. There are $24$ permutations of four things. If one conjugates a permutation, one only renames the things in its cycles. So two of them are in one class exactly if their cycles have the same lengths, and there are [five classes](/atom/grp.permutations.eg-conjugacy-classes-of-s4), for $1 + 1 + 1 + 1$, $2 + 1 + 1$, $2 + 2$, $3 + 1$ and $4$. You find the five dimensions in the drills.

[^squares]: ![squares]
  Twelve as $1 + 1 + 1 + 9$. There is no other way to write twelve as a sum of four squares other than zero. Begin with four ones. Eight is missing. To replace a one by $4$ adds $3$, and by $9$ it adds $8$. Eight is no multiple of $3$, so there must be a nine, and then nothing is missing.

## What the algebra forgets

Can one find the group again from its algebra?

The abelian groups with eight elements all have the algebra $\mathbb C \times \dots \times \mathbb C$ with eight factors, for [their pieces are lines](/atom/grp.extensions.irreducibles-of-abelian-groups). [Up to isomorphism](/atom/grp.classification.order-8) there are three such groups. And there are two groups with eight elements that are not abelian, the symmetries of a square and the group of the quaternions. By the calculation above both have the algebra

$$\mathbb C \times \mathbb C \times \mathbb C \times \mathbb C \times M_2(\mathbb C) .$$

*So the complex algebra knows the numbers $d_i$ and nothing else.* It is built from them. And they can be found from it: look at the idempotents $e \ne 0$ that commute with everything and are not a sum of two others of this kind. In the product of matrix rings these are the identities of the single factors, and $e\,\mathbb C[G]$ has the dimension $d_i^2$. What the algebra does not know is which elements of the ring were the group. With real coefficients one sees a little more: the two groups of the last example then have [different algebras][^real].

[^real]: In both groups let $z$ be the element other than $1$ that commutes with all others. The idempotents $\frac{1 + z}2$ and $\frac{1 - z}2$ cut the real algebra in two parts of dimension four. In the first part $z$ is $1$, and it is the algebra of a group with four elements in which each is its own inverse, so $\mathbb R \times \mathbb R \times \mathbb R \times \mathbb R$. In the second part $z$ is $-1$. For the group of the quaternions the elements $1, i, j, k$ give a basis there, with the products of the quaternions, and each quaternion other than zero has an inverse. So in the whole algebra $x^2 = 0$ only for $x = 0$. For the symmetries of the square let $R$ be the turn by $90^\circ$ and $S$ a mirroring. The matrices $1, R, S, RS$ are linearly independent, so the second part is the ring of all real matrices with two rows and two columns. And there $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ is not zero, but its square is.

::drills idempotents

:::write whole-proof proof | The sum of the squares, from memory
Let $G$ be a finite group with the irreducible complex representations $V_1, \dots, V_r$, one from each kind, of the dimensions $d_1, \dots, d_r$. Show without looking back that $|G| = d_1^2 + \dots + d_r^2$. You may use that every complex representation of finite dimension is a sum of irreducible ones, and Schur's lemma.
+++ hint
How often does $V_i$ occur in $\mathbb C[G]$? Count the maps $\mathbb C[G] \to V_i$ that commute with the group.
+++
Let $G$ act on $\mathbb C[G]$ by multiplication from the left, and write this space as a direct sum of irreducible subspaces. Let $m_i$ of them be isomorphic to $V_i$. (This sum has at most $|G|$ parts, because each has at least the dimension one.)

Consider the space of all linear maps $T : \mathbb C[G] \to V_i$ that commute with $G$.

*It has the dimension $d_i$.* $T(g) = T(g \cdot 1) = \rho(g)T(1)$, so $T$ is known from $T(1)$. Each $v \in V_i$ occurs as $T(1)$: put $T\left(\sum a_g\,g\right) = \sum a_g\,\rho(g)v$. Then $T(hg) = \rho(h)\rho(g)v = \rho(h)T(g)$.

*It has the dimension $m_i$.* $T$ is given by its restrictions to the parts of this direct sum, and these may be chosen freely among the maps that commute with $G$. By Schur's lemma a restriction is zero, if the subspace is not isomorphic to $V_i$. Otherwise it is a number times a fixed isomorphism.

So $m_i = d_i$. Each $V_i$ occurs, and each irreducible subspace is isomorphic to one of the $V_i$. So $|G| = \dim \mathbb C[G] = \sum m_i d_i = \sum d_i^2$.
:::

:::recall guess
One can find the coefficients again, because a sum that acts as zero on all pieces is zero. For eight elements the squares of the sizes have the sum $8$, and at least one size is $1$: eight matrices of size $1$, or four of size $1$ and one of size $2$. (In the picture of the group that acts on its own algebra the block of size $2$ stands twice.) This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let a finite group act on its complex group algebra by multiplication from the left. Every kind of piece occurs there, as often as its dimension. So the squares of the dimensions have the sum $|G|$.
- To count, look at maps that commute with the group. One way asks where $1$ goes, and the other one uses Schur's lemma.
- For a finite group a sum that acts as zero on all pieces is zero. So the algebra is a product of rings of matrices, one for each kind of piece.
- What commutes with everything counts the kinds of pieces on one side and the conjugacy classes on the other.
:::

## Problems

::problem x.grp.chars.order-p-cubed

::problem x.grp.extensions.representations-and-maschke.09

:::write cut-out proof | Cutting out a line
Let $G$ be a finite group, and let $\chi$ be a homomorphism from $G$ to the complex numbers other than zero. Put
$$e_\chi = \frac1{|G|}\sum_{g \in G} \chi(g)^{-1}\,g \ \in \mathbb C[G] .$$

(a) Show that $h\,e_\chi = \chi(h)\,e_\chi$ for $h \in G$, and that $e_\chi^2 = e_\chi$.

(b) Let $\psi \ne \chi$ be a second homomorphism of this kind. Show that $e_\psi\,e_\chi = 0$, and conclude that $\sum_g \psi(g)^{-1}\chi(g) = 0$.

(c) Let $G$ be abelian. Show that each $x \in \mathbb C[G]$ is the sum of all $\hat x(\chi)\,e_\chi$, where $\hat x(\chi) = \sum_g a_g\,\chi(g)$ for $x = \sum_g a_g\,g$.
+++ hint
(b) Calculate $h\,e_\psi e_\chi$ in two ways.
+++ hint
(c) How many homomorphisms $\chi$ are there? What does $x\,e_\chi$ give?
+++
(a) $h\,e_\chi = \frac1{|G|}\sum_g \chi(g)^{-1}\,hg$. With $k = hg$ one has $\chi(g)^{-1} = \chi(h)\chi(k)^{-1}$. So this is $\chi(h)\,e_\chi$. Then $e_\chi^2 = \frac1{|G|}\sum_h \chi(h)^{-1}\,h\,e_\chi = \frac1{|G|}\sum_h \chi(h)^{-1}\chi(h)\,e_\chi = e_\chi$.

(b) By (a) $e_\psi e_\chi = \frac1{|G|}\sum_h \psi(h)^{-1}\,h\,e_\chi = c\,e_\chi$ with $c = \frac1{|G|}\sum_h \psi(h)^{-1}\chi(h)$. It is enough to show that $c = 0$. Choose $k$ with $\psi(k) \ne \chi(k)$. If one puts $kh$ in place of $h$, the sum does not change, and each term is multiplied by $\psi(k)^{-1}\chi(k)$. So $c = \psi(k)^{-1}\chi(k)\,c$, and $c = 0$.

(c) All irreducible representations of $G$ have dimension one, so they are homomorphisms $\chi$, and by the theorem there are $|G|$ of them. The $e_\chi$ are linearly independent: multiply $\sum c_\chi e_\chi = 0$ by $e_\psi$ and get $c_\psi e_\psi = 0$, where $e_\psi \ne 0$. So they are a basis. By (a) $x\,e_\chi = \sum_g a_g\,\chi(g)\,e_\chi = \hat x(\chi)\,e_\chi$. Write $1 = \sum_\chi c_\chi e_\chi$. Multiply by $e_\psi$: $e_\psi = c_\psi e_\psi$, so all $c_\chi$ are $1$. So $x = x \cdot 1 = \sum_\chi \hat x(\chi)\,e_\chi$.

*This is the finite Fourier transform. It turns the multiplication of the group algebra into the multiplication of numbers, each by itself.*
:::

:::write no-cancelling proof | When cancelling fails
(a) Let $G$ be a finite group with more than one element. Show that there are $x, y \in \mathbb C[G]$, both not zero, with $xy = 0$.

(b) Take the infinite group with the elements $t^n$, $n \in \mathbb Z$, and finite sums. Show that here $xy = 0$ is possible only if $x = 0$ or $y = 0$.
+++ hint
(a) Let $g \ne 1$ have the order $n$. What is $(1 - g)(1 + g + \dots + g^{n-1})$?
+++
(a) Let $g \ne 1$, and let $n > 1$ be its order. Then $(1 - g)(1 + g + \dots + g^{n - 1}) = 1 - g^n = 0$. Both factors are not zero, since the elements $1, g, \dots, g^{n-1}$ are different and form a part of the basis.

(b) Let $x$ and $y$ be not zero. Let $at^m$ be the term of $x$ with the largest exponent, and $bt^k$ that of $y$, with $a, b \ne 0$. Then $xy$ has the term $ab\,t^{m+k}$, and all other products of terms have smaller exponents. As $ab \ne 0$, $xy \ne 0$.

*For infinite groups without elements of finite order other than $1$ it is an old question of Kaplansky whether this is always so.*
:::
