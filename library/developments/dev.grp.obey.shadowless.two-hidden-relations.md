---
id: dev.grp.obey.shadowless.two-hidden-relations
title: How much does one see of a group if the order of the letters no longer matters?
status: draft
commission: the reading "what-abelian-quotients-presentation-show" of the inquiry "presentations" in docs/proposals/levels
mathematics: dev.grp.obey.shadowless.two-hidden-relations/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Three elements $a$, $b$, $c$ generate a group. Only two relations are demanded:

$$a^3\,b^{-2}\,c\,a\,b\,c^4 = e, \qquad c\,a^2\,b^5\,a^{-1}\,c^{-3}\,b = e .$$

Nobody can calculate comfortably with these relations. Yet one minute with pencil and paper is enough to show that the largest such group is infinite.

:::write guess line | What could one count?
Look for something in the two words that can be counted. What becomes of a word if the order of the letters no longer matters?
:::

## Let the letters pass each other

A homomorphism may forget something. *Let us look for a homomorphism to a group in which we can calculate*, the group $\mathbb Z$ of the whole numbers with addition. We choose three whole numbers $x$, $y$, $z$ as the images of $a$, $b$, $c$. By [von Dyck's theorem](/read/dev.grp.free.von-dyck.two-short-rules) this choice gives a homomorphism if and only if the two relations hold for the numbers. In $\mathbb Z$ the order of the summands does not matter. So of each word only the *sums of exponents* are left.

In the first word the exponents of $a$ add up to $3 + 1 = 4$, those of $b$ to $-2 + 1 = -1$, and those of $c$ to $1 + 4 = 5$.

:::pause
Write down both equations. How many solutions are there? Do you have to calculate one in order to know that the group is infinite?
+++
The equations are $4x - y + 5z = 0$ and $x + 6y - 2z = 0$. There are three unknowns and only two equations, and the right sides are zero. So [there is a solution in fractions that is not zero](/read/dev.lin.systems.how-many-solutions). Multiplied by a common denominator it consists of whole numbers. One need not calculate it, but here is one: $x = -28$, $y = 13$, $z = 25$. All its integer multiples are solutions too, so there are infinitely many. (There are no others in integers. For $x = 2z - 6y$ turns the first equation into $13z = 25y$.)
:::

So there is a homomorphism to $\mathbb Z$ that does not send everything to $0$. Its image is a subgroup of $\mathbb Z$ that contains a number $k \ne 0$ and all its multiples, and so it is infinite. An infinite image cannot come from a finite group. *The relations themselves were not important. It was enough to count them.*

:::atom grp.free.positive-deficiency-infinite | Fewer relators than letters
If a presentation has $n$ letters and $m$ relators, and $m < n$, then the group has a homomorphism onto $\mathbb Z$. In particular it is infinite.
:::

So a finite group needs at least as many relators as letters, however cleverly one chooses them.

:::pause no
Does it follow that a group with as many relators as letters is finite?
+++
No. The [trace of the commutator](/read/dev.grp.obey.three-orders.one-number) showed that $\langle a, b \mid a^2, \; b^3, \; (ab)^7 \rangle$ is infinite, with three relators for two letters. A shorter example is $\langle a, b \mid a, \; a^2 \rangle$. The second relator is a consequence of the first, so nothing is demanded of $b$. So the number of relators alone does not decide, if there are at least as many as letters. $\langle a, b \mid a, \; b \rangle$ has two relators as well, and it has only one element.
:::

## The shadow

The same calculation can tell more. Let $G$ be a group with a presentation, and add the relations that all letters commute. The result is a group $A$ in which one can calculate, and [every homomorphism from $G$ to a commutative group passes through $A$][^through]. Let us call $A$ the *shadow* of $G$. If it has only one element, we say that $G$ has no shadow. The usual name is *abelianisation*, and it is written $G/G'$ or $G^{\mathrm{ab}}$, since it arises from $G$ by [dividing by all commutators](/read/dev.grp.solvable.commutators.order-of-factors).

[^through]: Let $f : G \to H$ be a homomorphism and $H$ commutative. The images of the letters obey the relations of $G$, and they commute. So they obey all relations of $A$. By von Dyck's theorem there is exactly one homomorphism $A \to H$ with these images.

For two letters the shadow can be drawn. Write the group with addition. Then every element is $pa + qb$ with whole numbers $p$, $q$, a point on squared paper. A relator with the sums $(s, t)$ says $sa + tb = 0$: *points that differ by the vector $(s, t)$ are the same element.*

Take $G = \langle a, b \mid (ab)^2 = a^3 = b^4 \rangle$. The equation $(ab)^2 = a^3$ gives $2a + 2b = 3a$, that is, the vector $(1, -2)$. The equation $a^3 = b^4$ gives $(3, -4)$. [The two vectors span a parallelogram][^paper], and its area is $|1 \cdot (-4) - (-2) \cdot 3| = 2$.

[^paper]: ![paper]
  The two vectors $(1, -2)$ and $(3, -4)$ and all their combinations. Two sorts of points are left, the marked ones and the others. So the shadow has two elements.

:::pause
Solve the two equations $2a + 2b = 3a = 4b$ in a commutative group directly. How many elements can the shadow have?
+++
The first equation gives $a = 2b$. Then $3a = 6b$, and this has to be $4b$. So $2b = 0$, and therefore $a = 0$. Only $0$ and $b$ are left. They are really different, for $a \mapsto 0$, $b \mapsto 1$ is a homomorphism to the group with two elements. So the shadow has exactly two elements.
:::

:::atom grp.free.homs-out-of-a-presentation | The shadow is a system of linear equations
Let $G$ be given by letters $x_1, \dots, x_k$ and relators. Homomorphisms from $G$ to a commutative group $H$, written additively, are the solutions of a system of equations in $H$. Each relator gives one equation, whose coefficients are the sums of its exponents.
:::

For two letters and two relators the shadow has as many elements as the parallelogram has units of area, if this area is not $0$. If it is $0$, the shadow is infinite. The same holds for $n$ letters and $n$ relators with the absolute value of the determinant.

Why? Let $L$ be the set of all sums of integer multiples of the $n$ rows of exponent sums. In $\mathbb Z^n$ let points that differ by an element of $L$ be the same. This group $\mathbb Z^n / L$ is the shadow. For the letters and the $n$ unit vectors obey the same rules, so there are homomorphisms in both directions, and they undo each other. And [the number of elements of $\mathbb Z^n / L$ is the absolute value of the determinant](/atom/grp.abelian.index-is-determinant), if this is not $0$, and otherwise it is infinite.

::live grp-presentations/shadow

::drills shadow

## Is the group as small as its shadow?

Our group $G = \langle a, b \mid (ab)^2 = a^3 = b^4 \rangle$ has a shadow with two elements. The group itself is much larger.

:::pause
Let $a = (1\,2\,3)$ and $b = (1\,4\,3\,2)$, and let the right factor act first. Calculate $ab$, and show that $G$ has at least $24$ elements.
+++
The permutation $ab$ sends $1 \to 4 \to 4$, $4 \to 3 \to 1$, $2 \to 1 \to 2$ and $3 \to 2 \to 3$. So $ab = (1\,4)$. Therefore $(ab)^2 = a^3 = b^4 = e$, and all relations hold. So $G$ has the subgroup generated by $a$ and $b$ as an image. It contains $(1\,4)$. Conjugating this by $a$ and by $a^2$ gives $(2\,4)$ and $(3\,4)$. The other exchanges are $(i\,j) = (i\,4)(j\,4)(i\,4)$ with different $i, j < 4$, and every permutation is a product of exchanges. So the image is the whole of $S_4$, with $24$ elements.
:::

Now change one number. Take

$$G = \langle a, b \mid (ab)^2 = a^3 = b^5 \rangle .$$

:::pause
What is the shadow of this group?
+++
From $2a + 2b = 3a$ follows $a = 2b$. Then $6b = 5b$, so $b = 0$ and $a = 0$. The shadow has only one element. The determinant is $1 \cdot (-5) - (-2) \cdot 3 = 1$.
:::

*Two relations that are written without a single commutator force every commutative image to vanish.* Is the group trivial as well?

:::recall guess
If the order of the letters no longer matters, only the sums of the exponents are left. That is what a commutative group can see of a relation. But it cannot see more.
:::

:::atom grp.obey.shadowless | A group without a shadow
Let $G = \langle a, b \mid (ab)^2 = a^3 = b^5 \rangle$. Every homomorphism from $G$ to a commutative group sends everything to $e$. But there is a homomorphism from $G$ onto $A_5$, and $G$ has more than $60$ elements.
:::

*A group with $60$ elements.* Take $a = (1\,2\,3)$ and $b = (1\,3\,5\,2\,4)$. The product, right factor first, is $(2\,4)(3\,5)$. So all three words $(ab)^2$, $a^3$, $b^5$ are $e$, and the relations hold. The orders $3$, $5$ and $2$ divide the number of elements of the image, so it is at least $30$, and [such permutations generate all of $A_5$](/atom/grp.zoo.eg-a5-generated-by-orders-three-and-five).

*And more than $60$.* The relations demand only that the three words be equal, not that they be $e$. Let $z$ be their common value. In $A_5$ it is $e$. Is it $e$ in $G$?

:::pause
We need a model in which $a^3 = b^5 = (ab)^2$ is not $e$. In [an earlier search](/read/dev.grp.obey.three-orders.one-number) matrices came up whose powers were $1$ *or $-1$*, and we had to look away from the sign. Can the sign now be of use?
+++
Yes. There are matrices $A$, $B$ with the determinant $1$ and the traces $2\cos\frac\pi3$, $2\cos\frac\pi5$ such that $AB$ has the trace $2\cos\frac\pi2 = 0$. A complex matrix with two rows, the determinant $1$ and the trace $2\cos\frac\pi n$ with an integer $n \ge 2$ has the $n$th power $-1$. For its eigenvalues $e^{i\pi/n}$ and $e^{-i\pi/n}$ are different, so it is similar to the diagonal matrix with these two numbers. So $A^3 = B^5 = (AB)^2 = -1$. The three words are equal, and they are not the unit matrix. So $z \ne e$.
:::

As $z = a^3 = b^5$ is a power of $a$ and a power of $b$, it commutes with both and so with all elements. If one adds the relation $z = e$, one gets the group with the orders $3, 5, 2$, which has [exactly $60$ elements](/read/dev.grp.obey.three-orders.one-number). So $G$ is larger than $60$.

:::pause
How large is $G$? Let $H$ be the subgroup of the powers of $a$. It contains $z$. Choose one element $t$ in each right coset of $H$. For $g$ in $G$ write $tg = h_t t'$ with $h_t$ in $H$ and a chosen $t'$, and multiply all the $h_t$. What does this product say about $z$?
+++
Let $V(g)$ be the product. Multiplication by $g$ only permutes the cosets, and $H$ is commutative. So $V(gg') = V(g)V(g')$, and $V$ is a homomorphism to a commutative group. As $G$ has no shadow, $V(g) = e$ for all $g$.

Now take $g = z$. Since $tz = zt$, each $h_t$ is $z$. So $V(z) = z^m$, where $m$ is the number of the cosets, and $z^m = e$. If one divides by the powers of $z$, there remain $60$ elements, and $a$ has the order $3$ there. So $m = 20$. The same works with the powers of $b$, with $m = 12$. So $z^{20} = z^{12} = e$, and $z^4 = e$. With the powers of $ab$ one gets $m = 30$, and so $z^2 = e$. As $z \ne e$, *$z$ has the order two, and $G$ has $120$ elements.*
:::

The group is called the *binary icosahedral group*. A group without a shadow is also called *perfect*.

This group is famous. Henri Poincaré constructed a space without a boundary, of dimension three, that looks like the sphere if one counts only with the shadow of its group of loops. But this group of loops [is our $G$][^space]. The space is called the *Poincaré homology sphere*. So the shadow alone cannot recognise the sphere.

[^space]: The quaternions of length $1$ form the sphere $S^3$. Each of them gives a rotation of space, and exactly $q$ and $-q$ give the same one. Over the $60$ rotations of an icosahedron lie $120$ quaternions, a group $\Gamma$. The $60$ rotations form a group that is [isomorphic to $A_5$](/atom/grp.zoo.a5-icosahedron). Let $a$ and $b$ be the rotations that belong to $(1\,2\,3)$ and $(1\,3\,5\,2\,4)$. As above they have the orders $3$ and $5$ and generate all $60$, and $ab$ has the order two, so it is a half turn. Choose quaternions over them with the signs for which the third and the fifth power are $-1$. The square of their product is $-1$ too, since it lies over a half turn. So the relations of $G$ hold. The two generate $\Gamma$, for they generate all $60$ rotations and also $-1$. So $G$ has $\Gamma$ as an image, and both have $120$ elements. Let $\Gamma$ move $S^3$ by multiplication from the left. If $gq = q$ for some point $q$, then $g = 1$. So every element of $\Gamma$ except $1$ moves every point. If one counts points as the same that are moved into each other, one gets Poincaré's space, and since $\Gamma$ is finite, $S^3$ is a covering of it. In $S^3$ every loop can be pulled together, so [the group of loops of the new space](/read/dev.top.sheets.rotations.belt) is $\Gamma$, that is, $G$.

::drills hidden

## As few relators as possible

A finite group needs at least as many relators as letters. Do some manage with equally many? The group $C_n$ does, with $\langle a \mid a^n \rangle$, and so does the group $G$ with $120$ elements. Also the [quaternion group](/read/dev.grp.obey.hamilton.lost-minus-one) with its eight elements can be written as $\langle a, b \mid a^2 = b^2 = (ab)^2 \rangle$.

But a much smaller group cannot, if there are only finitely many letters. For the group $C_2 \times C_2$ with four elements, two relators for two letters are never enough:

:::atom grp.obey.klein | A small group that needs an additional relator
Every presentation of $C_2 \times C_2$ with finitely many letters has more relators than letters. For two letters three relators suffice, namely $a^2$, $b^2$, $(ab)^2$.
:::

One might believe that one has only not searched well enough. *How does one prove that no pair of relators will do?* The idea is a larger group that hides behind $C_2 \times C_2$, as $G$ hides behind $A_5$. The group $D$ of the eight symmetries of the square has $C_2 \times C_2$ as an image, if one forgets the half turn $z$. If two relators were enough, one could show by counting exponents that $aba^{-1}b^{-1}$ is a consequence of them of a special kind, a product of words $frf^{-1}r^{-1}$. In $D$ every relator becomes $e$ or $z$, and $z$ commutes with everything. So every such word becomes $e$ in $D$, and then $D$ would be commutative. But it is not. [The whole proof][^whole] needs only these means.

[^whole]: You find it under [no room for the commutator](/atom/grp.obey.klein).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a commutative group only the sums of exponents of a relation are left. So homomorphisms to commutative groups are solutions of linear equations.
- If there are fewer relators than letters, there is always a homomorphism onto $\mathbb Z$, and the group is infinite.
- For finitely many letters and equally many relators the absolute value of the determinant is the number of elements of the shadow, the abelianisation, if it is not $0$. If the determinant is $0$, the shadow is infinite.
- The shadow is an image of the group. If it is large, so is the group. If it is small, the group may still be large, and even a group without a shadow need not be trivial.
- A relation $u = v$ demands no more than $u = v = e$, and often less. That the common value need not be $e$ one learns from a model in which it is not $e$.
:::

## Problems

:::write memory proof | From memory
Show that a group with $n$ generators and $m < n$ defining relators is infinite.
+++ hint
Look for a homomorphism to $\mathbb Z$. What equations must the images of the generators satisfy?
+++
Let $x_1, \dots, x_n$ be the generators and $r_1, \dots, r_m$ the relators. Let $s_{ij}$ be the sum of the exponents of $x_j$ in $r_i$. The system $\sum_j s_{ij} t_j = 0$ for $i = 1, \dots, m$ has fewer equations than unknowns. So it has a solution in rational numbers that is not zero. Multiplied by a common denominator it becomes a solution in whole numbers $t_1, \dots, t_n$, not all zero.

By von Dyck's theorem there is a homomorphism $f$ of the group to $\mathbb Z$ with $f(x_j) = t_j$, since each relator $r_i$ goes to $\sum_j s_{ij}t_j = 0$. Its image contains some $t_j \ne 0$ and all multiples of it. So it is infinite, and then the group is infinite.
:::

:::write family proof | A whole family
Let $k \ge 1$ and $G_k = \langle a, b \mid (ab)^2 = a^3 = b^k \rangle$. Show that the shadow of $G_k$ is cyclic, and that it has $|6 - k|$ elements if $k \ne 6$. What happens for $k = 6$?
+++ hint
Leave out $a$ by the first equation.
+++
In a commutative group $2a + 2b = 3a$ means $a = 2b$. So the shadow is generated by $b$, and it is cyclic. The remaining equation is $6b = kb$, that is, $(6 - k)b = 0$.

Conversely let $C$ be the group of the whole numbers modulo $|6 - k|$. Put $b \mapsto 1$ and $a \mapsto 2$. Then $2a + 2b \mapsto 6$, $3a \mapsto 6$ and $kb \mapsto k$, and these are equal modulo $6 - k$. So there is a homomorphism of $G_k$ onto $C$. Hence $b$ has in the shadow exactly the order $|6 - k|$ if $k \ne 6$.

For $k = 6$ the same choice is a homomorphism onto $\mathbb Z$. So the shadow is infinite cyclic, and $G_6$ is infinite, though it has as many relators as letters.
:::

:::write perfect proof | Without a shadow
Let $G$ be a finite group with more than one element whose shadow is trivial. Show that the number of elements of $G$ is not a power of a prime number, and that $G$ is not commutative.
+++ hint
A group whose number of elements is a power of a prime number $p$ has, if it is not trivial, a normal subgroup of index $p$.
+++
If $G$ were commutative, it would be its own shadow, and so trivial. But it has more than one element.

Suppose $G$ has $p^k$ elements with $k \ge 1$. Let $N$ be a subgroup different from $G$ that is as large as possible. In a group with $p^k$ elements [such a subgroup is normal and has the index $p$](/atom/grp.pgroups.maximal-subgroups). The quotient $G/N$ has $p$ elements, so it is cyclic and commutative. The homomorphism $G \to G/N$ does not send everything to $e$. But then the shadow is not trivial, since every homomorphism to a commutative group passes through it.
:::
