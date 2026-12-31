---
id: dev.grp.averaging.commute.two-numbers
title: Why has a symmetric rule so few free numbers?
status: draft
commission: the reading "what-can-commute-with-irreducible" of the inquiry "complete-reducibility" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.averaging.commute.two-numbers/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.grp.averaging.split.centre-of-six, dev.lin.invariant.lines.ten-times]
---

Three towns are joined by roads. Every day a rule computes from three numbers, one for each town, three new ones. The rule is linear, so it is a matrix with nine entries. It knows no names: if one renames the towns, the rule is still the same.

*How many numbers must one know to know the rule? And if there are a hundred towns, and ten thousand entries?*

::live grp-averaging/own-rule

:::write guess line | Write your guess
How many free numbers are left for three towns, and for a hundred? Does it matter which renamings are allowed? Can one see the number without looking at the matrix?
:::

## By hand

Let $t_{ij}$ be the weight with which the old number of the town $j$ enters the new number of the town $i$. Renaming by $\sigma$ gives the entry of $(i, j)$ to $(\sigma(i), \sigma(j))$. The rule stays the same exactly if

$$t_{\sigma(i)\sigma(j)} = t_{ij} \qquad \text{for all } \sigma, i, j .$$

So the entries are equal along each orbit of the group on *pairs* of towns. All renamings together have two orbits: the pairs $(i, i)$ and the pairs of two different towns. So there are two numbers, $a$ and $b$, for three towns and for a hundred.

$$T = \begin{pmatrix} a & b & b \\ b & a & b \\ b & b & a \end{pmatrix}$$

[Fewer renamings][^bands] can leave more freedom, namely if an orbit on pairs falls into several ones. Let the towns stand at equal distances on a circle, and let all turns be allowed that carry towns to towns, and nothing else. Then two pairs $(i, j)$ are in the same orbit exactly if $j - i$ is the same modulo $n$. So $n$ towns have $n$ free numbers.

[^bands]: ![bands]
  Six towns. On the left all renamings are allowed, on the right only the six turns of a circle on which they stand at equal distances. Equal shades are equal numbers.

This settles the question, and yet it explains nothing. *Why two?* Let us go back to all renamings and to the rule with $a$ on the diagonal and $b$ everywhere else. From now on let there be $n \ge 2$ towns, and let the numbers be complex. As on [the page before](/read/dev.grp.averaging.split.centre-of-six), each list is a constant one plus one with the sum zero: subtract the average. So the space of the lists is the direct sum of two kept subspaces, the constant lists $L$ and the lists with the sum zero $S$.

:::pause
What does $T$ do to a constant list, and what to a list with the sum zero?
+++
A constant list $(c, \dots, c)$ goes to $(a + (n - 1)b)$ times itself. For a list $x$ with the sum zero the new number of the town $i$ is $ax_i + b(0 - x_i) = (a - b)x_i$. So $T$ multiplies by $a + (n - 1)b$ on $L$ and by $a - b$ on $S$.
:::

*One number for each of the two parts.* We shall see that under all renamings $S$ cannot be split any further. Is it an accident of the towns that a part of this kind gets one number, or is it always so?

## Zero or perfect

Let a group $G$ act linearly on $V$ and on $V'$. A linear map $T : V \to V'$ *commutes with the group*, if $T\rho(g) = \rho'(g)T$ for all $g$. Our rule is such a map, with $V = V'$.

:::pause
Which subspaces does such a map give? What follows if $V$ and $V'$ have no kept subspaces besides zero and themselves?
+++
The kernel is kept: if $Tv = 0$, then $T\rho(g)v = \rho'(g)Tv = 0$. The image is kept: $\rho'(g)Tv = T\rho(g)v$.

If $V$ is irreducible, the kernel is $V$ or zero. If $V'$ is irreducible, the image is zero or $V'$. So $T$ is zero, or it is one-to-one and onto.
:::

So between two pieces there is nothing in between. A map that commutes with the group is zero, or it is an isomorphism, and the group acts on both pieces in the same way.

Now let $V = V'$, with the same action. Numbers commute with everything, so each $\lambda\,\mathrm{id}$ is allowed. Is there more?

:::pause
Let $T$ commute with the group on a piece $V$ over the complex numbers, of finite dimension. $T$ has [an eigenvalue](/atom/grp.linear.eigenvalue-over-algebraically-closed-field) $\lambda$. Which map would you look at now?
+++
$T - \lambda\,\mathrm{id}$. It commutes with the group, too. An eigenvector is not zero and lies in its kernel, so it is not one-to-one. So it is zero, and $T = \lambda\,\mathrm{id}$.
:::

:::atom grp.extensions.schur-lemma | Schur's lemma
Let $V$ and $V'$ be irreducible representations of a group over a field $F$.

(1) Each linear map $V \to V'$ that commutes with the group is zero or an isomorphism.

(2) If $F$ is algebraically closed and $V$ has finite dimension, each linear map $V \to V$ that commutes with the group is a number times the identity.
:::

Issai Schur proved it in 1905, to found the theory of representations anew. The first part holds for all groups, all fields and all dimensions. The second part needs an eigenvalue.

## The answer for the towns

To use the lemma for $n$ towns one has to know that the lists with the sum zero are one piece. For three towns this was [checked by hand](/atom/grp.extensions.eg-standard-representation-of-s3).

:::pause
Show it for all $n \ge 2$. Let $W \ne 0$ be a kept subspace of $S$, over the complex numbers, and let $x \in W$ have $x_i \ne x_j$. What is $x$ minus the list in which these two places are exchanged?
+++
A list $x \ne 0$ with the sum zero is not constant, for $nc = 0$ gives $c = 0$. So there are such $i$ and $j$. The difference is $(x_i - x_j)(e_i - e_j)$. So $e_i - e_j \in W$, and by renaming $e_k - e_l \in W$ for all $k \ne l$. These lists span $S$. So $W = S$.
:::

So there are two pieces, $L$ and $S$. For $n \ge 3$ they have different dimensions. For $n = 2$ both are lines, but the exchange is $1$ on one of them and $-1$ on the other. So the only map between them that commutes with all renamings is zero, and on each of them only numbers commute. *These are the two free numbers, for a hundred towns as well.* Another rule with the same symmetry may have other numbers, but it has the same pieces. The pieces belong to the symmetry and not to the rule.

If a kind of piece occurs more than once, there is more freedom. Let $V$ be a complex space of finite dimension that consists of pieces of $r$ different kinds, the $i$-th kind $m_i$ times. Then a map that commutes with the group is given by a matrix of $m_i^2$ numbers for each kind. So the number of free numbers is

$$m_1^2 + \dots + m_r^2 .$$

So one may count the same freedom in two ways. *If a finite group acts on a finite set $X$, the number of its orbits on the pairs $(x, y)$ is the sum of the squares $m_i^2$ for the complex lists indexed by $X$.*

:::pause
Why? What exactly is counted twice? And why does each pair of pieces of the same kind give one number and not more?
+++
Both numbers are the dimension of the space of all matrices $T$ that commute with the group. By hand: the entries of $T$ are equal along each orbit on pairs and otherwise free.

By Schur's lemma: write the space as a direct sum of pieces. Then $T$ is a table of maps between the pieces, and each of them commutes with the group. Between pieces of different kinds it is zero. Between two pieces of the same kind choose an isomorphism $A$ that commutes with the group. If $B$ is another map that commutes, then $A^{-1}B$ is a number times the identity. So this place of the table holds one number, and the $i$-th kind has $m_i^2$ places.
:::

::drills rules

## Only numbers?

:::pause
Turn the real plane by $0^\circ$, $120^\circ$ and $240^\circ$. No real line is kept, so the plane is a piece. Which linear maps commute with these three turns? What becomes of the second part of the lemma?
+++
*All* turns commute with them, and more generally all maps $a + bJ$, where $J$ is the turn by $90^\circ$. There are no others. For the turn by $120^\circ$ is $-\frac12 + \frac{\sqrt3}2J$, so a map $T$ that commutes with it commutes with $J$. If $Te_1 = ae_1 + be_2$, then $Te_2 = TJe_1 = JTe_1 = -be_1 + ae_2$, and $T = a + bJ$. These maps are not only numbers. The step that fails is the eigenvalue: a turn by $90^\circ$ has no real one.
:::

The maps $a + bJ$ are calculated like the complex numbers $a + bi$. So over the real numbers a piece [may bring its own numbers with it](/atom/grp.extensions.false-schur-scalar-over-any-field). By the first part of the lemma one can always divide by such a map, if it is not zero. *Over the complex numbers the plane falls into two lines, and all is in order again.*

## If everybody commutes

What if the group itself is abelian? Then each $\rho(g)$ commutes with all others. So each $\rho(g)$ is one of the maps of which the lemma speaks.

:::pause
Finish the thought. What does a piece look like?
+++
On a piece of finite dimension over the complex numbers each $\rho(g)$ is a number. Then *every* line in it is kept. So the piece is a line.
:::

:::atom grp.extensions.irreducibles-of-abelian-groups | Abelian groups have only lines
The irreducible complex representations of a finite abelian group have dimension one. And if this holds for a finite group, it is abelian.
:::

:::pause
Let $A_1, \dots, A_k$ be complex $n \times n$ matrices that commute, and for each $i$ let $A_i^{d_i}$ be the identity for some whole number $d_i \ge 1$. Show that there is a basis of vectors that are eigenvectors of all $A_i$ at once.
+++
The products of powers of the $A_i$ form an abelian group. It is finite, because the exponent of $A_i$ only matters modulo $d_i$. By [the page before](/read/dev.grp.averaging.split.centre-of-six) the space is a sum of pieces, for over $\mathbb C$ one may divide by any order. Each piece is a line. A vector other than zero on each line gives the basis.
:::

For $n$ towns at equal distances on a circle, with all $n$ turns, this basis can be written down. Let $\omega = e^{2\pi i/n}$. The list $v_m = (1, \omega^m, \omega^{2m}, \dots)$ is multiplied by $\omega^m$, if everybody takes the number of the next town. The $n$ numbers $\omega^m$, for $m = 0, \dots, n - 1$, are different. So the lists that are multiplied by $\omega^m$ form only a line, and each rule that commutes with the turns keeps this line. So each $v_m$ is an eigenvector of *every* rule that respects the turns. [These lists][^waves] are waves around the circle. Fourier's methods to clean a sound from noise use this basis, and those for pictures use such waves in two directions.

[^waves]: ![waves]
  The real parts of $v_1$, $v_2$ and $v_3$ for twelve towns on a circle.

:::pause
Each town takes twice its own number and adds those of its two neighbours, $n = 4$. By which numbers does this rule multiply $v_0, v_1, v_2, v_3$?
+++
By $2 + i^m + i^{-m}$, so by $4, 2, 0, 2$. The list $v_2 = (1, -1, 1, -1)$ is wiped out.
:::

::drills abelian

## Equal frequencies

Two of the four numbers were equal. The same happens in chemistry. A molecule vibrates a little about its position of rest. For small vibrations one takes the forces as linear, and then the frequencies are found from a matrix: its eigenvalues are their squares, up to a factor. If the molecule has a symmetry, this matrix commutes with the group.

Each eigenspace of such a matrix $T$ is kept by the group, for it is the kernel of $T - \lambda\,\mathrm{id}$. For a finite group it is then a sum of pieces, by Maschke's theorem. (This also holds if the molecule has infinitely many symmetries. They keep all lengths, if one measures each displacement with the root of the mass as a factor, so with a subspace they also keep the vectors at right angles to it.) *If a piece of dimension two occurs, two of these frequencies are equal*, and no change of the masses or springs that respects the symmetry can separate them. If one sees *these* two frequencies move apart, the symmetry is broken.

A molecule of methane has a carbon atom in the middle of four hydrogen atoms, with the symmetry of a tetrahedron. For small vibrations it can vibrate in nine independent ways, but it has at most four different frequencies. They belong to pieces of the dimensions $1$, $2$, $3$ and $3$, whatever the forces are, as long as they respect the symmetry. (One way to find these four pieces uses the [traces of the symmetries](/atom/grp.extensions.character-orthogonality). We only state the result.)

:::write whole-proof proof | Schur's lemma, from memory
Let a group act irreducibly on complex spaces $V$ and $V'$ of finite dimension. Show without looking back: a linear map $T : V \to V'$ that commutes with the group is zero or an isomorphism, and for $V = V'$ (with the same action) it is a number times the identity.
+++ hint
Which two kept subspaces does $T$ give?
+++ hint
For the second part make a map that commutes with the group and sends some vector other than zero to zero.
+++
*Zero or an isomorphism.* If $Tv = 0$, then $T\rho(g)v = \rho'(g)Tv = 0$. So $\ker T$ is kept, and it is $0$ or $V$. If it is $V$, then $T = 0$. Let it be $0$. The image is kept, as $\rho'(g)Tv = T\rho(g)v$. So it is $0$ or $V'$. It is not $0$, since $V \ne 0$ and $T$ is one-to-one. So $T$ is one-to-one and onto.

*A number.* Let $V = V'$. As $V \ne 0$ has finite dimension over $\mathbb C$, $T$ has an eigenvalue $\lambda$. Then $T - \lambda\,\mathrm{id}$ commutes with the group and is not one-to-one. By the first part it is zero.
:::

:::recall guess
There are two free numbers for three towns and for a hundred, one for each piece. If the towns stand at equal distances on a circle and exactly the turns are allowed that carry towns to towns, there are as many as towns. This was your guess about the towns:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The kernel and the image of a map that commutes with a group are kept. So between pieces it is zero or perfect.
- If there is an eigenvalue $\lambda$, look at $T - \lambda$. It commutes with the group, too, and it sends an eigenvector to zero. So over the complex numbers a piece of finite dimension allows only numbers.
- A rule with much symmetry has as many free numbers as the group has orbits on pairs. Over the complex numbers this is also the sum of the squares $m_i^2$.
- Over the complex numbers a finite abelian group has only pieces of dimension one. So finitely many complex matrices of finite order that commute with each other have a common basis of eigenvectors.
:::

## Problems

::problem x.grp.extensions.representations-and-maschke.11

::problem x.grp.extensions.representations-and-maschke.13

:::write pairs-of-towns proof | A number for each road
Between any two of $n \ge 4$ towns there is one road. A rule computes from one complex number for each road a new number for each road. It is linear, and it stays the same if one renames the towns.

(a) How many free numbers has the rule?

(b) Into how many pieces do the lists fall that have one entry for each road? Are two of them of the same kind?
+++ hint
(a) How can two roads lie to each other?
+++ hint
(b) A sum of squares of positive whole numbers is $3$.
+++
(a) Two roads are equal, or they share one town, or they share none. The last case occurs because $n \ge 4$. The renamings carry each pair of roads to each other pair of the same sort: name the towns of the first pair of roads in a suitable order, and carry them to the towns of the second pair. So there are three orbits on pairs, and three free numbers.

(b) By the count of pairs $m_1^2 + \dots + m_r^2 = 3$. So $r = 3$ and each $m_i = 1$. There are exactly three pieces, all of different kinds.

*One finds two of them at once: the constant lists, and those that one gets from numbers $x_i$ at the towns with the sum zero, by giving to each road the sum of the numbers at its ends. The third one is what remains.*
:::

:::write only-complement proof | When the complement is the only one
A group acts on a space $V = W \oplus U$ of finite dimension over $\mathbb C$, and $W$ and $U$ are kept. Show that $U$ is the only kept complement of $W$ exactly if the only linear map $U \to W$ that commutes with the group is zero. What does this say about the lists of $n \ge 2$ towns, if all renamings are allowed?
+++ hint
Another complement is the set of all $u + Tu$ for a linear map $T : U \to W$.
+++
Let $U'$ be a complement of $W$. For each $u \in U$ there is exactly one $w \in W$ with $u + w \in U'$, because each vector of $V$ is cut in only one way into a part in $W$ and one in $U'$. Call it $Tu$. This $T : U \to W$ is linear, and $U' = \{u + Tu\}$. Conversely each linear $T$ gives a complement in this way, and $T = 0$ gives $U$.

When is $U'$ kept? $\rho(g)(u + Tu) = \rho(g)u + \rho(g)Tu$ lies in $U'$ exactly if $\rho(g)Tu = T\rho(g)u$. So the kept complements belong to the maps $T$ that commute with the group. There is only one exactly if there is only the map $T = 0$.

For $n \ge 2$ towns and all renamings $W = S$ and $U = L$ are pieces of different kinds. So by Schur's lemma $T = 0$, and the constant lists are the only kept complement of $S$.
:::
