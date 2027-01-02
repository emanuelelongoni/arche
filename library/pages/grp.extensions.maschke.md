---
id: grp.extensions.maschke
status: draft
reading:
  - id: dev.grp.averaging.split.centre-of-six
    says: From lists of three numbers to the theorem, and to the lists that cannot be split.
  - id: dev.grp.averaging.mean.no-order-to-divide-by
    says: What remains of the proof if the group is infinite.
says: |-
  *A finite group acts linearly on a space. If the order of the group is not zero in the field, each subspace that the group keeps has a complement that the group keeps.*

  (The dimension of the space is finite. The field may be any field.)
needs: 'Projections of a vector space onto a subspace, and that $hg$ runs through the whole group if $g$ does.'
techniques:
  - name: Average over the group
    atom: tech.average-over-the-group
    says: 'Choose without looking at the group. Then take the average of all images. The group only changes the order of the terms.'
  - name: Turn a subspace into a map
    says: 'A complement is the kernel of a projection. Subspaces cannot be added, but maps can.'
  - name: Make a scalar product that the group keeps
    says: 'Over the real or complex numbers. Then the vectors at right angles to a kept subspace are kept.'
neighbours:
  same:
    items:
      - name: Every short exact sequence splits
        says: 'If $T : V \to V''$ is onto and commutes with the group, there is a linear map back, $S : V'' \to V$ with $TS = 1$, that commutes with the group. This is a claim below.'
  stronger:
    items:
      - atom: grp.extensions.complete-reducibility
        name: Everything falls into pieces
        says: 'Split again and again. The space is a sum of kept subspaces that cannot be split.'
  weaker:
    items:
      - atom: grp.extensions.maschke-over-real-or-complex
        name: Real and complex spaces
        says: 'Here a scalar product does the work.'
  elsewhere:
    items:
      - atom: top.haar.unitary
        name: Compact groups
        how: an integral in place of the sum
        says: 'For example all turns of space. The mean of a continuous function takes the place of the average.'
      - name: One matrix of finite order
        how: a group in disguise
        says: 'A complex matrix $A$ with $A^m = 1$ has a basis of eigenvectors. The group is $1, A, \dots, A^{m-1}$.'
  confused:
    items:
      - atom: grp.extensions.false-invariant-complement-is-unique
        name: There is only one kept complement
        says: 'There may be many. If each element of the group acts as a number, every complement is kept.'
      - atom: grp.extensions.false-maschke-for-infinite-groups
        name: It holds for infinite groups
        says: '$n$ acts on the plane by $(x, y) \mapsto (x + ny, y)$. The line $y = 0$ is kept, and no other.'
  next:
    items:
      - atom: grp.extensions.maschke-converse
        name: The converse
        says: 'If the order of the group is zero in the field, the lists indexed by the group cannot be split.'
      - atom: grp.extensions.schur-lemma
        name: Maps between the pieces
        says: 'Between two pieces a map that commutes with the group is zero or an isomorphism.'
---

## A mirror that is not straight

:::note
![slanted]
*A slanted mirror.* The map leaves the line $y = 0$ alone. Each arrow joins a point with its image, and the middle of each arrow is on the line.
:::

Look at the map

$$s(x, y) = (x + 2y, \, -y)$$

of the plane. Done twice it changes nothing: $(x + 2y - 2y, \, y) = (x, y)$. So it is a kind of mirror, and the group has two elements, $1$ and $s$. It keeps the line $W$ with $y = 0$, for there each point stays where it is.

*Is there a second line that it keeps?* The upright line $x = 0$ is not kept, for $(0, 1)$ goes to $(2, -1)$. But take the average of what one has: project the plane along the upright line, and project it along the image of this line. The two projections are

$$\pi_0(x, y) = (x, 0), \qquad s\,\pi_0\,s^{-1}(x, y) = (x + 2y, \, 0) .$$

Their average is $\pi(x, y) = (x + y, \, 0)$. It sends the line $x + y = 0$ to zero. And this line is kept: $(1, -1)$ goes to $(-1, 1)$. *The slanted mirror turns the vectors of this line around.*

:::pause
Calculate modulo $2$. What is $s$ then, and what goes wrong with the average?
+++
Modulo $2$ one has $2y = 0$ and $-y = y$. So $s$ is the identity, and every line is kept. Nothing goes wrong with the line, but one can no longer divide by two. For a map that really does something take $(x, y) \mapsto (x + y, y)$ modulo $2$. It is its own inverse, it keeps the line $y = 0$, and no other line.
:::

::drills images

## Two proofs

**With a projection.** Take any projection $\pi_0$ onto the kept subspace $W$, and put
$$\pi = \frac1{|G|}\sum_{g \in G} \rho(g)\,\pi_0\,\rho(g)^{-1} .$$
Each term sends $V$ into $W$ and leaves the vectors of $W$ alone, and so does the average. If one goes from $\pi$ to $\rho(h)\,\pi\,\rho(h)^{-1}$, the terms only change places. So $\pi$ commutes with the group, and the kernel of $\pi$ is a kept complement.

**With right angles.** Over the real or complex numbers take any scalar product and add its images, $\langle u, v\rangle = \sum_g \langle \rho(g)u, \rho(g)v\rangle_0$. The group keeps this scalar product. So it keeps right angles, and $W^\perp$ is a kept complement.

| | A projection | Right angles |
|---|---|---|
| Which fields | all in which $\lvert G\rvert$ is not zero | the real and the complex numbers |
| What is averaged | a map that depends on a choice | a scalar product that depends on a choice |
| Where the condition is used | one divides by $\lvert G\rvert$ | a sum of positive numbers is positive |
| What it gives besides | a formula for the complement | the group consists of orthogonal or unitary matrices in a suitable basis |

::proofs two-averages

## Where the condition is used

One can see in the first proof what the condition does. Without the division the sum $\sum_g \rho(g)\pi_0\rho(g)^{-1}$ sends $w \in W$ to $|G|\,w$. If $|G|$ is zero in the field, $W$ is sent to zero.

:::claim converse-for-order-p | The smallest counterexample
Let $p$ be a prime. The matrices $\begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix}$ over $\mathbb F_p$ form a group with $p$ elements that acts on $\mathbb F_p^2$. It keeps the line spanned by $(1, 0)$, and this is the only line that it keeps.
+++
The product of the matrices with $n$ and $m$ is the one with $n + m$. So they form a group, and there are $p$ of them.

$(x, y)$ goes to $(x + ny, \, y)$. The vectors $(x, 0)$ do not move. Let $y \ne 0$. If the line spanned by $(x, y)$ were kept, $(x + y, \, y)$ would be a multiple $c\,(x, y)$. Then $cy = y$, so $c = 1$, and $x + y = x$, so $y = 0$. This is a contradiction.
:::

::drills condition

## Maps back

The theorem may also be said with maps. This form is used most often.

:::claim splitting-maps | A map that goes back
Let $G$ be a finite group whose order is not zero in the field $F$. Let $G$ act linearly on $V$ and $V'$, both of finite dimension, and let $T : V \to V'$ be linear, onto and commuting with the group. Then there is a linear map $S : V' \to V$ that commutes with the group such that $TS$ is the identity of $V'$.
+++
The kernel of $T$ is kept. By the theorem it has a kept complement $U$. The restriction of $T$ to $U$ is one-to-one, for $U \cap \ker T = 0$, and it is onto, for $T(V) = T(U)$. Let $S$ be its inverse. If $u \in U$ and $v' = Tu$, then $\rho(g)u \in U$ and $T\rho(g)u = \rho'(g)v'$. So $S\rho'(g)v' = \rho(g)u = \rho(g)Sv'$.
:::

:::pause
Find $S$ directly by averaging. What does one begin with?
+++
With any linear map $S_0 : V' \to V$ such that $TS_0 = 1$. One finds it on a basis. Put $S = \frac1{|G|}\sum_g \rho(g)\,S_0\,\rho'(g)^{-1}$. Then $TS = \frac1{|G|}\sum_g \rho'(g)\,TS_0\,\rho'(g)^{-1} = 1$, and $S$ commutes with the group.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.grp.extensions.representations-and-maschke.08

:::write finite-order proof | One matrix and its powers
Let $A$ be an $n \times n$ matrix over a field $F$ with $A^m = 1$, $m \ge 1$.

(a) Let $F = \mathbb C$. Show that $\mathbb C^n$ has a basis of eigenvectors of $A$.

(b) Let $F = \mathbb R$ and $m$ odd. Show that $\mathbb R^n$ is a sum of kept lines, on which $A$ is the identity, and of kept planes, on which $A$ is a turn in a suitable basis.

(c) Where does (a) use that one may divide by $m$? Give a matrix over $\mathbb F_3$ with $A^3 = 1$ that has no basis of eigenvectors.
+++ hint
(b) A real piece of dimension more than one: take a complex eigenvector $z$ and look at its real and its imaginary part.
+++
The numbers $k$ modulo $m$ act by $\rho(k) = A^k$. So a finite group acts, and in characteristic zero the space is a sum of irreducible kept subspaces.

(a) Let $U$ be such a subspace. $A$ has an eigenvector in $U$, and its line is kept by all powers of $A$. So $U$ is this line. One vector from each $U$ gives the basis.

(b) Let $U$ be such a real subspace. If $A$ has a real eigenvector in $U$, then $U$ is a line, and the eigenvalue is a real number $\lambda$ with $\lambda^m = 1$. As $m$ is odd, $\lambda = 1$. Otherwise take a complex eigenvector $z = u + iv$ with $u, v \in U$, for the matrix of $A$ on $U$. Let $\lambda = a + bi$ be its eigenvalue. Then $Au = au - bv$ and $Av = bu + av$. So $u$ and $v$ span a kept subspace, which is $U$. As $U$ is no line, $u, v$ is a basis of $U$. From $\lambda^m = 1$ one gets $a^2 + b^2 = 1$. So in this basis $A$ is the matrix of a turn.

(c) For (a) one needs that the space is a sum of pieces, and there one divides by $m$. Over $\mathbb F_3$ let $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. Then $A^3 = \begin{pmatrix} 1 & 3 \\ 0 & 1 \end{pmatrix} = 1$. By the claim above only one line is kept, so there is no basis of eigenvectors.
:::

:::write integer-lattice proof | Whole numbers do not split
The group with the elements $1$ and $t$ acts on the pairs of *whole* numbers by $t(x, y) = (y, x)$. Let $W$ be the set of all $(x, -x)$.

(a) Show that $W$ has no kept complement among the subgroups of $\mathbb Z^2$: there is no subgroup $U$ with $t(U) \subseteq U$, $W \cap U = 0$ and $W + U = \mathbb Z^2$.

(b) What becomes of the average? For which common denominators does it work?
+++ hint
(a) Which elements of $U$ does $t$ change?
+++
(a) Let $U$ be such a subgroup and $u = (x, y) \in U$. Then $u - tu = (x - y, \, y - x)$ lies in $U$ and in $W$. So it is zero, and $x = y$. So all elements of $U$ have the form $(x, x)$. Then the entries of $w + u$ have an even sum. But $(1, 0)$ has the sum one.

(b) Begin with the projection $\pi_0(x, y) = (-y, y)$ onto $W$ along $(1, 0)$. Then $t\pi_0t(x, y) = (x, -x)$, and the average is $\left(\frac{x - y}2, \frac{y - x}2\right)$. One has to divide by $2$. If one allows all fractions whose denominators are powers of two, it works, and $U$ consists of all $(x, x)$.
:::
