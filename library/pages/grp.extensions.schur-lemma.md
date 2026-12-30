---
id: grp.extensions.schur-lemma
status: draft
reading:
  - id: dev.grp.averaging.commute.two-numbers
    says: From a rule for three towns to the lemma, and to groups in which everybody commutes.
  - id: dev.grp.averaging.ring.one-one-four
    says: The lemma counts how often each piece occurs when a group acts on itself.
says: |-
  *A linear map between two irreducible representations of a group that commutes with the group is zero or an isomorphism. From one such space of finite dimension over the complex numbers to itself it is a number times the identity.*

  (Irreducible: not zero, and no subspace is kept besides zero and the whole. The second sentence holds over every algebraically closed field.)
needs: 'Kernel and image of a linear map. That a complex matrix has an eigenvalue.'
techniques:
  - name: Commute with an irreducible action
    atom: tech.commute-with-an-irreducible-action
    says: 'If something commutes with all of a large group, it is almost nothing. So show that it commutes.'
  - name: Subtract an eigenvalue
    says: '$T - \lambda$ commutes with everything with which $T$ commutes. And it is not one-to-one.'
  - name: Average a map until it commutes
    says: 'For a finite group take any linear map and average it. The result must be zero or a number, and the trace says which number.'
neighbours:
  same:
    items:
      - name: In the language of matrices
        says: 'If the matrices $\rho(g)$ keep no common subspace besides $0$ and $\mathbb C^n$, only the numbers commute with all of them.'
  stronger:
    items:
      - name: All matrices are combinations
        says: 'If the complex $n \times n$ matrices $\rho(g)$ keep no common subspace besides $0$ and $\mathbb C^n$, each $n \times n$ matrix is a linear combination of them. This is Burnside''s theorem. For finite groups it is a claim below.'
  weaker:
    items:
      - atom: grp.extensions.schur-nonzero-intertwiner-is-isomorphism
        name: The first half
        says: 'It holds for every group, every field and every dimension.'
  elsewhere:
    items:
      - atom: grp.extensions.irreducibles-of-abelian-groups
        name: Abelian groups
        how: the group itself commutes
        says: 'Over the complex numbers the irreducible representations of a finite abelian group have dimension one.'
      - name: Quantum mechanics
        how: symmetry and energy
        says: 'The operator of the energy commutes with the symmetries of an atom. So the states of one energy form a kept subspace. If it contains one state other than zero of an irreducible subspace, it contains all of them.'
  confused:
    items:
      - atom: grp.extensions.false-schur-scalar-over-any-field
        name: Only numbers, over every field
        says: 'The turns of the real plane by multiples of $120^\circ$ commute with all turns.'
      - atom: grp.extensions.false-schur-scalar-in-infinite-dimension
        name: Only numbers, in every dimension
        says: 'In infinite dimension there need not be an eigenvalue.'
      - name: The converse
        says: 'If only the numbers commute with the group, the space need not be irreducible. For finite groups over the complex numbers it is.'
  next:
    items:
      - atom: grp.chars.group-algebra
        name: The group algebra
        says: 'It is a product of rings of matrices, one for each kind of irreducible representation.'
---

## A plate like a square

:::note
![square-heat]
*A square plate with holes.* They have the symmetry of the square. The heat that flows does not prefer any direction.
:::

A square metal plate is a little warmer on one side than on the other. How strongly does heat flow, and in which direction? For small differences the flow $T(v)$ depends linearly on the difference $v$, a vector of the plane. So $T$ is a matrix with four entries. One would have to measure four numbers.

The plate has the symmetry of a square, and it may have a complicated pattern of holes with this symmetry. If one turns the difference by $90^\circ$, the flow turns with it. So $T$ commutes with the turn $J$ by $90^\circ$. If one mirrors the difference, the flow is mirrored. So $T$ commutes with the mirroring $M(x, y) = (x, -y)$.

:::pause
Which $2 \times 2$ matrices commute with both? First use $M$, then $J$.
+++
$TM = MT$ says that $T$ keeps the axes, so it is diagonal, with entries $a$ and $d$. $TJ = JT$ says that $T(0, 1) = TJ(1, 0) = JT(1, 0) = a\,(0, 1)$. So $d = a$.
:::

*So $T$ is a number.* The heat flows straight along the difference, equally strong in every direction, also along the diagonal. The square has only four mirrors, and yet the plate conducts as if it were a round disc. One has to measure one number.

Schur's lemma says that this is no accident of the square. *Over the complex numbers* it happens whenever the symmetries keep no line, no plane and so on. Over the real numbers one has to be careful: the turns by $90^\circ$ alone keep no line, and they leave two free numbers.

::drills symmetric-laws

## Why it is true

**The first half.** Let $T : V \to V'$ commute with the group. If $Tv = 0$, then $T\rho(g)v = \rho'(g)Tv = 0$. So the group keeps the kernel. In the same way it keeps the image. In an irreducible space there is no choice: the kernel is all or nothing, and so is the image.

**The second half.** Now $T : V \to V$. Take an eigenvalue $\lambda$. The map $T - \lambda$ commutes with the group, too. Its kernel is not zero. By the first half it is zero, and $T = \lambda$.

| | First half | Second half |
|---|---|---|
| What it says | zero or an isomorphism | a number |
| Fields | all | algebraically closed ones |
| Dimension | any | finite |
| What it uses | kernel and image are kept | there is an eigenvalue |
| If this fails | | over $\mathbb R$: three kinds, with $1$, $2$ or $4$ free real numbers |

(The last entry is a theorem of Frobenius. We only state it.)

::proofs all-or-nothing

## The converse

If only numbers commute with a group, is the space irreducible? If a space can be split, a projection onto one part commutes with the group, and it is no number. So for finite groups the answer is yes.

:::claim converse-finite | A test for irreducibility
Let a finite group act linearly on a complex space $V \ne 0$ of finite dimension. $V$ is irreducible if and only if each linear map $V \to V$ that commutes with the group is a number times the identity.
+++
If $V$ is irreducible, this is Schur's lemma. If $V$ is not irreducible, there is a kept subspace $W$ other than $0$ and $V$. By [Maschke's theorem](/atom/grp.extensions.maschke) it has a kept complement $U$. The projection $w + u \mapsto w$ commutes with the group. It is $1$ on $W \ne 0$ and $0$ on $U \ne 0$. So it is not a number times the identity.
:::

:::pause
Let the group of all matrices $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ with $a, d \ne 0$ act on $\mathbb C^2$. Which matrices commute with all of them? What does this say about the converse for infinite groups?
+++
Those that commute with $\begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$ are diagonal. Those that also commute with $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ have two equal entries. So only the numbers are left. But the line spanned by $(1, 0)$ is kept. So for infinite groups the converse is false.
:::

## The average of any map

For a finite group one can produce maps that commute, by averaging. Schur's lemma then says what comes out.

:::claim average-is-trace | What the average must be
Let a finite group $G$ act irreducibly on a complex space $V$ of the dimension $d$, and let $A : V \to V$ be any linear map. Then
$$\frac1{|G|}\sum_{g \in G} \rho(g)\,A\,\rho(g)^{-1} = \frac{\operatorname{tr} A}d \cdot \mathrm{id} .$$
+++
Call the left side $B$. $\rho(h)B\rho(h)^{-1}$ is the same sum with $hg$ in place of $g$. So $B$ commutes with the group, and by Schur's lemma $B = \lambda\,\mathrm{id}$. Now take traces. Each $\rho(g)A\rho(g)^{-1}$ has the trace of $A$. So $\operatorname{tr} B = \operatorname{tr} A$. And $\operatorname{tr}(\lambda\,\mathrm{id}) = \lambda d$. So $\lambda = \frac{\operatorname{tr} A}d$.
:::

*So one knows the average without calculating a single term.* The orthogonality of characters comes from this formula.

::drills average

:::claim burnside | They fill the space of all matrices
Let a finite group act irreducibly on $\mathbb C^d$ by matrices $\rho(g)$. Then every complex $d \times d$ matrix is a linear combination of the $\rho(g)$.
+++
Let $E$ be the matrix with a $1$ in the row $j$ and the column $k$ and zeros elsewhere. Its trace is $1$ for $j = k$ and $0$ otherwise. Put $A = E$ into the last claim, multiply by $|G|$ and look at the entry in the row $i$ and the column $l$:
$$\sum_g \rho(g)_{ij}\,\rho(g^{-1})_{kl} = \begin{cases} \frac{|G|}d & \text{if } j = k \text{ and } i = l \\ 0 & \text{otherwise.} \end{cases}$$
So for fixed $k$ and $l$ the combination $\frac d{|G|}\sum_g \rho(g^{-1})_{kl}\,\rho(g)$ has the entry $1$ at the place $(l, k)$ and zeros elsewhere. All matrices are combinations of these.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.grp.extensions.representations-and-maschke.15

:::write crystal proof | A crystal like a cube
In a crystal the electric current is $J = \sigma E$, where $E$ is the electric field and $\sigma$ is a real $3 \times 3$ matrix. Suppose the crystal has the symmetries of a cube, so that $\sigma$ commutes with all turns that carry a cube with its centre at the origin and its sides along the axes to itself.

(a) Show that $\sigma$ is a number times the identity.

(b) Now let the crystal be stretched along the third axis. The turns that are left are those by multiples of $90^\circ$ about this axis and the half turns about the two other axes. How many free numbers has $\sigma$?
+++ hint
(a) First use the half turns about the three axes.
+++
(a) The half turn about the third axis is the diagonal matrix with $-1, -1, 1$. If $\sigma$ commutes with it, the entries $\sigma_{13}, \sigma_{23}, \sigma_{31}, \sigma_{32}$ are zero. With the half turn about the first axis one gets $\sigma_{12} = \sigma_{21} = 0$. So $\sigma$ is diagonal. The turn by $120^\circ$ about the long diagonal carries the axes into each other, $e_1 \mapsto e_2 \mapsto e_3 \mapsto e_1$. As $\sigma$ commutes with it, the three entries are equal.

(b) The half turns still give a diagonal matrix. The turn by $90^\circ$ about the third axis carries $e_1$ to $e_2$, so $\sigma_{11} = \sigma_{22}$. All matrices with the diagonal entries $a, a, c$ commute with all these turns. So there are two free numbers. *The space falls into a plane and a line, two pieces of different kinds.*
:::

:::write odd-dimension proof | Real spaces of odd dimension
A group acts irreducibly on a real space $V$ of odd dimension. Show that each linear map $T : V \to V$ that commutes with the group is a real number times the identity. Give an example that shows that this is false for even dimensions.
+++ hint
What did the proof need from the complex numbers?
+++
The characteristic polynomial of $T$ is real and has odd degree. So it has a real zero $\lambda$. The map $T - \lambda$ commutes with the group and has a kernel other than zero. The kernel is kept, and $V$ is irreducible. So the kernel is $V$, and $T = \lambda$.

In the plane the turns by multiples of $120^\circ$ keep no line. All turns commute with them.
:::
