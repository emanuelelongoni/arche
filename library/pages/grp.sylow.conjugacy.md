---
id: grp.sylow.conjugacy
status: draft
reading:
  - id: dev.grp.sylow.conjugacy.conjugate-and-counted
    says: Why any two Sylow $p$-subgroups for the same prime $p$ are conjugate, and how one counts them.
  - id: dev.grp.sylow.flags.what-each-one-belongs-to
    says: What a Sylow $p$-subgroup of a group of matrices belongs to, and what this says about the others.
  - id: dev.grp.sylow.normaliser-self-normalising.back-inside
    says: What follows for the elements that leave a Sylow $p$-subgroup where it is.
says: |-
  Let $G$ be a finite group and $p$ a prime. Any two Sylow $p$-subgroups $S$ and $T$ of $G$ are conjugate: there is an element $g \in G$ with

  $$T = gSg^{-1} .$$
needs: 'Let $|G| = p^n m$, where $p$ does not divide $m$. A *Sylow $p$-subgroup* of $G$ is a subgroup with $p^n$ elements. Sylow proved that there is always one. In a finite group these are also the $p$-subgroups that lie in no larger one.'
techniques:
  - atom: tech.count-fixed-points-mod-p
    name: Let a group of prime power size move a finite set
    says: 'If the size of the set is not divisible by $p$, something stays fixed. Choose the set so that a fixed point is what you are looking for.'
  - atom: tech.act-on-cosets
    name: Let a group move the cosets
    says: 'A subgroup $T$ leaves the coset $gS$ where it is just when $T$ lies in $gSg^{-1}$.'
  - atom: tech.correct-it-by-a-known-element
    name: Correct it by a known element
    says: 'If $g$ sends $S$ to another Sylow subgroup of $K$, some $k \in K$ sends it back. Then $kg$ leaves $S$ where it is.'
neighbours:
  same:
    items:
      - atom: grp.actions.p-subgroup-fixes-a-coset
        name: A $p$-subgroup leaves some coset of $S$ where it is
        says: 'The same in the language of actions. This is the heart of the first proof.'
  stronger:
    items:
      - atom: grp.sylow.containment
        name: Every $p$-subgroup lies in a conjugate of $S$
        says: 'If the $p$-subgroup is itself a Sylow $p$-subgroup, it is equal to this conjugate.'
      - atom: grp.sylow.counting
        name: How many Sylow subgroups there are
        says: 'They form one orbit under conjugation. So their number divides $m$. It also leaves the remainder $1$ modulo $p$.'
  weaker:
    items:
      - atom: grp.sylow.normal-iff-unique
        name: A Sylow $p$-subgroup is normal exactly when it is the only one
        says: 'For its conjugates are all Sylow $p$-subgroups.'
  elsewhere:
    items:
      - atom: grp.sylow.sylow-of-gl
        name: Triangular matrices
        how: an example
        says: 'Over a finite field with $q$ elements, $q$ a power of $p$, each Sylow $p$-subgroup of the group of all invertible matrices consists, in a suitable basis, of the upper triangular matrices with $1$ on the diagonal.'
  confused:
    items:
      - atom: grp.sylow.false-same-order-means-conjugate
        name: Subgroups with the same number of elements are conjugate
        says: 'False in general, even for $p$-subgroups. The same size alone is not enough. It is enough if both are Sylow subgroups for the same prime.'
      - atom: grp.sylow.false-conjugacy-in-infinite-groups
        name: The same in an infinite group
        says: 'False in general, if one calls a $p$-subgroup that lies in no larger one a Sylow $p$-subgroup.'
  next:
    items:
      - atom: grp.sylow.frattini-argument
        name: Frattini’s argument
        says: 'If $K$ is a normal subgroup of $G$ and $S$ a Sylow $p$-subgroup of $K$, then every element of $G$ is a product of an element of $K$ and one that leaves $S$ where it is.'
      - atom: grp.sylow.normaliser-self-normalising
        name: What leaves $N(S)$ where it is
        says: 'Only the elements of $N(S)$ itself, where $N(S)$ consists of the elements that leave $S$ where it is.'
---

## The mirrors of a polygon

:::note
![mirrorkinds]
*All alike, or of two kinds.* The pentagon has five mirrors. Each goes through a corner and the middle of a side. In the hexagon three go through corners, and the three dashed ones through the middles of two sides.
:::

Along which lines can one fold a regular polygon so that the two halves lie on each other? A regular polygon with $n$ corners has $n$ such lines. Call them its *mirrors*.

In the pentagon all five mirrors look the same. In fact one can turn the pentagon so that any one of them comes to the place of any other. In the hexagon this is not possible: a mirror through corners never comes to the place of a mirror through sides.

| Corners | Symmetries | Mirrors | Kinds of mirrors |
| --- | --- | --- | --- |
| $3$ | $6 = 2 \cdot 3$ | $3$ | one |
| $4$ | $8$ | $4$ | two |
| $5$ | $10 = 2 \cdot 5$ | $5$ | one |
| $6$ | $12 = 4 \cdot 3$ | $6$ | two |
| $7$ | $14 = 2 \cdot 7$ | $7$ | one |

For a regular polygon there is one kind for odd $n$, and there are two kinds for even $n$. One can see this in the pictures. But that there is only one kind for odd $n$ can also be read from the second column, without any picture.

A reflection $s$ is its own inverse. So $e$ and $s$ form a subgroup with two elements. If $n$ is odd, then $2$ divides the number $2n$ of symmetries only once. So these small subgroups are Sylow $2$-subgroups, and the theorem says that any two are conjugate: $t = gsg^{-1}$. This means that $g$ carries the mirror of $s$ to the mirror of $t$. If $n$ is even, then $4$ divides $2n$. So the subgroups with two elements are too small to be Sylow subgroups, and the theorem says nothing about them.

:::write hexagon short | The hexagon
Which subgroups of the $12$ symmetries of the hexagon does the theorem speak of, for $p = 2$? Find one that contains the reflection in a mirror through two corners.
+++ hint
It must have four elements. Which other symmetries carry this mirror to itself?
+++
Those with four elements. Take a mirror through two corners and the mirror at right angles to it, which goes through the middles of two sides. The two reflections, their product, which is the half turn, and $e$ form a subgroup with four elements.
:::

:::note
![crosses]
*Three crosses.* Each belongs to one Sylow $2$-subgroup of the hexagon. A turn by $60^\circ$ carries each to another one.
:::

So in the hexagon one has to look at *crosses* of two mirrors, one of each kind. There are three crosses, and a turn carries any one to any other. The mirrors are of two kinds, but the crosses are again all alike.

This is what the theorem says for every finite group and every prime. Small $p$-subgroups may be of many kinds. Those of full size are of one kind only.

## What it means to be conjugate

If $S$ does something at one place, $gSg^{-1}$ does the same at the place to which $g$ carries it. So the theorem says that a Sylow $p$-subgroup is known as soon as one knows *where* it is. Its inner structure is always the same.

| The group $G$ | A Sylow $p$-subgroup | What $g$ changes |
| --- | --- | --- |
| symmetries of the hexagon, $p = 2$ | $e$, the half turn, the reflections in a cross | which cross |
| permutations of $p$ things | the powers of one cycle of length $p$ | the names of the things |
| invertible $2 \times 2$ matrices with entries in $\mathbb{F}_p$ | the matrices with determinant $1$ that fix each vector of one line through $0$ | which line |

In the last row take the line of the first basis vector. Then the matrices are
$$\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}, \qquad x \in \mathbb{F}_p ,$$
and there are $p$ of them. The theorem says that every subgroup with $p$ elements looks like this in a suitable basis.

::drills alike

## How one uses it

**Show it for one.** Conjugate subgroups are isomorphic. So if one Sylow $p$-subgroup of $G$ is cyclic, or commutative, all are. If one of them lies in a normal subgroup $K$, all do, for $gSg^{-1}$ lies in $gKg^{-1} = K$.

**Normal exactly when it is the only one.** $S$ is normal exactly when all its conjugates are $S$ itself. By the theorem this means that there is no other Sylow $p$-subgroup.

**Correct an element.** This use is the most surprising. An element $g$ does something that one does not want. The theorem gives a second element that undoes just this.

:::write frattini proof | Correct it
Let $K$ be a normal subgroup of a finite group $G$, and $S$ a Sylow $p$-subgroup of $K$. Show that each $g \in G$ is a product $g = kh$ with $k \in K$ and $hSh^{-1} = S$.
+++ hint
Where does $gSg^{-1}$ lie, and how many elements has it?
+++ hint
Use the theorem in the group $K$, not in $G$.
+++
$gSg^{-1}$ lies in $gKg^{-1} = K$, and it has as many elements as $S$. So it is a Sylow $p$-subgroup of $K$ too. By the theorem, used in $K$, there is an element $k \in K$ with $gSg^{-1} = kSk^{-1}$. Put $h = k^{-1}g$. Then $hSh^{-1} = k^{-1}(gSg^{-1})k = S$, and $g = kh$.
:::

::drills carry

## Two proofs

Both use the same fact. Let a group $T$ with $p^k$ elements move a finite set $X$. The size of each orbit divides $p^k$, so it is $1$ or a multiple of $p$. So $|X|$ and the number of fixed points leave the same remainder modulo $p$. In particular: *if $p$ does not divide $|X|$, some point is fixed.*

So we look for a set on which a fixed point tells us that $T$ is a conjugate of $S$.

### Let $T$ move the cosets of $S$

:::note
![fixedcoset]
*One coset stays.* Here $G$ consists of the $12$ symmetries of the hexagon, and $S$ and $T$ belong to two different crosses. $T$ moves the three cosets of $S$. It exchanges two and leaves one where it is, and this is not $S$ itself.
:::

Let $X$ be the set of the left cosets $gS$. There are $|G|/|S| = m$ of them, and $p$ does not divide $m$. Let $t \in T$ send $gS$ to $tgS$. So there is a coset $gS$ with $tgS = gS$ for all $t \in T$.

:::claim fixed-coset | What a fixed coset says
Let $S$ and $T$ be subgroups of a group $G$, and let $g \in G$. Then $tgS = gS$ for all $t \in T$ exactly when $T \subseteq gSg^{-1}$.
+++
$tgS = gS$ means $g^{-1}tg \in S$, and this means $t \in gSg^{-1}$.
:::

So $T \subseteq gSg^{-1}$. Both have $p^n$ elements, so they are equal. This proves the theorem.

### Let $T$ move the conjugates of $S$

Now let $X$ be the set of all conjugates of $S$. Each has as many elements as $S$, so it is a Sylow $p$-subgroup. The aim is to show that $T$ is one of them. Let elements $t$ send $R$ to $tRt^{-1}$. One needs a fact about Sylow $p$-subgroups $R$ and $S$:

> If $sRs^{-1} = R$ for all $s \in S$, then $R = S$.

It is proved on the page about [the number of Sylow subgroups](/atom/grp.sylow.counting): the products $sr$ form a subgroup whose size is a power of $p$, and it cannot be larger than $S$ or $R$.

But this time we do not know how many elements $X$ has. So we first let $S$ itself move $X$. By the fact it fixes only one point, $S$. So $|X|$ leaves the remainder $1$ modulo $p$. In particular $p$ does not divide $|X|$.

Then we let $T$ move $X$. So it fixes some $R$ in $X$. By the same fact, now for $T$ and $R$, we have $R = T$. So $T$ is a conjugate of $S$.

|  | Moving the cosets | Moving the conjugates |
| --- | --- | --- |
| Why does $p$ not divide the size of the set? | it is $m$ | first let $S$ move it |
| What does a fixed point say? | $T \subseteq gSg^{-1}$ | $T = R$ |
| Where is it used that $T$ is as large as $S$? | only in the last step | in the fact about $R$ and $T$ |
| What else does one learn? | every subgroup with $p^k$ elements lies in a conjugate of $S$ | the number of Sylow $p$-subgroups is $1$ modulo $p$ |

::proofs conjugate-two

The first proof is shorter. The second one proves two theorems at once. For when it is finished, one knows that $X$ consists of *all* Sylow $p$-subgroups, and $|X|$ has already been found modulo $p$.

:::write from-memory proof | From memory
Prove without looking back that $T$ lies in a conjugate of $S$, if $S$ is a Sylow $p$-subgroup of $G$ and $T$ a subgroup with $p^k$ elements. Where do you use that $S$ is a Sylow subgroup?
+++ hint
Which set does $T$ move, and how large is it?
+++
Let $t \in T$ send the coset $gS$ to $tgS$. The size of each orbit divides $p^k$, so it is $1$ or a multiple of $p$. The number of cosets is $|G|/|S|$. **Because $S$ is a Sylow $p$-subgroup,** $p$ does not divide this number. So not all orbits have a size divisible by $p$, and there is a coset $gS$ with $tgS = gS$ for all $t \in T$. Then $g^{-1}tg \in S$ for all $t \in T$, and so $T \subseteq gSg^{-1}$.
:::

## Where it stops

The group has to be finite. Take a polygon with infinitely many corners: the points $\dots, -1, 0, 1, 2, \dots$ on a line. Its symmetries are the shifts $x \mapsto x + c$ and the reflections $x \mapsto c - x$, with an integer $c$. Again there are two kinds of mirrors, those in a point of the row and those in the middle between two neighbours. Consider the subgroups that consist of $e$ and one reflection. In each of them every element has order $1$ or $2$, and none lies in a larger subgroup in which the order of every element is a power of $2$. So they are as large as such subgroups can be here. But they are not all conjugate.

In the hexagon crosses of two mirrors took the place of single mirrors. Here there are no crosses, since there is no half turn that goes with two mirrors at once: the product of two different reflections is a shift, and it never comes back.

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write twice-odd proof | Twice an odd number
Let $G$ be a group with $2m$ elements, where $m$ is odd. Show that any two elements of order $2$ in $G$ are conjugate, and that the number of these elements divides $m$. What does this say about the mirrors of a regular polygon?
+++ hint
To which Sylow subgroup does an element of order $2$ belong?
+++ hint
For the number: how many elements commute with an element $t$ of order $2$? Is this number even?
+++
The Sylow $2$-subgroups of $G$ have two elements. If $s$ and $t$ have order $2$, then $\lbrace e, s \rbrace$ and $\lbrace e, t \rbrace$ are Sylow $2$-subgroups. So $\lbrace e, t \rbrace = g \lbrace e, s \rbrace g^{-1}$ for some $g \in G$. Since $geg^{-1} = e$, we have $t = gsg^{-1}$.

So the elements of order $2$ form a single orbit under conjugation. There is at least one, since $G$ has a Sylow $2$-subgroup. The orbit of $t$ has $2m/|C|$ elements, where $C$ is the subgroup of all elements that commute with $t$. It contains $\lbrace e, t \rbrace$, so $|C| = 2d$ for some $d$. So the number of elements of order $2$ is $m/d$, and it divides $m$.

A regular polygon with an odd number $n$ of corners has $2n$ symmetries. The elements of order $2$ are the $n$ reflections, since a turn of order $2$ does not exist for odd $n$. They are all conjugate, so each mirror can be carried to each other one. Here $d = 1$: only $e$ and $t$ commute with $t$.
:::

::problem x.grp.sylow.conjugacy-and-counting.13

::problem x.grp.sylow.conjugacy-and-counting.15
