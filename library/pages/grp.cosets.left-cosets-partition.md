---
id: grp.cosets.left-cosets-partition
status: draft
reading: dev.grp.cosets.lagrange.equal-cosets
says: Let $H$ be a subgroup of a group $G$. Every element of $G$ lies in exactly one left coset of $H$. So two
  left cosets are equal or have no element in common.
needs: The *left coset* $gH$ is the set of all $gh$ with $h \in H$. A *partition* of a set is a cut into
  non-empty pieces such that each element is in exactly one.
techniques:
  - atom: tech.partition-and-compare-sizes
    name: Cut, then compare
    says: To count a set, cut it into pieces that you can compare with each other. The proposition supplies the cut.
  - name: Find the relation behind a cut, or the map
    says: To prove that some sets are a partition, it is seldom best to check “no overlap” directly. Look for an
      equivalence relation whose classes they are, or a map whose fibres they are. Then what is left is to
      recognise the pieces.
neighbours:
  same:
    items:
      - atom: grp.cosets.coset-equality
        name: $aH = bH$ exactly when $b \in aH$
        says: Each follows from the other in a line.
  stronger:
    items:
      - name: If $S$ contains $e$, its different left translates never overlap *exactly* when $S$ is a subgroup
        says: 'The proposition is one direction. For the other: if $s \in S$, then $s^{-1}S$ and $S$ both contain $e$,
          so $s^{-1}S = S$. This says that $s^{-1}t \in S$ for all $s, t \in S$, which is enough for a
          subgroup.'
      - atom: grp.actions.orbits-partition
        name: The orbits of an action partition the set
        says: The proposition is the case of $H$ moving $G$ by multiplication.
      - atom: grp.order.equivalence-and-partition
        name: The classes of an equivalence relation partition the set
        says: This is more general and knows nothing of groups.
  elsewhere:
    note: |-
      ![line]
      Two of the parallels to $H$. Every point of the plane is on exactly one line of the whole family.
    items:
      - name: Parallel lines fill the plane
        how: a case of this
        says: Take a line through the origin in the plane under addition.
      - atom: grp.order.kernel-of-a-map
        name: The non-empty fibres of any map partition its domain
        how: this is a case of it
        says: 'with the map $g \mapsto gH$. And every partition comes from a map in this way: send each element to its
          piece.'
  confused:
    note: |-
      ![overlap]
      $S = \lbrace 0, 1, 2 \rbrace$ and $1 + S$ in $\mathbb{Z}/4$.
    items:
      - atom: grp.cosets.false-translates-of-any-subset-partition
        name: The translates of a non-empty subset
        says: 'all have one size and cover the group, since $x = (xs^{-1})s$ for any $s \in S$, and yet they may
          overlap: $\lbrace 0, 1, 2 \rbrace$ in $\mathbb{Z}/4$.'
      - atom: grp.cosets.double-coset
        name: Double cosets
        says: partition the group too, into pieces that may have different sizes.
  next:
    items:
      - atom: grp.cosets.lagrange
        name: Lagrange’s theorem
        says: adds that the pieces have one size, and counts.
---

## What it says and what it does not

:::note
![sides]
The three left cosets are the rows. The lines join the right cosets: another cut of the same group.
:::

In $S_3$, composed from right to left, let $H = \lbrace e, (1\,2) \rbrace$. The six products $gH$ are only three sets, $\lbrace e, (1\,2) \rbrace$, $\lbrace (1\,3), (1\,2\,3) \rbrace$ and $\lbrace (2\,3), (1\,3\,2) \rbrace$, and they use up the group.

It speaks of the *different* cosets. The $gH$, one for each $g$, overlap all the time, because many of them are the same set. And it does not say that the pieces are equal in size. That is true as well, and it is [a statement of its own](/atom/grp.cosets.cosets-same-size).

::drills which

## Three proofs

### By a relation

:::note
![properties]
:::

Say $a \sim b$ when $a^{-1}b \in H$. Then $a \sim a$ because $e \in H$; $a \sim b$ gives $b \sim a$ because $(a^{-1}b)^{-1} = b^{-1}a$; and $a \sim b$, $b \sim c$ give $a \sim c$ because $(a^{-1}b)(b^{-1}c) = a^{-1}c$. The class of $a$ is $aH$, and the classes of an equivalence relation partition the set.

### By an overlap

:::note
![steps]
:::

Each $g$ is in $gH$. If $aH$ and $bH$ share an element, then $ah = bk$ with $h, k \in H$, so $a = bkh^{-1}$ and $aH = b(kh^{-1})H = bH$.

### By an action

:::note
![moveright]
:::

Let $H$ move the set $G$: the element $h$ sends $g$ to $gh^{-1}$. The orbit of $g$ is $gH$, and the orbits of any action partition the set that is moved.

|  | Relation | Overlap | Action |
| --- | --- | --- | --- |
| Shows which part of “subgroup” does what | yes: $e$, inverses and products give one property each | no: all is in $kh^{-1} \in H$ | no: it is hidden in “action” |
| What has to be known before | equivalence relations | nothing | actions and orbits |
| What else the same proof gives | what breaks when one condition is dropped | the criterion for equal cosets | every partition into orbits: conjugacy classes, double cosets |
| When to prefer it | to understand | to be quick | to go further |

::proofs partition-three

:::note
*A comparison should end in a judgement.* Three ways of writing, one idea.
:::

Are they three ideas? Take $kh^{-1}$ from the second proof and look for it in the others. In the first it is symmetry and transitivity done in one step. In the third it is the fact that one can go back from any point of an orbit. All three rest on this: going from one element of a coset to another is a step in $H$, and steps in $H$ can be reversed and combined.

:::note
![double]
*Take a proof along.* Here $H = K = \lbrace e, (1\,2) \rbrace$ in $S_3$. The pieces have different sizes, and still they are a cut.
:::

:::write which-proof short | Which proof carries over?
Let $H$ and $K$ be subgroups of $G$. The double cosets are the sets $HgK = \lbrace hgk \rbrace$. Which of the three proofs shows with the fewest changes that they partition $G$? Say what has to be changed.
+++ hint
In the third proof, which group moves $G$, and how?
+++
The proof by an action: let the pairs $(h, k)$ in $H \times K$ move $G$ by $g \mapsto hgk^{-1}$. The orbit of $g$ is $HgK$, and nothing else changes. The relation “$b = hak$ for some $h$ and $k$” works as well, but its three properties have to be checked again.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## A problem

:::write two-cuts proof | Two cuts at once
Let $H$ and $K$ be subgroups of $G$. Cut $G$ into the left cosets of $H$, and also into the left cosets of $K$. Show that where a piece of the first cut meets a piece of the second, they meet in a left coset of $H \cap K$. What does this say in $\mathbb{Z}$, with $H = 4\mathbb{Z}$ and $K = 6\mathbb{Z}$?
+++ hint
If $x$ is in both, rename both cosets.
+++
Let $x \in aH \cap bK$. Then $aH = xH$ and $bK = xK$, and $xH \cap xK = x(H \cap K)$, because $xh = xk$ gives $h = k$.

In $\mathbb{Z}$: numbers with a given remainder modulo $4$ and a given remainder modulo $6$ either do not exist, or form one class modulo $12$, since $4\mathbb{Z} \cap 6\mathbb{Z} = 12\mathbb{Z}$. They exist exactly when the two remainders are both even or both odd.

![twocuts]
:::
