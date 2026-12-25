---
id: grp.cosets.transversal
status: draft
reading:
  - id: dev.grp.cosets.transversals.coordinates
    says: What a good choice brings, and what no choice can avoid.
says: |-
  Let $H$ be a subgroup of a group $G$. A *left transversal* of $H$ in $G$ is a subset $T$ of $G$ that contains exactly one
  element of each left coset of $H$. A *right transversal* contains exactly one element of each right coset.
needs: 'The *left cosets* of $H$ are the sets $gH = \lbrace gh : h \in H \rbrace$, and the right cosets are the sets $Hg$. The
  left cosets cut $G$ into pieces without overlap.'
techniques:
  - atom: tech.choose-a-transversal
    name: Choose a transversal
    says: Reach for it when a calculation needs one name for each left coset. Say what the choice changes, and check that the
      result does not depend on it.
  - atom: tech.replace-a-choice-by-a-rule
    name: Replace the choice by a rule
    says: '“The least remainder”, “the positive one”. A rule needs no axiom, and two people who follow it get the same
      transversal.'
  - atom: tech.measure-the-failure-with-a-subgroup
    name: Measure how far it is from a subgroup
    says: The product of two representatives $s$ and $t$ is $uh$, with a representative $u$ and some $h \in H$. Carrying in addition is such an $h$.
neighbours:
  same:
    items:
      - atom: grp.cosets.transversal-unique-factorisation
        name: Every $g \in G$ is $th$ in exactly one way, with $t \in T$ and $h \in H$
        says: This says the same without the word coset. The coset of $g$ gives $t$, and then $h = t^{-1}g$.
      - atom: grp.order.transversal-section-correspondence
        name: A map $\sigma$ from the left cosets to $G$ with $\sigma(C) \in C$
        says: Its values form a left transversal, and each left transversal gives such a map.
  stronger:
    items:
      - atom: grp.order.axiom-of-choice
        name: One element from each piece of any partition
        says: That such a set always exists is the axiom of choice. For left cosets too one needs it, if there are infinitely
          many and no rule is at hand.
  weaker:
    items:
      - atom: grp.products.complement
        name: A complement of a normal subgroup
        says: is a transversal that is itself a subgroup. Often there is none.
  elsewhere:
    items:
      - atom: tech.rewrite-to-a-normal-form
        name: A normal form
        how: only alike
        says: 'Lowest terms for fractions, the reduced remainder: one chosen name for each thing that has many. The things need not be cosets.'
      - name: The numbers $x$ with $0 \le x < 1$
        how: a case of this
        says: They are a transversal of $\mathbb{Z}$ in $\mathbb{R}$. Every real number is one of them plus a whole number, in
          one way only.
  confused:
    items:
      - atom: grp.cosets.false-left-transversal-is-right-transversal
        name: A right transversal
        says: 'In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$ the set $\lbrace e, (1\,3), (1\,3\,2) \rbrace$ is a left transversal. But $(1\,3)$ and
          $(1\,3\,2)$ lie in one right coset. (Products are read from right to left.)'
      - name: The set of left cosets
        says: 'The same number of elements, but the set of cosets needs no choice, and $T$ is a choice.'
  next:
    items:
      - atom: grp.cosets.index-multiplicative
        name: The tower law
        says: Representatives of $H$ in $G$ times representatives of $K$ in $H$ are representatives of $K$ in $G$.
---

## One from each

:::note
![weekdays]
*Two choices.* The next seven days, in the first row, are one transversal. The ringed days are another. Each column has one of each.
:::

What day of the week is it in a hundred days? Nobody counts to a hundred. A hundred is $98 + 2$, and $98$ days are fourteen weeks. So it is the same day as the day after tomorrow.

The days from today on, counted $0, 1, 2, \dots$, and the days before it fall into seven classes, one for each day of the week. They are the cosets of $7\mathbb{Z}$. To speak of a class we took one day from it, and took the nearest: $0, 1, \dots, 6$. That is a transversal. Is it the right one? The question has no answer. The days $0, 8, 16, 24, 32, 40, 48$ would do as well, since they too fall on seven different days of the week. A transversal is always a choice, and one has to ask what depends on it.

Many familiar rules are such choices.

| $G$ | $H$ | A transversal | How a $g$ is written |
| --- | --- | --- | --- |
| $\mathbb{Z}$, $+$ | $n\mathbb{Z}$, $n \ge 1$ | $0, 1, \dots, n - 1$ | remainder plus a multiple of $n$ |
| $\mathbb{R}$, $+$ | $\mathbb{Z}$ | the $x$ with $0 \le x < 1$ | fractional part plus whole part |
| non-zero real numbers, $\cdot$ | $\lbrace 1, -1 \rbrace$ | the positive ones | absolute value times sign |
| $S_4$ | the permutations that leave $4$ alone | $e, (1\,4), (2\,4), (3\,4)$ | first permute $1, 2, 3$, then put $4$ in its place |

The last column is the use of it. A transversal gives *coordinates*: each $g$ is $th$, with $t \in T$ and $h \in H$, in exactly one way.

::drills pick

## Why “exactly one”

:::write both-halves short | Two halves
Let $T$ be any subset of $G$. Show that $T$ meets every left coset of $H$ in *at least* one element exactly when every $g$ can be written as $th$. Then say which condition on writing goes with *at most* one.
+++ hint
$g = th$ says the same as $t \in gH$.
+++
$g = th$ with $h \in H$ means $t = gh^{-1} \in gH$. So $g$ can be written as $th$ exactly when some $t \in T$ lies in $gH$.

For a given $t \in gH$ there is only one $h$, namely $t^{-1}g$. So $g$ can be written in as many ways as there are elements of $T$ in $gH$. *At most one element in each left coset* goes with *at most one way to write each $g$*.
:::

So the definition is right for its purpose: existence of coordinates is one half of it, and uniqueness is the other. For finite $G$ this proves Lagrange’s theorem again. There are $|T| \cdot |H|$ pairs $(t, h)$ and $|G|$ elements.

:::note
*Two sides again.* In $g = th$ the subgroup stands on the right, so $T$ goes with *left* cosets. If you mix them up, invert.
:::

For right cosets one writes $g = ht$. The two are exchanged by taking inverses: if $T$ is a left transversal, then the $t^{-1}$ form a right one, because $g^{-1} = th$ gives $g = h^{-1}t^{-1}$.

::drills sides

## What a choice costs

:::note
![carry]
*Something is always left over.* With the digits $0, \dots, 9$ for the residues modulo $10$, $7 + 5$ is not a digit. What must be carried is the price.
:::

A transversal is a set, not a group. Take the digits $0$ to $9$ as a transversal of $10\mathbb{Z}$ in $\mathbb{Z}$. Then $7 + 5 = 12$ is not a digit. It is the digit $2$ plus $10$, and this $10$ in $H$ is what we carry. Could a cleverer choice avoid all carrying? Then $T$ would be closed under addition, and hence a subgroup of $\mathbb{Z}$ with ten elements. There is none: a subgroup of $\mathbb{Z}$ with a non-zero element is infinite.

:::claim closed | No carrying means a subgroup
Let $T$ be a left transversal of $H$ in $G$ with finitely many elements. If $T$ is closed under products, then $T$ is a subgroup of $G$.
+++
$T$ is not empty. Let $t \in T$. Its powers $t, t^2, t^3, \dots$ stay in the finite set $T$, so two of them agree, say $t^m = t^{m+k}$ with $k \ge 1$. Then $t^k = e$, so $e \in T$. And $t^{-1} = t^{k-1}$ is a power of $t$ or $e$, so it is in $T$ too.
:::

The proof used only that $T$ is finite and not empty. In general the question whether some transversal is a subgroup is a deep one. For a normal subgroup $H$ it asks whether $G$ can be put together from $H$ and the group of its cosets in the simplest way.

::drills subgroup

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write how-many proof | Both at once
Let $H$ be a subgroup of index $2$ in $G$. Show that every left transversal of $H$ is also a right transversal.
+++ hint
What are the two left cosets, and what are the two right cosets?
+++
One left coset is $H$, and the left cosets cut up $G$, so the other one is the rest of $G$. The same is true of the right cosets. So the left cosets are the right cosets, and a set with one element in each of the one kind has one in each of the other.
:::

::problem x.grp.cosets.index.15
