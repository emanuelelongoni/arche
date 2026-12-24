---
id: grp.cosets.coset
status: draft
reading:
  - id: dev.grp.cosets.lagrange.equal-cosets
    says: From the first cosets to Lagrange’s theorem, with the reason why they are all alike.
needs: 'You need to know what a *subgroup* is: a subset that contains $e$, contains the product of any two of
  its elements, and contains the inverse of each.'
techniques:
  - atom: tech.absorb-a-subgroup-element
    name: Absorb an element
    says: 'An element of $H$ that stands next to $H$ disappears: $(ah)H = aH$. Reach for it when a representative
      has picked up an extra factor. It works only next to $H$: in $haH$ the $h$ cannot in general be dropped.
      One may drop it exactly when $a^{-1}ha \in H$.'
  - atom: tech.check-well-definedness
    name: Check that the name does not matter
    says: A coset has as many names as elements. Whenever something is defined by a formula in $g$ for the coset
      $gH$, ask whether another name gives the same result.
neighbours:
  same:
    items:
      - name: A non-empty set $S$ such that $ab^{-1}c \in S$ for all $a, b, c \in S$
        says: This describes cosets without naming any subgroup. The subgroup can be found again as $s^{-1}S$, for any
          $s$ in $S$.
        more: grp.cosets.cosets-characterised
  stronger:
    items:
      - atom: grp.actions.orbits-partition
        name: An orbit
        says: A coset $gH$ is the orbit of $g$ when $H$ moves $G$ by multiplying on the right. In a general orbit the
          points need not correspond one to one to the elements of the group that moves them.
  weaker:
    items:
      - atom: grp.foundations.subgroup
        name: A subgroup
        says: is a coset that contains $e$.
  elsewhere:
    note: >-
      ![fibres]

      The fibres of a homomorphism over its image are the cosets of its kernel. Here $H$ is the kernel, and each
      coset stands above its value.
    items:
      - atom: grp.actions.eg-linear-equation-as-a-torsor
        name: The solutions of a linear equation
        how: a case of this
        says: 'Take vectors under addition, and an equation that has a solution: without one the set is empty, and no
          coset. What is lost in this translation is scaling: a coset is moved by adding, and nothing is said
          about multiples.'
      - atom: grp.homs.fibres-of-homomorphism
        name: A fibre of a homomorphism, if it is not empty
        how: a case of this
        says: 'It is a coset of the kernel. The converse fails: a coset $aH$ of a subgroup that is not normal is not a
          fibre of any homomorphism $f$. For the fibre that contains $a$ is $a\ker f$, and from $aH = a\ker f$
          one gets $H = \ker f$, which is normal.'
      - atom: grp.actions.torsor
        name: A torsor
        how: carried over by a choice of one point
        says: A non-empty set that a group moves about, with exactly one element of the group carrying any point to any
          other. A coset $gH$ is one, when $h \in H$ moves $x$ to $xh^{-1}$, and every torsor becomes a copy of
          its group as soon as one point is chosen to be $e$.
  confused:
    note: |-
      ![sides]
      The same six elements, cut twice: the rows are the $gH$, the lines the $Hg$.
    items:
      - atom: grp.cosets.false-left-coset-is-right-coset
        name: $Hg$
        says: 'In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$ and $g = (1\,3)$: $gH = \lbrace (1\,3), (1\,2\,3) \rbrace$
          and $Hg = \lbrace (1\,3), (1\,3\,2) \rbrace$.'
      - atom: grp.cosets.conjugate-subgroup
        name: $gHg^{-1}$
        says: is always a subgroup. With the same $g$ and $H$ it is $\lbrace e, (2\,3) \rbrace$.
      - atom: grp.actions.conjugacy-class
        name: A conjugacy class
        says: collects $ghg^{-1}$ for one $h$ and all $g$; a coset collects $gh$ for one $g$ and all $h$. The class of
          $(1\,2)$ in $S_3$ has three elements, and $3$ is not the size of any coset of this $H$.
---

## What a clock leaves out

:::note
![clockface]
*One hand, many hours.* The clock cannot tell the marked hours apart.
:::

A clock on the wall shows three. How many hours have passed since midnight on New Year’s Eve? The clock does not know. It may be $3$, or $15$, or $27$, or any number of hours that differs from these by a multiple of twelve. If we count the hours before midnight as negative, it may also be $-9$. What the clock shows is not a number. It is a whole set of numbers, and it shows that set exactly:

$$3 + 12\mathbb{Z} = \lbrace \dots, -9, 3, 15, 27, \dots \rbrace .$$

Such a set is a *coset*: one element, and everything one gets from it by a subgroup, here the multiples of twelve. The element is only a name. $15 + 12\mathbb{Z}$ is the same set. Yet one can calculate with the set as it is. Five hours later the clock shows eight, whichever of the hours it was.

## You may have met one already

:::note
![line]
In the plane: a line $H$ through the origin, and the parallel through $v$.
:::

Many familiar sets are cosets under another name.

| What you may call it | The group $G$ | The subgroup $H$ | The coset |
| --- | --- | --- | --- |
| the whole numbers that leave remainder $2$ when divided by $5$ | $\mathbb{Z}$, $+$ | $5\mathbb{Z}$ | $2 + 5\mathbb{Z}$ |
| a line in the plane that misses the origin | $\mathbb{R}^2$, $+$ | the parallel line through the origin | $v + H$, for any point $v$ on it |
| all solutions of $Ax = b$, if there is one | $\mathbb{R}^n$, $+$ | the solutions of $Ax = 0$ | $x_0 + H$, for any one solution $x_0$ |
| $F(x) + C$ | differentiable functions on $\mathbb{R}$, $+$ | the constants | $F + H$ |
| the permutations that send $4$ to $2$ | $S_4$ | those that leave $4$ alone | $gH$, for any one of them, $g$ |

In each case one solution and the subgroup give all solutions. In the last one the group is not commutative, and the side matters. (Here and below, products of permutations are composed from right to left.) The other set, $Hg$, is something else: the permutations that send to $4$ what $g$ sends to $4$.

::drills practice

## Why this is the right definition

:::note
*Try to make it yourself.* A definition that arrives finished looks arbitrary. After a minute of trying one sees that there is a single real choice in it, and which.
:::

:::write find-it line
Remainders cut $\mathbb{Z}$ into $n$ pieces: $a$ and $b$ are in one piece when $a - b$ is a multiple of $n$. Suppose you wanted to cut *any* group $G$ like this, with a subgroup $H$ in the place of the multiples of $n$. What would you say in the place of “$a - b$ is a multiple of $n$”?
:::

There is no subtraction in $G$, but there is an inverse. So say that $a$ and $b$ are alike when $a^{-1}b \in H$, or when $ba^{-1} \in H$. For whole numbers these are the same condition. In general they are not, and here is where the two kinds of coset come from: the $b$ with $a^{-1}b \in H$ are the elements of $aH$, and the $b$ with $ba^{-1} \in H$ are those of $Ha$.

That is how one may find the definition. What makes it the *right* one is that nothing else would do. What do we want from the cut? That it respects the group: if $a$ and $b$ are alike, then so are $ga$ and $gb$, for every $g$.

:::claim only-cosets | There is no other way
Let $\sim$ be an equivalence relation on a group $G$ such that $a \sim b$ implies $ga \sim gb$ for all $g$. Then the class of $e$ is a subgroup $H$, and the classes are exactly the left cosets of $H$. Conversely, for every subgroup $H$ the relation “$aH = bH$” is such a relation.
+++
Let $H$ be the class of $e$. If $h$ and $k$ are in $H$, multiply $h \sim e$ on the left by $k$: $kh \sim k \sim e$, so $kh \in H$. Multiply $h \sim e$ by $h^{-1}$: $e \sim h^{-1}$, so $h^{-1} \in H$. Hence $H$ is a subgroup. And $b \sim a$ exactly when $a^{-1}b \sim e$, that is, when $b \in aH$.

Conversely, “$aH = bH$” is an equivalence relation because equality is, and multiplying $aH = bH$ on the left by $g$ gives $gaH = gbH$.
:::

:::note
![conjugates]
The third rival in the table below: the sets $gHg^{-1}$ in $S_3$. They have the right size, and all of them contain $e$.
:::

So whoever asks for a cut that multiplication on the left does not disturb is asking for left cosets, whether they know it or not. If multiplication on the right is not to disturb it either, then $h \sim e$ gives $ghg^{-1} \sim e$ too. So $H$ has to be a [normal subgroup](/atom/grp.cosets.normal-subgroup), and then [the pieces themselves can be multiplied](/atom/grp.order.congruence-on-group).

:::note
![double]
*Look at its rivals.* Each fails, or succeeds, for a reason that can be said in a line. Here is the second one, for $H = \lbrace e, (1\,2) \rbrace$ in $S_3$.
:::

| What if one had said … | What one gets |
| --- | --- |
| $a^{-1}b \in S$ for some subset $S$ that is not a subgroup | no equivalence relation: at least one of its three properties fails |
| $b = hak$ with $h, k \in H$ | a cut again, into the *double cosets* $HaH$, but the pieces need not have one size |
| the sets $gHg^{-1}$ in place of $gH$ | sets of the right size that all contain $e$, so any two of them overlap |
| $ba^{-1} \in H$ | the right cosets. They answer the mirror question: which cuts does multiplication on the right not disturb? |

::drills rivals

## Techniques that use it

::techniques

## Its neighbours

::neighbours

## Problems

:::write left-is-right proof | Every left coset is a right coset
Of another subgroup, perhaps. Let $H \le G$ and $g \in G$. Find a subgroup $K$ with $gH = Kg$, and show that there is only one.
+++ hint
Write $gh$ as something times $g$.
+++ hint
If $gH = Kg$, what is $gHg^{-1}$?
+++
$gh = (ghg^{-1})g$, so $gH = (gHg^{-1})g$, and $K = gHg^{-1}$ is a subgroup. If also $gH = K'g$, multiply on the right by $g^{-1}$: $K' = gHg^{-1}$.
:::

::problem x.grp.cosets.cosets.07
