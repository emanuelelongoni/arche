---
id: top.compact.tychonoff
status: draft
reading:
- id: dev.top.compact.tychonoff.shoes-and-socks
  says: Why the theorem is not obvious, what it has to do with choosing, and a proof in which one looks at one coordinate
    at a time.
- id: dev.top.finite.plane-colouring.seven-points
  says: 'What the theorem is good for: infinitely many wishes can be granted if any finitely many can.'
- id: dev.top.compact.peano-curve.yes-and-no
  says: The case of countably many spaces with distances, where a sequence and a diagonal are enough.
says: |-
  Let $X_i$ be a compact space for each $i$ in a set $I$, however large. Then the product $\prod_{i \in I} X_i$ is **compact**.

  A point of the product is a choice $x = (x_i)$ of one point $x_i$ in each $X_i$. A set is open if with each of its points it contains all $y$ for which *finitely many* coordinates $y_i$ satisfy conditions $y_i \in U_i$, with $U_i$ open around $x_i$.
needs: What a [compact](/atom/top.compact.sequential) space is, and what the [open sets of a product](/atom/top.built.product)
  are.
techniques:
- atom: logic.models.colouring
  name: Turn an object into a point, and wishes into closed sets
  says: Look for a function, a colouring or a choice. Let the product consist of all candidates. If each wish concerns finitely
    many coordinates, it is a closed set. If any finitely many wishes can be granted, all can.
- atom: top.compact.subbase
  name: Look only at simple coverings
  says: It is enough to consider coverings by sets that make a condition on one single coordinate. Then the problem falls
    apart into one problem for each coordinate.
- atom: top.compact.ultrafilter
  name: Decide everything first
  says: Enlarge a family of sets until it decides about every set. Then it has a limit in each coordinate, and these limits
    form the point.
- atom: top.compact.countable-product
  name: Take the diagonal
  says: For countably many spaces with distances, choose subsequences one after the other, and take the $n$-th term of the
    $n$-th.
neighbours:
  weaker:
    items:
    - atom: top.tube.projection
      name: Two factors
      says: This needs only that around a compact fibre there is a whole tube. No choice is needed.
    - atom: top.compact.countable-product
      name: Countably many spaces with distances
      says: The product has a distance too, and sequences are enough.
    - atom: comb.order.hall-infinite
      name: Finite factors
      says: A product of finite spaces is compact. This case is behind the theorems on colourings and on partners.
  same:
    items:
    - atom: top.compact.tychonoff-choice
      name: The axiom of choice
      says: If the theorem holds for all families of compact spaces, then every family of nonempty sets has a choice function.
        So the theorem and the axiom are equivalent.
  elsewhere:
    items:
    - atom: logic.models.compactness
      name: The compactness theorem of logic
      how: for such sentences a case of this
      says: 'For sentences built from yes-or-no statements: a valuation is a point of a product of two-point spaces, and each
        sentence is a closed condition on finitely many coordinates.'
  confused:
    items:
    - name: The box topology
      says: 'Here one may prescribe an open set for *every* coordinate at once. With these open sets a product of infinitely
        many two-point spaces is not compact: every single point is open.'
    - name: Every sequence has a convergent subsequence
      says: This may fail in the product, although it is compact. See the second problem below.
  next:
    items:
    - atom: top.metrisation.stone-cech
      name: The largest compactification
      says: All bounded continuous functions on $X$ together put $X$ into a product of intervals. Its closure there is compact.
    - name: Weak limits
      says: The unit ball of a dual space is a closed part of a product of closed discs, one for each vector. So it is compact
        for convergence at each vector.
---

## A first use

For each day of an endless calendar, past and future, a guard is to be named, and there are three guards. There are rules, perhaps endlessly many, and each rule speaks about finitely many days: "on Monday and Tuesday of this week A and B are not both on duty", "in this week C is on duty at least twice". A rule for *every* week counts as endlessly many rules. Suppose that for every *finite* collection of rules somebody has shown you a calendar that obeys them. Is there one calendar that obeys all?

A calendar is a point of the product of infinitely many sets with three elements, one for each day. These sets are finite, so they are compact. By the theorem the product is compact. The calendars that obey one rule form a closed set, for if a calendar breaks the rule, so do all calendars that agree with it on the finitely many days of the rule. Any finitely many of these closed sets have a common point. *So all of them have one.*

Nobody has told us how to find this calendar. The theorem says only that it exists.

:::pause
Where does the argument fail for the rules "A is on duty on some day after day $n$", one for each $n$, and "A is on duty on at most one day"?
+++
The first rules do not speak about finitely many days. The set of calendars that obey such a rule is not closed: a calendar that breaks it can be changed far away. And indeed any finitely many of all these rules can be obeyed, but not all.
:::

## The same product in many places

| For each | one chooses | A point of the product |
| --- | --- | --- |
| day | one of three guards | a calendar |
| country | one of four colours | a colouring of the map |
| place $n = 1, 2, 3, \dots$ | $0$ or $1$ | an endless list |
| number $x$ | a number in $[0, 1]$ | a function from $\mathbb R$ to $[0, 1]$ |
| set $A$ of numbers | yes or no | a decision about every set |
| continuous function $f : X \to [0, 1]$ | its value | the place of a point of $X$, seen by all functions |

In the fourth row a sequence of points is a sequence of functions, and it converges if the functions converge at every single $x$. No uniformity is asked for. So the theorem speaks about convergence at each place.

::drills closed-conditions

## How it can be proved

*It is not enough to choose limits one coordinate after another.* For infinitely many coordinates, a subsequence that is good for the first, then one for the second, and so on, leaves nothing in the end. A diagonal repairs this for a list of coordinates. For more coordinates than a list can hold, here are three proofs. Each avoids the endless repetition in its own way.

- *Coverings.* [It is enough](/atom/top.compact.subbase) to consider sets that look at one coordinate. Suppose that a family $\mathcal C$ of these has no finite part that covers. For each $i$ the sets of $\mathcal C$ that look at $i$ do not cover $X_i$, or finitely many would. So there is a point $x_i$ that they miss. The point $(x_i)$ is missed by all of $\mathcal C$.
- *Ultrafilters.* An ultrafilter on the product gives one on each $X_i$. It converges there to some $x_i$, and then the ultrafilter converges to $(x_i)$.
- *Partial points.* Find a cluster point of a net for some of the coordinates, and enlarge the set of these coordinates as long as possible. One can always add one more.

In each proof something is made as large as possible once and for all, and in each a point $x_i$ is chosen for every $i$. This cannot be avoided.

::drills which-proof

## What the assumption is for

If one factor is not compact, and no factor is empty, the product is not compact, for the factor is its continuous image. And what if we take other open sets? If one could prescribe all coordinates at once, there would in general be more open sets, and there can be coverings without a finite part. This happens already for infinitely many two-point spaces. *The product topology has so few open sets that the theorem holds, and enough for all projections to be continuous.*

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write converse proof | Back to the factors
Let the $X_i$ be nonempty spaces. Show that if the product is compact, then each $X_i$ is compact. What happens if one of them is empty?
+++ hint
What is the image of the product under one projection?
+++
Let $p_i$ be the projection to $X_i$. It is continuous. It reaches every point $a$ of $X_i$: take a point of the product, which exists by the axiom of choice, and replace its $i$-th coordinate by $a$. So $X_i$ is the continuous image of a compact space, and it is compact.

If some $X_j$ is empty, the product is empty and therefore compact, whatever the other factors are.
:::

:::write digits proof | A sequence of functions without a convergent subsequence
For a real number $x$ with $0 \le x < 1$ let $f_n(x)$ be the $n$-th digit of $x$ after the point in base two, where we do not use expansions that end in $111\dots$ So $f_n$ is a point of the product of two-point spaces $\lbrace 0, 1 \rbrace$, one for each $x$.

(a) Show that the sequence $f_1, f_2, f_3, \dots$ has no subsequence that converges at every $x$.

(b) The product is compact. What, then, does the theorem promise for this sequence?
+++ hint
Let a subsequence with the places $n_1 < n_2 < \dots$ be given. Choose an $x$ that is bad for it.
+++
(a) Let $n_1 < n_2 < \cdots$ be given. Let $x$ have the digit $1$ at the places $n_1, n_3, n_5, \dots$, and the digit $0$ at all others. There are infinitely many zeros, so this expansion does not end in $111\dots$ Then $f_{n_k}(x)$ is $1, 0, 1, 0, \dots$ and does not converge.

(b) There is a function $f$ from $[0, 1)$ to $\lbrace 0, 1 \rbrace$ such that for any finitely many $x_1, \dots, x_r$ and any $N$ there is some $n \ge N$ with $f_n(x_j) = f(x_j)$ for all $j$. For otherwise each point of the product would have an open set around it that contains $f_n$ for only finitely many $n$. Finitely many of these sets cover the product, and so there would be only finitely many $n$. The number $n$ depends on the chosen points, and no single subsequence serves all of them.
:::
